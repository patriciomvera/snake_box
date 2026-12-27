import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30249 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822194189957278826520) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 9150539922645040398388) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953868503918561476612) (lf 9372026982006338224234) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 57181383196708)) (node (node (lf 1216014783430770704) (lf 9150638986443679940632) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 828759099600830600) (lf 126458870415456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 828744804740546580) (lf 6376005711) (lf 6376005711)) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 9150539909450900865052) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 9150639008433912496192) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 7969759139746015428640) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121139288)) (node (node (lf 837756402579759250) (lf 9150539918246993887276) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34088820228122) (lf 9150666036628746534988) (lf 34088820228122) (lf 34088820228122)) (lf 1826911) (lf 3211559))) (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 8634112153373526245428) (lf 11476967587) (lf 11476967587)) (node (lf 179227241070663) (lf 828750301493461000) (lf 179227241070663) (lf 179227241070663)) (lf 127008828350631)) (node (node (lf 3288604689) (lf 8264952078723155656732) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 139654083887216) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 8191075026037589147668) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017710)) (node (node (lf 18143619768341) (lf 8634112140179386712092) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 128657088397396) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917878626533526) (lf 8781650066171335786528) (lf 999917878626533526) (lf 999917878626533526)) (lf 140204310388927)) (node (node (lf 10805813403) (lf 9372062976718496792620) (lf 10805813403) (lf 10805813403)) (node (lf 11732696719070832476190) (lf 8855473099850629562452) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 140202833862815) (lf 3277119))) (node (node (node (lf 13221798021) (lf 112160387203096) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 1736788) (lf 15369281699) (lf 15369281699)) (node (lf 129206509478091) (lf 6051198665889813790732) (lf 129206509478091) (lf 129206509478091)) (lf 1621361843598311524)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 8486529196882861523002) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 882786897804951572) (lf 132505178579089) (lf 132505178579089)) (lf 16175186096)) (node (node (lf 101715631349911) (lf 9150395803058917769260) (lf 101715631349911) (lf 101715631349911)) (node (lf 837768498751226002) (lf 139653010145376) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272217) (lf 936859785516154954) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 6375596055) (lf 8412553066105004310580) (lf 6375596055) (lf 6375596055)) (node (lf 4362584096) (lf 9150621008329054142554) (lf 4362584096) (lf 4362584096)) (lf 53332622835744) (lf 3211601))) (node (node (node (lf 95118293082253) (lf 8634031073187070640152) (lf 95118293082253) (lf 95118293082253)) (node (lf 161635054706722) (lf 136353133035596) (lf 161635054706722) (lf 161635054706722)) (node (lf 43985633099788) (lf 7305604284502109274124) (lf 43985633099788) (lf 43985633099788)) (lf 130857655943338)) (node (node (lf 46731190542357) (lf 123155772080156) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 8486421113790339317824) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 891813891356016662) (lf 1728659) (lf 1728659)) (lf 1728691)) (node (node (lf 7969822190145161576584) (lf 112161729380396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526453) (lf 8634031101774372962380) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 936856481612562500) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 35736342732825) (lf 128654940913716) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 9372026976508780085344) (lf 13624713411) (lf 13624713411)) (lf 15504023779) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 8486484157588052852788) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 5534689829625983565832) (lf 125908377247941) (lf 125908377247941)) (lf 125909249589412)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 101166882275464) (lf 126459138850916) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 828747003763834900) (lf 7449731147) (lf 7449731147)) (lf 140203907735783)) (node (node (lf 7822230220957885309060) (lf 9371927859933582409756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795126800) (lf 119860458373196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967054487) (lf 999900283084193824) (lf 14967054487) (lf 14967054487)) (lf 16712122552)) (node (node (lf 981886983952621714) (lf 8634058105779951190060) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911211163) (lf 8412724220483030745172) (lf 105015911211163) (lf 105015911211163)) (lf 69825498701855) (lf 3326247))) (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 9371999930721760002100) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 855785093397463048) (lf 15503843527) (lf 15503843527)) (lf 135805189808295)) (node (node (lf 10805715085) (lf 8855247889082935050268) (lf 10805715085) (lf 10805715085)) (node (lf 1053937981860438178) (lf 112162668904506) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 53331750412365) (lf 738671709728833556) (lf 53331750412365) (lf 53331750412365)) (lf 9372022478413690945710)) (node (node (lf 48930482233367) (lf 9150638988642703196188) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686353) (lf 123159932829786) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568218308758) (lf 972868785957175334) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 140204243271870)) (node (node (lf 10805813397) (lf 112162266251316) (lf 10805813397) (lf 10805813397)) (node (lf 140200686117039) (lf 9371999948313946046548) (lf 140200686117039) (lf 140200686117039)) (lf 140202699612367) (lf 3195205))) (node (node (node (lf 145136608681988) (lf 125354526933016) (lf 145136608681988) (lf 145136608681988)) (node (lf 11611185285) (lf 1884262) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 828743704692031500) (lf 129207314768067) (lf 129207314768067)) (lf 61030076604459)) (node (node (lf 12013707411) (lf 8855274910680699322396) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470564) (lf 9371981919621785370682) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080978823360118928) (lf 909808495569223700) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 974947)) (node (node (lf 119309428007063) (lf 112161729380396) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557179412) (lf 136354743648356) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930329) (lf 7453376422963449479230) (lf 136904298930329) (lf 136904298930329)) (lf 3178765)) (node (node (lf 12819112095) (lf 7527136372163099492404) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 9150666044325327929434) (lf 106115691389089) (lf 106115691389089)) (lf 123710025179297) (lf 3211609))) (node (node (node (lf 112711552966797) (lf 8265123213309972791320) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 125358553464916) (lf 15503581351) (lf 15503581351)) (node (lf 14027432139) (lf 8191075021639542636556) (lf 14027432139) (lf 14027432139)) (lf 62129856929895)) (node (node (lf 117108257235091) (lf 131951865233436) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 8486457142587358347328) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 7969903249436533407766) (lf 46734814781461) (lf 46734814781461)) (lf 8121147495)) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 8634085144969901506636) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 8191291226307494019142) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162395)) (node (node (lf 35736342700049) (lf 8043699249423435006004) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 9371981942711529554020) (lf 14161600707) (lf 14161600707)) (lf 15772475619) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 8486313005409049673752) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 8412724202890844700724) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954875284410613892) (lf 7453151213295266594824) (lf 954875284410613892) (lf 954875284410613892)) (lf 65428391796839)) (node (node (lf 1187857) (lf 8412490002516081475612) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 139653278580836) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 6125039689778361270292) (lf 14027448523) (lf 14027448523)) (lf 140203907735727)) (node (node (lf 152833727062034) (lf 8855446047466539712540) (lf 152833727062034) (lf 152833727062034)) (node (lf 132503030849709) (lf 128656551526476) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967005383) (lf 7674701306558673305632) (lf 14967005383) (lf 14967005383)) (lf 2089087)) (node (node (lf 15944730714125) (lf 8634085127377715462188) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 9150593983432754987092) (lf 104466155389082) (lf 104466155389082)) (lf 12913288357932668928030) (lf 3309867))) (node (node (node (lf 10000343173) (lf 9150422813661565763608) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829040083011) (lf 1071957875511640072) (lf 58829040083011) (lf 58829040083011)) (lf 1108012517094375590)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 936849887495585812) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856716849)) (node (node (lf 48929945329673) (lf 9372062967922403770396) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 972878686393663536) (lf 66526426865689) (lf 66526426865689)) (lf 3187075)) (node (node (lf 2214846491) (lf 125356405981236) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 8412724223781565628506) (lf 864796144299262110) (lf 864796144299262110)) (lf 9371954918371161129118) (lf 3227975))) (node (node (node (lf 10268844169) (lf 136349643374616) (lf 10268844169) (lf 10268844169)) (node (lf 15369281669) (lf 2080894) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173263995074) (lf 7453151215494289850380) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 58830449360938)) (node (node (lf 14161207443) (lf 8486367050803601473564) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8191327227616722354196) (lf 6107603027) (lf 6107603027)) (lf 811059)) (node (node (lf 119307280490633) (lf 126455380754476) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973740181) (lf 136354877866086) (lf 101716973740181) (lf 101716973740181)) (node (lf 51683154083914) (lf 8191291221909447508030) (lf 51683154083914) (lf 51683154083914)) (lf 3162383)) (node (node (lf 14966579355) (lf 8633941016587685855284) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272032) (lf 8855464099248444571744) (lf 106115624272032) (lf 106115624272032)) (lf 15101206689) (lf 3318163))) (node (node (node (lf 918828892453732493) (lf 8412724187497681911832) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11208532105) (lf 136353669906516) (lf 11208532105) (lf 11208532105)) (node (lf 14027432133) (lf 882806691430170636) (lf 14027432133) (lf 14027432133)) (lf 69826572574767)) (node (node (lf 99516339658901) (lf 8486421093999130017820) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 9150566950839874437184) (lf 12819226795) (lf 12819226795)) (node (lf 46734747664404) (lf 909828290133966874) (lf 46734747664404) (lf 46734747664404)) (lf 2040055)) (node (node (lf 10404369013426366930962) (lf 139649520484396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 136902151184537) (lf 8486529206778466173004) (lf 136902151184537) (lf 136902151184537)) (lf 1794205) (lf 3293467)) (node (node (lf 106113677910173) (lf 8633995059783214399540) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 9372026978707803340900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772442787) (lf 8412417942723020161048)))) (node (node (node (node (lf 1597603) (lf 9371756720948718764056) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8634103146174271488052) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 5903633718300100444168) (lf 1630279) (lf 1630279)) (lf 61029808136231)) (node (node (lf 5435957261) (lf 7084360458003596869660) (lf 5435957261) (lf 5435957261)) (node (lf 10994736881380318601250) (lf 131957099724906) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893198023) (lf 7305631310497920057364) (lf 13893198023) (lf 13893198023)) (lf 140203773485231)) (node (node (lf 10671562903) (lf 8634103132980131954716) (lf 10671562903) (lf 10671562903)) (node (lf 12953460909) (lf 119860995244116) (lf 12953460909) (lf 12953460909)) (node (lf 14966907031) (lf 8191237162221244547104) (lf 14966907031) (lf 14966907031)) (lf 69826908110910)) (node (node (lf 15944663597068) (lf 9150611975841031946284) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244511) (lf 8855464092651374805076) (lf 35738356244511) (lf 35738356244511)) (lf 15101321423) (lf 3260721))) (node (node (node (lf 11074117765) (lf 8633941001194523066392) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094859710530) (lf 8191246156226359771144) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 66527500755045)) (node (node (lf 14027202705) (lf 123155772080156) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 136351925076026) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 7674701299961603538964) (lf 132505178595533) (lf 132505178595533)) (lf 62129789599792)) (node (node (lf 84122774184073) (lf 8043591158634331406380) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 126458870415456) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 972881985465417790) (lf 15101272277) (lf 15101272277)) (lf 3293443)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196232862) (lf 8634103167064992415834) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332689952801) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 8855355973274968883224) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436549) (lf 125358016593996) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 666609717644263436) (lf 44535388921869) (lf 44535388921869)) (lf 131407411765419)) (node (node (lf 1220629) (lf 9371810766343270563868) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7969714098252183502870) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 119309428007049) (lf 139649520484396) (lf 119309428007049) (lf 119309428007049)) (node (lf 101167217918100) (lf 139653681234026) (lf 101167217918100) (lf 101167217918100)) (node (lf 14967070923) (lf 999903577860980798) (lf 14967070923) (lf 14967070923)) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 119858847760436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 8855491120846208843872) (lf 4765294659) (lf 4765294659)) (lf 6913040483) (lf 3162479))) (node (node (node (lf 647185) (lf 9150593950447406153752) (lf 647185) (lf 647185)) (node (lf 12416589989) (lf 128657491050586) (lf 12416589989) (lf 12416589989)) (node (lf 936861435992506508) (lf 101164465848332) (lf 936861435992506508) (lf 936861435992506508)) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 8412670146501176623132) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 14564368581) (lf 8191246166121964421146) (lf 14564368581) (lf 14564368581)) (lf 2039929)) (node (node (lf 120407060603027) (lf 9150503889449974857772) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (lf 1745101) (lf 3195173)) (node (node (lf 88521223381137) (lf 8412670159695316156468) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042086981) (lf 9150666050922397696102) (lf 55531042086981) (lf 55531042086981)) (lf 57731139018789) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 286725) (lf 8043555118842196099096) (lf 286725) (lf 286725)) (node (lf 106113677861009) (lf 9371900851529957670964) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953940561512599404548) (lf 9372063010803357253738) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 125909316706469)) (node (node (lf 1302673) (lf 9150666008041444212760) (lf 1302673) (lf 1302673)) (node (lf 101166882275492) (lf 128657893703776) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449747535) (lf 7969669061156398088212) (lf 7449747535) (lf 7449747535)) (lf 140203907735787)) (node (node (lf 7822230220957885309074) (lf 9371900838335818137628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695672337) (lf 9150666030031676768320) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352199) (lf 855785095008075808) (lf 14564352199) (lf 14564352199)) (lf 8121024600)) (node (node (lf 981871590655615122) (lf 9371900847131911159852) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 32438948806682) (lf 9372062994310682837068) (lf 32438948806682) (lf 32438948806682)) (lf 53332690034767) (lf 3227943))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 9371981916323250487348) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558850871362) (lf 7969714090555602108424) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 135805726941383)) (node (node (lf 5436088337) (lf 8412526031313100505116) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 139654620758136) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 720657311219318804) (lf 16040845519) (lf 16040845519)) (lf 8855513644349823500462)) (node (node (lf 13745439023113) (lf 8855473069064303984668) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833297) (lf 131955623329876) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060246) (lf 7305658340891777351716) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 140204310257855)) (node (node (lf 86322065875085) (lf 102266661453876) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 9150621005030519259220) (lf 106115691405487) (lf 106115691405487)) (lf 14967070927) (lf 3309887))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 1785946) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 6124985642184786214924) (lf 120410282221763) (lf 120410282221763)) (lf 1621361844068098150)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 8855464078357723643962) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 891794097059708948) (lf 132506252353681) (lf 132506252353681)) (lf 132507124760752)) (node (node (lf 119307817394327) (lf 102266124582956) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 114361558171728) (lf 16711884953) (lf 16711884953)) (lf 3260681)) (node (node (lf 6375858207) (lf 8633913994989921583156) (lf 6375858207) (lf 6375858207)) (node (lf 35738289045536) (lf 8855491117547673960538) (lf 35738289045536) (lf 35738289045536)) (lf 53332220182560) (lf 3244369))) (node (node (node (lf 112711552868493) (lf 8855392002071987912728) (lf 112711552868493) (lf 112711552868493)) (node (lf 161635054764071) (lf 139651667968076) (lf 161635054764071) (lf 161635054764071)) (node (lf 42336164282380) (lf 828750301761896460) (lf 42336164282380) (lf 42336164282380)) (lf 129207784521898)) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 8855355995265201438784) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 972878684648833046) (lf 14698569923) (lf 14698569923)) (lf 135255098540210)) (node (node (lf 7969822190145161560200) (lf 116559775957036) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288703129) (lf 9150539935839179931724) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245066907) (lf 999906876395864132) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 53328528777241) (lf 131953475846196) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 9372063005305799114848) (lf 14161584323) (lf 14161584323)) (lf 15772459235) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 7527082313574408159256) (lf 548899) (lf 548899)) (node (lf 7084274890716363292816) (lf 8634058110177997701172) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840311429) (lf 5682263782215928414216) (lf 125907840311429) (lf 125907840311429)) (lf 125909249589412)) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 101166882259080) (lf 128658162139236) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 7010456383720266088468) (lf 6375989319) (lf 6375989319)) (lf 132507192058063)) (node (node (lf 1237015) (lf 8412724189696705167388) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 123158993305676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577667271) (lf 1071957877122252832) (lf 16577667271) (lf 16577667271)) (lf 136905708208312)) (node (node (lf 1286173) (lf 9150566939844758159404) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 8486511196778003169364) (lf 102816351084699) (lf 102816351084699)) (lf 12913153249393756454942) (lf 3162411))) (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 9372026952319524274228) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250626) (lf 891813890416492552) (lf 126457663250626) (lf 126457663250626)) (lf 1108016365720846534)) (node (node (lf 11879456909) (lf 9150395794262824747036) (lf 11879456909) (lf 11879456909)) (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192783) (lf 828759098391920660) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 48929945346057) (lf 9371999917527620468764) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607889) (lf 125358956118106) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 909828291207708714) (lf 1777753) (lf 1777753)) (lf 140204243140798)) (node (node (lf 10537312397) (lf 116560312827956) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117023) (lf 9150666041026793046100) (lf 140200686117023) (lf 140200686117023)) (lf 140202699612319) (lf 3227973))) (node (node (node (lf 145137145552900) (lf 126454038577176) (lf 145137145552900) (lf 145137145552900)) (node (lf 15369347237) (lf 1917034) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300482) (lf 7010429357724455305228) (lf 981897982156300482) (lf 981897982156300482)) (lf 60480320979018)) (node (node (lf 14161191059) (lf 9150422815860589019164) (lf 14161191059) (lf 14161191059)) (node (lf 96768634470540) (lf 9372062984415078187066) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080987069898670224) (lf 7969930269934786052116) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 974931)) (node (node (lf 88520954912905) (lf 116559775957036) (lf 88520954912905) (lf 88520954912905)) (node (lf 29140413874196) (lf 139653278580836) (lf 29140413874196) (lf 29140413874196)) (node (lf 1117015867454554264) (lf 8191246185913173721150) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3260685)) (node (node (lf 14966595743) (lf 7822284277342989189172) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 9372063002007264231514) (lf 106115691323553) (lf 106115691323553)) (lf 123710025113761) (lf 3342681))) (node (node (node (lf 774704907479523460) (lf 8412697165899917639704) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 126455515504802) (lf 126458065109076) (lf 126455515504802) (lf 126455515504802)) (node (lf 13758980293) (lf 7231862344203410636812) (lf 13758980293) (lf 13758980293)) (lf 69826572574827)) (node (node (lf 99516339626131) (lf 136349911810076) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 8634031095177303195712) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 828750302701420570) (lf 48933972254741) (lf 48933972254741)) (lf 8523800679)) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 8855446073854818779212) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843419) (lf 8191291228506517274698) (lf 1843419) (lf 1843419)) (lf 3195163)) (node (node (lf 53330676293657) (lf 8265060178308352278580) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 9150639028225121796196) (lf 15235342531) (lf 15235342531)) (lf 15504007363) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 8633886957998994522136) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8634085131775761973300) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026932878448541828) (lf 7969660047360073564168) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 61029942616135)) (node (node (lf 1140957193) (lf 8633850931400998748188) (lf 1140957193) (lf 1140957193)) (node (lf 58827831861283) (lf 131956831289446) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 828750302298767380) (lf 14027448519) (lf 14027448519)) (lf 140203773485287)) (node (node (lf 152834129723415) (lf 9150593952646429409308) (lf 152834129723415) (lf 152834129723415)) (node (lf 12953460911) (lf 131955086458956) (lf 12953460911) (lf 12953460911)) (node (lf 14967005335) (lf 7969849211738563002400) (lf 14967005335) (lf 14967005335)) (lf 69826975227999)) (node (node (lf 18143888187405) (lf 9150593961442522431532) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 9371954912317672259668) (lf 102816283967642) (lf 102816283967642)) (lf 12913288357382577569822) (lf 3178801))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 7305766411889671651336) (lf 58829979623499) (lf 58829979623499)) (lf 1108016365720617126)) (node (node (lf 14026940553) (lf 1277980) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 126456320278586) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 972878684514615316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129454063665)) (node (node (lf 48930482233353) (lf 98967589650476) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 972874283515314224) (lf 66526963769369) (lf 66526963769369)) (lf 3195139)) (node (node (lf 2214846487) (lf 126455917625396) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287689390) (lf 9150593986731289870426) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1843297) (lf 3260743))) (node (node (node (lf 83572548509828) (lf 139648178307096) (lf 83572548509828) (lf 83572548509828)) (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173398212802) (lf 7674512144379207122956) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 495454789460115498)) (node (node (lf 12013756563) (lf 8633941003393546321948) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 972858890352525332) (lf 6107586627) (lf 6107586627)) (lf 679987)) (node (node (lf 101715631349897) (lf 128654404042796) (lf 101715631349897) (lf 101715631349897)) (node (lf 99517816152213) (lf 139653412798566) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154083866) (lf 8781587032269226901566) (lf 51683154083866) (lf 51683154083866)) (lf 3211535)) (node (node (lf 12819095703) (lf 9150449850652492824628) (lf 12819095703) (lf 12819095703)) (node (lf 106115624206496) (lf 9150612004428334268512) (lf 106115624206496) (lf 106115624206496)) (lf 123709622460577) (lf 3342687))) (node (node (node (lf 918828892453707908) (lf 8486511163792654336024) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589991) (lf 139652204838996) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 909828289194442764) (lf 114912724033677) (lf 114912724033677)) (lf 69826438324327)) (node (node (lf 99516071190661) (lf 8633995046589074866204) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452267) (lf 8486511185782886891584) (lf 16040452267) (lf 16040452267)) (node (lf 48384216432660) (lf 972878684917268506) (lf 48384216432660) (lf 48384216432660)) (lf 17114783975)) (node (node (lf 10404369013426501148690) (lf 7822338316140471222316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622809) (lf 8634103159368411021388) (lf 16711622809) (lf 16711622809)) (lf 1843413) (lf 3326235)) (node (node (lf 106113677910169) (lf 9150503893848021368884) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 9372063007504822370404) (lf 1613893) (lf 1613893)) (lf 8634112179769926238370) (lf 8486204919017992585240)))) (node (node (node (node (lf 106663500726404) (lf 102264782405656) (lf 106663500726404) (lf 106663500726404)) (node (lf 2885984291) (lf 8855464075059188760628) (lf 2885984291) (lf 2885984291)) (node (lf 179225630400578) (lf 828744803935240200) (lf 179225630400578) (lf 179225630400578)) (lf 4353927054535982596134)) (node (node (lf 2214731785) (lf 98966515908636) (lf 2214731785) (lf 2214731785)) (node (lf 102816082665643) (lf 136355146301546) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 7453205263087864905748) (lf 14966972619) (lf 14966972619)) (lf 140203773452495)) (node (node (lf 10671546515) (lf 8855464061865049227292) (lf 10671546515) (lf 10671546515)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 16577716375) (lf 909815092638990368) (lf 16577716375) (lf 16577716375)) (lf 69826907979838)) (node (node (lf 17594132365324) (lf 9150620983040286703660) (lf 17594132365324) (lf 17594132365324)) (node (lf 69823350956091) (lf 9150611997831264501844) (lf 69823350956091) (lf 69823350956091)) (lf 17114603743) (lf 3309873))) (node (node (node (lf 13221601413) (lf 8855301930079440338968) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 119859653066816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328519692063703115) (lf 5534689831825006821388) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 66528037642343)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26391299309604) (lf 8634058113476532584506) (lf 26391299309604) (lf 26391299309604)) (node (lf 132506252353743) (lf 8191210134026410508308) (lf 132506252353743) (lf 132506252353743)) (lf 62129386946608)) (node (node (lf 101715094462613) (lf 8412526040109193527340) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 128657893703776) (lf 12148170899) (lf 12148170899)) (node (lf 16711885013) (lf 1071961177267748926) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 4228112411) (lf 139650057355316) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 8855464095949909688410) (lf 1581121) (lf 1581121)) (lf 53332287299617) (lf 3195211))) (node (node (node (lf 9887652997286160605188) (lf 9150503878454858579992) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8412526040113556504708) (lf 126457528238156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 8781316788803793485836) (lf 42336231399437) (lf 42336231399437)) (lf 129207851638955)) (node (node (lf 29139004465171) (lf 112160655638556) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 720658410730946582) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 6789122479188201341064) (lf 105564659515436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 828761849185206420) (lf 136355548954736) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967070875) (lf 909834883848290372) (lf 14967070875) (lf 14967070875)) (lf 3326223)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 9150639026026098540640) (lf 5033730115) (lf 5033730115)) (lf 7181475939) (lf 3211631))) (node (node (node (lf 385055) (lf 9371954879332323426328) (lf 385055) (lf 385055)) (node (lf 11879620745) (lf 131956025983066) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 8191210129628363997196) (lf 1695823) (lf 1695823)) (lf 110621361578709332567638062)) (node (node (lf 117110136348821) (lf 8486457122796149047324) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 14564368533) (lf 7969732118148251156512) (lf 14564368533) (lf 14564368533)) (lf 66528440295513)) (node (node (lf 120409073885339) (lf 8043735273822407524396) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 9150621000632472748108) (lf 32439015923739) (lf 32439015923739)) (lf 1745053) (lf 3227941)) (node (node (lf 106113677893785) (lf 8486457135990288580660) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734412128261) (lf 9372026979807314968678) (lf 46734412128261) (lf 46734412128261)) (lf 57181383442500) (lf 9371648634557661675544))))) (node (node (node (node (node (lf 548869) (lf 8264916047727113371672) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 8265123228703135580212) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 9372063014101892137072) (lf 125907840311491) (lf 125907840311491)) (lf 15369781444)) (node (node (lf 1433745) (lf 9372062965723380514840) (lf 1433745) (lf 1433745)) (node (lf 96768164659336) (lf 136354475212896) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 675621314945531924) (lf 5302214727) (lf 5302214727)) (lf 132507192090831)) (node (node (lf 7822230218758660702340) (lf 8634058096983858167836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446929) (lf 9372062987713613070400) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564352151) (lf 891813892027105312) (lf 14564352151) (lf 14564352151)) (lf 136905775325369)) (node (node (lf 981886983952629915) (lf 8265123224305089069100) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276715) (lf 8634058127770183745620) (lf 105015911276715) (lf 105015911276715)) (lf 69825498701915) (lf 3260711))) (node (node (node (lf 4630585349) (lf 119856968712216) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 8855491096656953032756) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 720650714149552136) (lf 13893165251) (lf 13893165251)) (lf 135805726941351)) (node (node (lf 5436219409) (lf 8486313007608072929308) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (node (lf 8781650092566125297862) (lf 8781370836397368541204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762365821102)) (node (node (lf 48929945346069) (lf 9150620974244193681436) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460881) (lf 136353669906516) (lf 12953460881) (lf 12953460881)) (node (lf 1108004269683425430) (lf 8191246171619522560036) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 140203773386943)) (node (node (lf 10537361557) (lf 105565196386356) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405471) (lf 8855491114249139077204) (lf 106115691405471) (lf 106115691405471)) (lf 17114587355) (lf 3350935))) (node (node (node (lf 1188963496839159812) (lf 119856968712216) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 125906229436579) (lf 1835104) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 6272559594774731063308) (lf 129206375243971) (lf 129206375243971)) (lf 1621361844068098148)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 9371972912422530613306) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670284) (lf 7674755343157132083220) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507124760752)) (node (node (lf 101715094462601) (lf 105564659515436) (lf 101715094462601) (lf 101715094462601)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 118759604682840) (lf 136904298930389) (lf 136904298930389)) (lf 3293449)) (node (node (lf 10805829787) (lf 9150422829054728552500) (lf 10805829787) (lf 10805829787)) (node (lf 4362469408) (lf 9150639022727563657306) (lf 4362469408) (lf 4362469408)) (lf 15101321425) (lf 3293521))) (node (node (node (lf 95118293049477) (lf 9150539907251877609496) (lf 95118293049477) (lf 95118293049477)) (node (lf 1324114368627269666) (lf 119860995244116) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 43985633050636) (lf 7010483400919983849484) (lf 43985633050636) (lf 43985633050636)) (lf 1071985919098699946)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 9150503900445091135552) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 999900282413105174) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 1269787) (lf 119858310889516) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 9371900864724097204300) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 7674755370644922777670) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 35736342732817) (lf 136351522422836) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 8855473108646722584676) (lf 15235326147) (lf 15235326147)) (lf 15369789635) (lf 3252619)))) (node (node (node (node (lf 1161964990027153412) (lf 8043591147639215128600) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8264866511433774596240) (lf 8855419039062914973748) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377182341) (lf 5903624711100845686792) (lf 125908377182341) (lf 125908377182341)) (lf 15369535652)) (node (node (lf 1695919) (lf 7527046286976412385308) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7305604288900155785236) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 1252017190694215698) (lf 8486511165991677591580) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11216124835161333661712) (lf 125358016593996) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14564253847) (lf 7305766425083811184672) (lf 14564253847) (lf 14564253847)) (lf 136905708208312)) (node (node (lf 18143888236565) (lf 9371927868729675431980) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 8634085149367948017748) (lf 104466155454634) (lf 104466155454634)) (lf 12913288357932669026334) (lf 3195179))) (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 1523770) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 972878683709308936) (lf 1663051) (lf 1663051)) (lf 1108016365720846502)) (node (node (lf 14026940557) (lf 9371756723147742019612) (lf 14026940557) (lf 14026940557)) (node (lf 1053944578930204834) (lf 119859250413626) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192781) (lf 891813891221798932) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 18143619751945) (lf 9150666010240467468316) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 126458467762266) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 8781505956480817807402) (lf 66526963769429) (lf 66526963769429)) (lf 140203706269886)) (node (node (lf 720662262378037388) (lf 119858847760436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866543) (lf 9372026969911710318676) (lf 140200551866543) (lf 140200551866543)) (lf 17114587343) (lf 3162439))) (node (node (node (lf 145137145610249) (lf 128653061865496) (lf 145137145610249) (lf 145137145610249)) (node (lf 12148056197) (lf 1966192) (lf 12148056197) (lf 12148056197)) (node (lf 1053955576194228418) (lf 7231790286609372577804) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 60480320978986)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 95119165653132) (lf 112163071557696) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898653840) (lf 936830093333495828) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 974899)) (node (node (lf 119307817394325) (lf 119858310889516) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557064724) (lf 128658296356966) (lf 3557064724) (lf 3557064724)) (node (lf 1794139) (lf 8781541996272953114686) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 10671579287) (lf 8043645206227906461748) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 8486529217773582450784) (lf 106115288670369) (lf 106115288670369)) (lf 15101272273) (lf 3162463))) (node (node (node (lf 918820095555379332) (lf 8855419023669752184856) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637157) (lf 128657088397396) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 7010528436916257636364) (lf 112713566560397) (lf 112713566560397)) (lf 62129856929871)) (node (node (lf 117110136283283) (lf 139648446742556) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 9150539929242110165056) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547396) (lf 7010483408616565243930) (lf 48384216547396) (lf 48384216547396)) (lf 17114800375)) (node (node (lf 10404224882845128286226) (lf 128654404042796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 9150593979034708475980) (lf 12953526425) (lf 12953526425)) (node (lf 1794261) (lf 936859780147445834) (lf 1794261) (lf 1794261)) (lf 3244315)) (node (node (lf 87046201075363972919787536) (lf 8412634130898297126964) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 9371999957110039068772) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 8855247886883911794712) (lf 1335443) (lf 1335443)) (node (lf 8265006124671490523280) (lf 9150593965840568942644) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1026937276495052932) (lf 8191020976244990836744) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 61029942616103)) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 2214731789) (lf 2214731789)) (node (lf 10994520702001000833058) (lf 136354877866086) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14966989007) (lf 7010483405318030360596) (lf 14966989007) (lf 14966989007)) (lf 131407411994831)) (node (node (lf 152834129715218) (lf 9371954881531346681884) (lf 152834129715218) (lf 152834129715218)) (node (lf 16174686383) (lf 136353133035596) (lf 16174686383) (lf 16174686383)) (node (lf 14161600663) (lf 8191210140623480274976) (lf 14161600663) (lf 14161600663)) (lf 69826438225983)) (node (node (lf 17594132414484) (lf 9371954890327439704108) (lf 17594132414484) (lf 17594132414484)) (node (lf 855786745484361882) (lf 8486529211176512684116) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101321435) (lf 3211569))) (node (node (node (lf 13221568645) (lf 8265006119719660945432) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338083) (lf 1572928) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979639883) (lf 7674701293364533772296) (lf 58829979639883) (lf 58829979639883)) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 112160655638556) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 128655343566906) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 999900282278887444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129789796432)) (node (node (lf 396334361072549908) (lf 98967589650476) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248486494232) (lf 882809992917844030) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3227907)) (node (node (lf 4228128799) (lf 128654940913716) (lf 4228128799) (lf 4228128799)) (node (lf 1144019871287689374) (lf 9371954915616207143002) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 53332690018385) (lf 3293511))) (node (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 119860458373196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 7969660049559096819724) (lf 1679437) (lf 1679437)) (lf 131407411962059)) (node (node (lf 14161240211) (lf 8855301932278463594524) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 8781650059574266019860) (lf 6107586579) (lf 6107586579)) (lf 64877763379250)) (node (node (lf 119307817394313) (lf 131952938975276) (lf 119307817394313) (lf 119307817394313)) (node (lf 101716973625493) (lf 131957099724906) (lf 101716973625493) (lf 101716973625493)) (node (lf 51683154018330) (lf 8191327250706466537534) (lf 51683154018330) (lf 51683154018330)) (lf 3244303)) (node (node (lf 14966579351) (lf 112162266251316) (lf 14966579351) (lf 14966579351)) (node (lf 106115221553312) (lf 9371972933313251541088) (lf 106115221553312) (lf 106115221553312)) (lf 1013431976446263456) (lf 3309929))) (node (node (node (lf 253969) (lf 8634085116382599184408) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 123159932829786) (lf 11879637129) (lf 11879637129)) (node (lf 14027432077) (lf 936849886958714892) (lf 14027432077) (lf 14027432077)) (lf 69826438324303)) (node (node (lf 117108257235077) (lf 9150503880653881835548) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226791) (lf 8634085138372831739968) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 7305766421785276301338) (lf 119311307530389) (lf 119311307530389)) (lf 2089207)) (node (node (lf 102815008792731) (lf 8265060173910305767468) (lf 102815008792731) (lf 102815008792731)) (node (lf 1116998273120764056) (lf 8855464088253328293964) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1843405) (lf 3244321)) (node (node (lf 123705863954585) (lf 9371864822732938641460) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412128323) (lf 9150639029324633423974) (lf 46734412128323) (lf 46734412128323)) (lf 1876069) (lf 8633778871607937433624)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 9150611980239078457396) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558850871362) (lf 7969669054559328321544) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 131407143526599)) (node (node (lf 3288473609) (lf 7527082315773431414812) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 139653681234026) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 7674566191972782178324) (lf 16040714443) (lf 16040714443)) (lf 140203773452463)) (node (node (lf 86871620378770) (lf 9150611967044938924060) (lf 86871620378770) (lf 86871620378770)) (node (lf 16174686381) (lf 125358553464916) (lf 16174686381) (lf 16174686381)) (node (lf 16577519767) (lf 8191291205416773091360) (lf 16577519767) (lf 16577519767)) (lf 69826371108926)) (node (node (lf 88521223397525) (lf 9150638997438796218412) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956079) (lf 9371972926716181774420) (lf 69823350956079) (lf 69823350956079)) (lf 15101321375) (lf 3326257))) (node (node (node (lf 11074183301) (lf 9150449835259330035736) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 136352327729216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063694914) (lf 5682263784414951669772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 66528037642341)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (node (lf 24741830492172) (lf 9150566947541339553850) (lf 24741830492172) (lf 24741830492172)) (node (lf 132506252353741) (lf 7453367392674450538516) (lf 132506252353741) (lf 132506252353741)) (lf 132507191877809)) (node (node (lf 119307280507029) (lf 8486313016404165951532) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 131956428636256) (lf 12550824099) (lf 12550824099)) (node (lf 14564368537) (lf 909834889216999492) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 6375596059) (lf 7084387492795500675124) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 9150612001129799385178) (lf 35738356162593) (lf 35738356162593)) (lf 53332622901328) (lf 3342667))) (node (node (node (lf 9887797112474236461060) (lf 8412670144302153367576) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 161631296610338) (lf 128656551526476) (lf 161631296610338) (lf 161631296610338)) (node (lf 44535388872717) (lf 828747003226963980) (lf 44535388872717) (lf 44535388872717)) (lf 130857656139978)) (node (node (lf 46732801122323) (lf 116558702215196) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 828753600967917590) (lf 1794259) (lf 1794259)) (lf 1859795)) (node (node (lf 7969714099905612644488) (lf 7822284272944942678060) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 139654083887216) (lf 99517749035156) (lf 99517749035156)) (node (lf 14698569931) (lf 7969930296323065118788) (lf 14698569931) (lf 14698569931)) (lf 3162391)) (node (node (lf 35736342749213) (lf 125356405981236) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 9371999954911015813216) (lf 5033746499) (lf 5033746499)) (lf 7181492323) (lf 3260783))) (node (node (node (lf 647199) (lf 9150611964845915668504) (lf 647199) (lf 647199)) (node (lf 12416491657) (lf 136354072559706) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 972854492306014220) (lf 5436465227) (lf 5436465227)) (lf 110621361578709332299202606)) (node (node (lf 117110136283269) (lf 8634031075386093895708) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622125) (lf 9150611986836148224064) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 828753601639006240) (lf 119311307415701) (lf 119311307415701)) (lf 66528373178456)) (node (node (lf 102815008776339) (lf 8265096202707324796972) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820293674) (lf 9150639015030982262860) (lf 34088820293674) (lf 34088820293674)) (lf 1679517) (lf 3309861)) (node (node (lf 123705863938201) (lf 8634031088580233429044) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505150469) (lf 9372063008604333998182) (lf 55530505150469) (lf 55530505150469)) (lf 57181383442468) (lf 94568200896536))))) (node (node (node (node (node (lf 286739) (lf 9150359763266782461976) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 8412697181293080428596) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403)) (lf 15369781412)) (node (node (lf 1695889) (lf 6641602571436743295004) (lf 1695889) (lf 1695889)) (node (lf 101166211170440) (lf 139653010145376) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 5903651739295679725588) (lf 6375989323) (lf 6375989323)) (lf 132507192090799)) (node (node (lf 7822230220957683957892) (lf 9150566931048665137180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 116561923440716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054535) (lf 972878685319921696) (lf 14967054535) (lf 14967054535)) (lf 16712122584)) (node (node (lf 981886983818403986) (lf 8486484153190006341676) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276699) (lf 9150566961834990714964) (lf 105015911276699) (lf 105015911276699)) (lf 53332690034719) (lf 3309863))) (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 9150639001836842729524) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 828753600028393480) (lf 15503777987) (lf 15503777987)) (lf 131407143297191)) (node (node (lf 9731940489) (lf 8633886960198017777692) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654370) (lf 9150449853951027707962) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 828752501322055700) (lf 1712209) (lf 1712209)) (lf 9372026984762097385646)) (node (node (lf 18143619768329) (lf 9371981903129110954012) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174817457) (lf 139652204838996) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568620961942) (lf 8191246172719034187814) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 140204243271902)) (node (node (lf 88521223348365) (lf 1474612) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117051) (lf 9150639019429028773972) (lf 140200686117051) (lf 140200686117051)) (lf 14967070879) (lf 3178821))) (node (node (node (lf 1188963496839159812) (lf 123155503644696) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12148121765) (lf 1867876) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 6493920523659648335884) (lf 129207314784459) (lf 129207314784459)) (lf 1925227)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 8855473085556978401338) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 7969903248337021779988) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16174940336)) (node (node (lf 119307280507017) (lf 1409068) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557179428) (lf 131956697071716) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026649) (lf 8781532989073698357310) (lf 136903762026649) (lf 136903762026649)) (lf 3326217)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 9371999951612480929882) (lf 106115691389105) (lf 106115691389105)) (lf 123710025179345) (lf 3342673))) (node (node (node (lf 112711552835717) (lf 9371900836136794882072) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503515811) (lf 123159530176596) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 7305631306099873546252) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 99516071190675) (lf 128653330300956) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 8412670166292385923136) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 1071957876451164182) (lf 48933972369429) (lf 48933972369429)) (lf 8523817079)) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9150566957436944203852) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 8191264204709729747014) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 53330676293661) (lf 139650057355316) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (lf 15369789603) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 8412526029114077249560) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 9150566944242804670516) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026937276964839618) (lf 828743704423596040) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1892455)) (node (node (lf 113261375897744) (lf 7822194192156302082076) (lf 113261375897744) (lf 113261375897744)) (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 6051252713483388846100) (lf 7449862223) (lf 7449862223)) (lf 140203907735759)) (node (node (lf 1252017190694215698) (lf 8634085118581622439964) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11879702701) (lf 126457528238156) (lf 11879702701) (lf 11879702701)) (node (lf 16577667223) (lf 7453340377673756033056) (lf 16577667223) (lf 16577667223)) (lf 16711876792)) (node (node (lf 18143888236557) (lf 8486511174787770613804) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 8855446078252865290324) (lf 104466155454618) (lf 104466155454618)) (lf 105785658228184424664121374) (lf 3244331))) (node (node (node (lf 9463472261) (lf 102264782405656) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 999900281473581064) (lf 58829174317131) (lf 58829174317131)) (lf 1071983720075411622)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192721) (lf 909828289731313684) (lf 62128917192721) (lf 62128917192721)) (lf 62129856913457)) (node (node (lf 48930482233365) (lf 9372026939125384740892) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 128657491050586) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 972870984980430890) (lf 53332287332377) (lf 53332287332377)) (lf 1148553160883421374)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 9372062998708729348180) (lf 140200551866527) (lf 140200551866527)) (lf 17114587295) (lf 3211591))) (node (node (node (lf 9731907717) (lf 131951596797976) (lf 9731907717) (lf 9731907717)) (node (lf 15369412773) (lf 2031736) (lf 15369412773) (lf 15369412773)) (node (lf 1053962173398221003) (lf 7305577262904345001996) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 60480320782378)) (node (node (lf 12013723795) (lf 8265006121918684200988) (lf 12013723795) (lf 12013723795)) (node (lf 96768634421388) (lf 116561118134336) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728595) (lf 8781587009179482718228) (lf 1728595) (lf 1728595)) (lf 811091)) (node (node (lf 101715094446217) (lf 123156845821996) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973740197) (lf 131956831289446) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909840411) (lf 7969930293024530235454) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 12819095707) (lf 8412580087702768582708) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 8634103170363527299168) (lf 106115624272048) (lf 106115624272048)) (lf 15101272225) (lf 3277151))) (node (node (node (lf 918828891648401540) (lf 9150566928849641881624) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508069) (lf 131955623329876) (lf 12416508069) (lf 12416508069)) (node (lf 13758980237) (lf 7453250294686092181516) (lf 13758980237) (lf 13758980237)) (lf 69826572574823)) (node (node (lf 86321931657349) (lf 8412634117704157593628) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 9371900858127027437632) (lf 11745452199) (lf 11745452199)) (node (lf 48384216547348) (lf 7305631313796454940698) (lf 48384216547348) (lf 48384216547348)) (lf 16712130791)) (node (node (lf 10404368998033204142098) (lf 136350985551916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 9371954907919625748556) (lf 16711688377) (lf 16711688377)) (lf 1794253) (lf 3277083)) (node (node (lf 88521357631641) (lf 8486421107193269551156) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 9150666049822886068324) (lf 15235375299) (lf 15235375299)) (lf 15772442819) (lf 8264843990133075312664)))) (node (node (node (node (lf 1597587) (lf 9150395792063801491480) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 8486529193584326639668) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839556) (lf 666607518621007880) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 57731273252903)) (node (node (lf 3288473613) (lf 98966515908636) (lf 3288473613) (lf 3288473613)) (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 16040730831) (lf 7231844334202947633172) (lf 16040730831) (lf 16040730831)) (lf 140203773485263)) (node (node (lf 10268893331) (lf 8486529180390187106332) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 139651667968076) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577716423) (lf 7674728328156437577760) (lf 16577716423) (lf 16577716423)) (lf 69826908110942)) (node (node (lf 17594132414476) (lf 8634103141776224976940) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564735) (lf 8634103163766457532500) (lf 1564735) (lf 1564735)) (lf 140202833862875) (lf 3244337))) (node (node (node (lf 10000375941) (lf 8486367048604578218008) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 112163071557696) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500821782594) (lf 8191210127429340741640) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 62129454243941)) (node (node (lf 14027071633) (lf 116558702215196) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 7305766418486741418004) (lf 123709085573325) (lf 123709085573325)) (lf 62129789796400)) (node (node (lf 88520954929301) (lf 7527082324569524437036) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 125359358771296) (lf 12550840499) (lf 12550840499)) (node (lf 1549304248956297240) (lf 909831590682116158) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3252619)) (node (node (lf 6375612447) (lf 131953475846196) (lf 6375612447) (lf 6375612447)) (node (lf 1144019871287591070) (lf 8486529214475047567450) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 53332690018337) (lf 3342663))) (node (node (node (lf 42333143932933) (lf 8265060162915189489688) (lf 42333143932933) (lf 42333143932933)) (node (lf 125905692565637) (lf 123158993305676) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 8191020978444014092300) (lf 44535388921925) (lf 44535388921925)) (lf 131407411962027)) (node (node (lf 7748434236364146507923) (lf 9150449837458353291292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 828750302432985110) (lf 1745107) (lf 1745107)) (lf 2023651)) (node (node (lf 119309428072601) (lf 136350985551916) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167217918116) (lf 136355146301546) (lf 101167217918116) (lf 101167217918116)) (node (lf 50033282596890) (lf 8781623061066245931070) (lf 50033282596890) (lf 50033282596890)) (lf 3260687)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 9150621011627589025888) (lf 1597507) (lf 1597507)) (lf 1859683) (lf 3342697))) (node (node (node (lf 385041) (lf 8855446045267516456984) (lf 385041) (lf 385041)) (node (lf 12416508041) (lf 126458467762266) (lf 12416508041) (lf 12416508041)) (node (lf 13758931085) (lf 999900281742016524) (lf 13758931085) (lf 13758931085)) (lf 110621361578709332567834670)) (node (node (lf 117110136316053) (lf 9371864809538799108124) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 8855446067257749012544) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 882790196339834906) (lf 117112149942421) (lf 117112149942421)) (lf 2023655)) (node (node (lf 102814874558611) (lf 8633995055385167888428) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (lf 1843357) (lf 3277089)) (node (node (lf 123708011454623) (lf 8265096207105371308084) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 9371999958209550696550) (lf 55531042021443) (lf 55531042021443)) (lf 57731139264549) (lf 8855139800492854706200)))) (node (node (node (node (lf 872488965) (lf 1245208) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 9371972909123995729972) (lf 11208532131) (lf 11208532131)) (node (lf 179227241013314) (lf 675614717875765256) (lf 179227241013314) (lf 179227241013314)) (lf 131407143526567)) (node (node (lf 5435957257) (lf 7822230220953321111580) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 136355548954736) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7969714097152671875092) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017742)) (node (node (lf 1253401) (lf 9371972895929856196636) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 126458065109076) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060294) (lf 972865487422292000) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140204310388959)) (node (node (lf 88521223397517) (lf 9371999926323713490988) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 8634112170965712289876) (lf 69823350956063) (lf 69823350956063)) (lf 140202833862863) (lf 3244351))) (node (node (node (lf 13221666949) (lf 9371810764144247308312) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 1671244) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 5903624713299868942348) (lf 120410416455883) (lf 120410416455883)) (lf 1621357445551800420)) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (node (lf 26391299260428) (lf 9150593969139103825978) (lf 26391299260428) (lf 26391299260428)) (node (lf 123709085556881) (lf 7674728321559367811092) (lf 123709085556881) (lf 123709085556881)) (lf 16175186128)) (node (node (lf 88520954929289) (lf 8633886968994110799916) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 936856486981271620) (lf 16711950553) (lf 16711950553)) (lf 3211529)) (node (node (lf 4228112407) (lf 102266661453876) (lf 4228112407) (lf 4228112407)) (node (lf 4362584112) (lf 9371972930014716657754) (lf 4362584112) (lf 4362584112)) (lf 53332622901280) (lf 3178833))) (node (node (node (lf 9887797121270329483268) (lf 8486457120597125791768) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1324114368627269666) (lf 131955086458956) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 43985633099844) (lf 7010456379322219577356) (lf 43985633099844) (lf 43985633099844)) (lf 130857656139946)) (node (node (lf 29139004497941) (lf 119857237147676) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 7822338327135587500096) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 855785094336987158) (lf 1728707) (lf 1728707)) (lf 1859763)) (node (node (lf 7969822190145161576596) (lf 9150449846254446313516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101167217803412) (lf 139654620758136) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698504347) (lf 8191291225207982391364) (lf 14698504347) (lf 14698504347)) (lf 3211543)) (node (node (lf 53330676293663) (lf 126455917625396) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 9150666047623862812768) (lf 13356277955) (lf 13356277955)) (lf 7181459523) (lf 3285391))) (node (node (node (lf 647215) (lf 9150620972045170425880) (lf 647215) (lf 647215)) (node (lf 12416589961) (lf 125359358771296) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 5903633724897170210836) (lf 5436465223) (lf 5436465223)) (lf 110621361574202983892762670)) (node (node (lf 6641530511650192507012) (lf 8855392004271011168284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 9150620994035402981440) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295802005) (lf 7010528447911373914144) (lf 14295802005) (lf 14295802005)) (lf 8121139304)) (node (node (lf 120409073868947) (lf 8634031084182186917932) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293658) (lf 9371999943915899535436) (lf 34088820293658) (lf 34088820293658)) (lf 1008926177527169180) (lf 3162407)) (node (node (lf 106113677893777) (lf 8855392017465150701620) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021381) (lf 9150666053121420951658) (lf 55531042021381) (lf 55531042021381)) (lf 55531914428452) (lf 7527046284777389129752))))))
set_option maxRecDepth 524288 in
private def p30249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a77ac0351b393bce17c8e728f171e2c14b4ef1838e050408e4137838e04dc70f4eef818206340b64e638b76398a776c5ef003504fe0e3813f0239390616b80a1077a0c1a3c6ce410f191cde0dd837901860b8410e87369d1306ec7444eeb805e029c029475d8fce1d747504ee98ba6132a2e4c1cb0b92083239bc2990e6e1e3a773c4dd0ad11e8e341872c8f3f1f443d1478385c206ec1bc8e0d07421e0c3f2879e8f7b1e943de47698fce1da2719ce0d051e38ca772c1d11dad3b8e0e3808e9cdb39b414c4d8b806a362a702c2f30d51020604086b11c093b8605780529dbf1bac38b47578eae020276ec54100a53b6e05c8ed98926023a76bc0b91ca31254047405f9ca2017a76ac4a1011d3b4e189808e9da30c540474ecf8162023a766c6b109653b2e2e485249d930f747164ec78f5a1cf2742ce8503d93a7e1ee8e9e9c7338e40404ec585b63832761c0b91d7d3b063d787bb8fd21eea75fc2e7011d1d4604087510fce1cf402480031c210c8e191808e8f6300ec036475581021d443aa87e70fca1cf43d88ebd808e3aee002841a9d730ba40474eb7897a1b1a731c04d1cc607b2759c1bb1d653ad601c80729d67030c3b04eb1813a12147264eaf88fa3912756c7bf0965389e71380809d5713040474ea985e60aba3adc75b01013a9e38a85929d4b1c541d04ea381021d443f3873d00913a86093810e9d3f192421e4e9d8b72366274dc7410f853a661bd86d49d2f1d440404e059c0a0c2a708ce1104bd3a563a08796808b008c0224e93824e026c16a87869c870ef41854e1d8b7212d23c3ce430fa21e1c12e800700063872721c7450eca390a71cce3904c51e863ef87a08ea738f43b64733801a02043a987328f231f443c84e9185da1aa23d5c7e50f553a3e0628e6e8f6f1e943db4e519ca20202746c3791c530204714816c9b33020425a8d990ea13a2e17686be9d13030c0864e8786f20a52742ce3d0ee91d363c887d10e99395e05582c51cad3a0e11382ef055d204e430881313fa0384453486190c2037c07188fc90c3218407287f4828714a40a1851e9d03134473fc53109dd1d663ac80809cfb0cc41a44db9815a1b1a3c5c78b1b720c1a73dc331070539e611082ac9cef073c1dc4e7586620dfa739c497011d39c625185b08e63029c3984e0181063802737c1d3023939b604087530f1939ae3f3878a9cd3171c2924e6787760c2a732c7e50f05398e3ba87418fca1d02730c331068d397e05b85d30425397604583b88ec302043aa87378e6e1d8408a4e5b8f1a39041844db1806236c2703ce07061139660568e57807201aa72ac7e90f1938e671c87829ca706c40c7808100ba39463a887e70e911dfe05684730e7700ec0374731805e01aa20ec77f0f0e1cc439d873d0f6a1072727c7550101393604087510eaa1cc439b873d0f62107620e80489c971f943d84e498f0e1f443da4e47843a097a722c3dd0845390e0228001021939063f487949c7f12440474e3b9c76020271ec7e50ec138ee3b08e398fca1d523cdc73b0f351076002841c9c6f1f9c3ae4e358046026c0938e03808a0204701873c8edf1f7c3b74e339b760c1a70cce190efd38c60dc810c9c5f1f9c3bf476b8fd21daa3d6c7e70f5938b604087550e6e1ec420d4e2b810238a63b587538fd21d4a713ce170eb138960618e2381021d54710c7370ec2043a70fc0c502391d8e3b187df0f09387608680451c371d7470cc7e70e79385e12e8e158e761e1a709c5db0c9538463c380810e761d62707c2f10555383610e825c9c1703340c44e09860e381e0408e058f26380e3f387509c0300dc0354dff8dce1c626fec6eb0e3137ee1278b74876b1b9c37f43b3876a02241d94df98d121ca2115c53b0e1508a6114822b0dc537de1018df5864a0f526f9c1e30b7d37c636985529bdf059c0ca4ded8dce1c6a6f5c2fb077d37a6112801a9bcf13442a94de381e2378a6f2c1eb0781378e19b836b06b137860f383c09bbf129c35f4ddd86ce376e19b80f706b1376637687289baf034c3714dd5871e0e4419e82a89ba737343714dd187a6373e1958317011d373600a80170be5372e11782f30551372617882a683d30c140f483c4899b0bbc15444c5898a021c2664dc7801e005c2084dc5844608841c94dc3871e0e4c1108dc185e20aa26dfc3a7071d2de628c851101ad149e1f3852696ef12641f3845296eb0d841ab4b7196e22dd431b863d16f52dd65c0863916f12dc65bb8b750c762dc26dec3091b771dfc6dcc7e70f2536de04180870b621bd42924db5810e022c1064da99b5214926d9c6f7085536c6057814b00a536be3d98dad8fbe1d8a6d5c33706ad36a60e586f50b61089611182250dc5369e37887069b4b128c0474da38dae1b742914da18dde1c326cfc0af038e04fc1064d9d815e055402947cd829a152a10ac7e70f99083e10a8083041d366e376870a9b331f9c3df45278932112a290c5270db214826cbc24f0c19365629185210dee364a6c4c3e11b11364e2498d9187be10aa6c7c1cb0b9612542d84d8d892610aa6c5c0b300a536262338d878922112a6c2c4df09c21b841ab8d8384b2091400d4d81886615426bfc2f3055535f611382a69af710cc2ab4d798c4e35ba6bbc0d50305136e26c84db003535d63808d738d9a0d1a6b8c3010d7535be11382ef04d5) (ReplayFast.packedGroup 6 0x1604333872ca1270fe42fd509187f213b2847c3270d8d423634086c0a1170fcc30450898b0215a2843cc931912063c624508581c60d22841c0e50691420606c907aa0ff199c394507d8bb617f283dc52d1f7141e6219864aa0ef14bc81750758bb60a3c2198650a0e71344297907181c613ba837c54320c30dcc3874f87851e0e0a64ac4851f0d319626e85a50ad1317e62f9061192a06446324c5f98be33b2836c27b07a941ae2c28552a0d314b427750678c7a1bf2832c52d205d418e3788c8b8a861c2a62fcc8b0326317a830c18d031e312a82fc28f06f908b6116822f0dc54176371822f0725416e1698758a0b312141ee84231d8210f282bc48920ab0f7430c8422a0a718642105051889a15bc229504f890e1f62826c2e10386393a825c0f306bd41262da8590858702ac161806ea08f073c1c48180a08b02d48055043816a072c047504185ce0b0481fc221054d40f631e8b4ea0771ba437f50398c7618e45a350378c7a180281ac63b0dfd40ce2ed85fea06335bc142502f89a213ba816c45908ae3132815c301077d40a63789014a04f3dec20d502598aa04ac61d502389421c9a810c0b70152314a80fc47f203b3b1c210461d8a0e0fac393861d0855406e3248e5aa033141c315474d856a1d32710c0c1024638823a6c05b0e9a0a5280bc62704d5405629f8706a02713446c050118c9219ea807c2f1011d030e32f8b76817f02fc0618c3ca01b034c0c4500b8392023a804c2b5043a0a52710c1b91c421db40b6500784360adc14a5005810e021439286a48f1b0b4c183878d05290a5e169821b05660a5a801c48d0c26108a800c6b106153f8e24c8fe29c7706cc71d81129fff073c1c482f107613ff61c48dc89ff701642324ff98c9a0e5c7fbc28d07193fd629c84109fe702ac0374ff188ae16f27f7c5490e1d3fb62ec85fc9fd703c41ac4fe9848e0d5a084c0f706c60d62081c109001e040a7f3c66b0e313f9617883b69fc70f9c215441784720af2207c40f0026105a7f0c0ad00dd3f7e1f084109fbb1c1c36b86069fb71b7c3054fd984aa0d727ebc36306bd3f5619386c09fa7135c2804fd18a5a1c027e7c24f06bd0f8e36e86070c0a01041f184109f9b10243054fcb85420e4a7e4c66b0c9d3f1e2f1865c9f8b14b47de4fc3865e0d227e0c5e700353efe2c285549f7b1b9c3804fbb864e0f527dcc4ef1f6f1b2c3804fb583d6170a7d9c6c90bf53b362f38ecc86470c441914fb18d22023a7d7c0fb06b93eb617c86a2833303940cc4fab849e0d5a7d4c2a10cbd3e9e2f186069f4b16943954fa39bbe11827d0c3210d893e7e11082a89f3b0c641e74f9b895a11820cbc1e7032d3e6624a8f978986023a7cac5db0ca13e4e26885569cef0bc41c48e769f231bd43974f8f9c96393a7c6c4890fb13e2e1bc83a09f1315d42274f8787ba3e162118ec79d8e01226d7c1cb016e39423f2c7e51b5e04527c1c0251f0302740244f7f8bd219727bec02508463dee76380469ef300bc036413f819a04fa7bbc1cd019a06027bac5631aed3cbe04380851e5e17a43524eed8dea1ca272dc2b30436396a713c2e10376389a6b5c1c70796084a6b3c5f11dd935966b38481091635926b3cd6b08fe359a7b9c61d0c461b8a7b8c3eb07d21b8a746c2dd1d1939b616e83791cd93a26744876304b93dbe78184109edb1a3c3934f6b8432011470cce1904b93da636b87089ecf074c0474f658b96084a7b1c6f50b361caa7b0c7470f8e12d27afc03d018a0d5409d80fe9eb7071c7ad4f5d83aa04727adc3cd041705041054f598d2e1c9a7abc5e30c093d5634186609e4b0b6c10e87590f223c927a9c5d90bfd3d4604684c69e9f02d42e884c69e9b15340b94f4b83ae0ec27a4c3a5011d3d1e17581d71dad3cee0eb8f3a9e8b040408480c906ad3d0e1ec841a9e831a140474ef383a63bca79fc25f0016108a79ac4a31e693cf616a86150d5e19e279dc2f91b493ce62f186629e6f1d8c1314f358e4a3cba799c493098d3cc61ef84109b7b0b5430a86af1b7a097a756c7d91d593cbe17c86a69e5b03ac11f801a9e570db41db4f179e2e0ec2794c6630bc617c412d4f278e7a0132792c29906ee0ec2791c4a11b213c8604e804c9e3f07241e482130aee082a78ec03300a53c6e30b8e971c8d3c661d983b10dea3c5e17c87269e2b1bd43934f1385f23b5272dc2d31cb60a5a788c7bf09613c3e39282f9076d3c361cb83c09e170ddc1dd83b09e130f7c20a4f078e7a38dc3f1478b8566086c3c54f058e820122781c3e507c61b8a780c0471c3638c277fce6f019e0e4c77ec3b107660be43bdc6f50b361c9a11dc23b0ef61e3a77dc0b7098d3b362f2801a9d671e3c7328ec49d4f049c7184ea184c63a5e72484229ca7030c08a478b85a61e2a04ac0951ca53a4e01880529c8b02947664e35836638d270ec4811c39390e16b8e428fd3123c75347e785c23aca3f2c4871c891f8e0d98ea08fc306cc74947df895a117a39ac7e50e691dee3f2877a8fb31f9c74b47d78fce1f623dcc7e70f711e963d287e28fab1e943eb47d38f4a1f4a3e5c7a50f951f1e3d287c68fa31f443f047cf8fa21f523bec7d10ef91ea63ef87ce8eef1f7c3bb47798fd21ea239cc7e90ef1003639c800c8e6b1cd40064e31818638c2777c1b11ddd08ae378822a9df304ec7474ef78dde)) (q (ReplayFast.packedGroup 6 0x2d3a667ccd50b72333a8fbc0e501c61fea8fac3ed002e1bc408e8528a3cf1bb4393849d08a60fb41f791e6a3e7006c19f91f189c21b8a8f4c6f10a3e1b846bb91e8a3df1bb47b651ed863a1b0a8f5cf9513b947a61db838ea3cf1bb48f2c6e3070a1caa8f1c1e70b7d478626890aea3bf14ac28f4ead814a3ab28eec31d23b541ae268906aa3b711a436351d9893a1b12560cf950c9e2b0c3348ac0a3af19ac88151d59f2a2fc45f486690c9d286e7ca8a1aa3a70c64167514ba2962d528e8cf9517e63f245f751cf81ca13ba50dc64f143e19ac50d42578816095c30550b98c7a42e28e6c6d10691472e3378dfca39308cc1a64bd59f2a2f447e48bd4a38f2f745e78bdb21922f628e2cf950ca22e2448586d12105470e33386c08fdf038c07287eea38303941a646538ce6177432951bf83ce46f61cd83c0a37714b48d4d1a909dd46e63748700a36f092c30651b59f2a2e747e48b98a36723ac8d8c63d11d146be29688eaa35b14b45a450678a5a419a8d5c24b0c0d46a63678650a34f03948d2c1e70329468e17986c0a3431cb439586f31f09467e376872aa33b079c581519b838a08428ccc31d0d8d465e18d82cea32b28447ca8a12a32727e47ca89fca32313bc8c7c6d3069146367de892aa3170bcc35251898ca21b442ed83831381461e37389baa30b14b44f2518383ce170a782c09f1e09016e16b805a8c3b142c30e4f2d849a3cb2746c1bb1d1939b60dd8e6c9cc7027c7315133893a44ca8c0c639207543b604f90eca003029480050498902412280fc09f203d1f960e087e49f170b747c54e8985c23a228bfc0b31d2544be2418e449ad702d46b550bb8cd642ea870c1bd21c1414e2469052a07b18e481e504585d6411270ec0a31c39390e0508e429d3f121474f47e983861fa2892c1d1225d428e0e8912486e30dc48514fed8c6e3fb280bc2f7202d3c3e0eb8f0ea2fb0d847e74f5b816a3d6a8bdc3370719158e0e88562a2f30dc48314f7583a23dd26e5c6571b9535f61778d7ca2ef09fc36151758c3210728b9c6cf0aad45c625182f3011d45be2ee8650a2db1b6c1c65019a0321c1a8b5c63d0e0545a61b78ce0a2cf1bbc85b5165874e1ca28b1c1270c65458604e841ca2bf0cdc1c7515d87b2107a8adc2b31c813e1624e82f30cb21a8a20ecf850839456625181d70e4a16c28abc6f509ba169428f5155807a041a8a9c63d0c762b028a8c3f92065453e05c80b50ba945368a58b530cd22d628a5c66f0cd62d328a4c5e10c55451e1c982c11b8545164ee8b1d228703944714b7b97460fe45bd51418c6e18f45a8513f969240e681c8b428ac703542b1513d8ec6044a7bcc0a71ef1223e446889107f2223a89dc6e31e0644e62f6801aa26f14b437e513587260ee2899c65920a1133611384cc856b073c1c482f1225a03341d88e770292062426e82b522631bd428f4403805a17e4201512f893615942d8512d819a39ba895c5ef088a1972894c6f70c55449e0e983b68d43087c135469f8d3e02343504cab85420b22653c1fb07a11de66558c0f04f6329a3a9c75302e5100616b80a50d66366204cc45d0052026423f83d91e861ebc72587790f86100429784b0a1c7186487151258aca060a891c577098d44862b98410a23f0704087511d86020f1288cc5d32232083288dc2790c0d44662be84c68b171f4c2c551178432097288ac6e122271b6c2945111813a0b54887c7d91c461cf40008046a21b0874708510b84720d32884c61521c9391e16d8e46a20f1ce43ca51058d9a0d22783cf07008933be2f0860698cf1b7436b85248c670b843c3462f8c661b5c3174c6198c233bc0c88c6698c3064c0c68c60a2071b9c38b5101888e197271dc2e11c7543fe10c90e8a1fb15ec2a550fb87ba10da712c1b91c4943e626884ec9f0b002c0018f84a1ef0c841ea50f58e7a1eb420d50f38de242da7bec0e309e534261ec8f7c983730b40948c1a9927048460d4c819926049c0968c809927324c0918cd69a0b049c6844ce18dda1c22615cce11856049c68250f184aa3f6e7ed8356a1df178431850ed8e861ecc75e50eb8cb2196c31550e985aa384220ec41d04bd439e36e86e10461439610c90e385c6097a782c4b11d0f3c143e1474d894210aa3a5c3e10895158e2b18188856b0e9c2d2818880b70de415a805b02da0004003874c80b71dc43b787910e963a1c001805aa1c3153c0b94ea583860b94752474d85a61d32729c1b91ca5437e0e08758a1bb137c1f786e2a1b315942934a7b837e045252fd0d70dc5203e3bd86e921b215ac3bd866714f6203c2ba8a5ea1b707841e050d995261a4c54c50d7893a19541f7844c901f1b2483c47f1901e435c3f880e311f1435e06f80e510b9203e40788a301c227e286ac1670aa5434e02c819aa1a31bb438350cf8d1243363798726a1971ba437e50c98c7a0ed2863c6cf0bfd43162ed85faa1871b2c27750c18bfa42fe36486fea17b072480750bba15e1b3c32550b98dce1bf2274c6cf09d217fa85bc36f0e1142d62f08604a16717642fd4fdf8c0e18140208fdea1630cec076835ca15f16142a850ad8cd242ae2ee864aa15301a416550a7807601ca852c24706bd428e2a3870a9bf31bcc6fc50a18c3a14a284fc6f10e1142763778708a13712b42de453f8a7e1c3a84cc6f50a45425e10383d4a12b) (ReplayFast.packedGroup 6 0x40ca909c2c905961b1c1249211815a01b2907c2fb0785481e2968571240e477c906c7010d961b9c3818d7509da17e448f520b84660154166520984660b22903c52d1775481645191811149480e4f689ef0ce6384a257c56f095e0c742ae844d07de3f7a900c44d23d712448f4c49d0d7d47961cb83bea3bf039483d51dd84660d1a8eccf79059d297e4e1844c8abb12448ec44af895e1574536828d085a3e52257c55d095e0c84146856f085a3e5452f8a5c8abb2a2c257828d0ab9473e2958ac08abb0c84216855ca3870e9c395855f23531b6c6df4b9789221132560c4dd1581297e1fc845f10c3129c363455da386193a257c28d0ade47442b8842d10c215748678a5f172e3e542578ba723022e7a257cf951536433c5ea8f951f7246042574bd58a56455a5cbd0cf14be2f545cb84dd0dea477c8ee4bd5a2de2a2252fd1cf17aa3e54510d18114411576376919f0e4e0e142ae8a5e97ab28648b78a1690c30a342b791d1085a13744308bd51f2a2c825eacb9722de2e54328864f0dee175c36486670a3e335429587011735218626e8bd505360a342b791d10ae210b48d491e510c1479e072918da31e13c2430cf95231a1bc428f854310c22c441fc84f2a31b3e548f383f909e603948c68928a3cf2df48ea88f2a35313745ea829b051a15bc8e88571085a46a48f2c52b0a3e148436d91270abe0e3a8d4d1dd0de2147c2a187f123522d128eed1dd17d6475448c51dd8ca21b3c8a284eea3ab03947dc4bd5851a10b45ea51d187ce126422651cf943a3e54513446f84960b22014c02908de46828ddd16d0e5546d68dd91b4a38f199c70951bb839e074c8898392a36b0e341c886db039a14a28d1c3b70719468618e82caa32b01540cb5193893a47b268ec0831a39462609b8520a2e71bd4371405f810a021c02f51058c7a278a845cb370a6621227e4c08b076d1fd60f387f49a3b060c043801708a52fde31e8b5697ab47ac4f04bbba30e1c025d2c08b02392e1608c8520805315f40144ac589be006a55dc51f0dba44a24fec1651f25242618e82ce83df07bc0474653a3c2285212bc3230d8900a62b78029051a10b45c28653157627f4484825695831bdc28f42579f2a095c5ea8fc91436059c56249fd95762e947418b77051a10b44848f9504ae286c32786510cd2175c4fe8ac102ce245a12bcb991236095c5614abb851a10b455d89091f2a2eec7e48bbe95772e947418b77051a10b44848f951776193c32886690bae27f45db46538052194c55d88bf051a2fda600c6f10a3d2fde5fb8ab4957715bc0148abb0ca52fde0b38e7a970b2e9436086bf05ce124402f4abb957624145c28bc381ca39f25d2c49d05e6017a50dd1730ca1194e2b780291212194a4fec6f30c69242648482af011a114c4e1c3ef1785270617391a2921308bc11086068ca70a3421691930ca63e548c489c1140e059c45146539386282c453825782ce3e4a02fc2af0032114a014c29b23ba15bc4848c01051a10b4014805f16423f24593405f94362ddc146842d174a2eb43299105174100a6845829b23ba15bc01489091802286c14f828d085a347402f82571f921944368908311d9095e5fb86e7232a178412b870116ee14ac2988b2f11ce27f44265195969a18ec1da4671865e19c281ac52d16752fde5bb9035220a2fda81ac6e92069462e31d90ca80bf2ddc216805f1542462c2f082571f7a14ac29888e91662213c4fec0e509a227f28c5c653169d2f662968b3c80bf017c2ba8bd89a3b0a342168b5b15363f2432889310bae1b3c36880e51a3944162f09128a1931b7436b851ea1730e5c38c49fd8a42045c37b89fd0035422e216828d23ba15bc4848c0113c2278c7e489e6a0cf0734066818293fb0fb44fe4d218a5613ba68ec34b09e208cc8454c018dea1c9c24e8f8508a617841f691e497870f843024909805247742b7842d17860a342ba890897ab3e547e4891e9437127435249fda3be13ba484c9fd143646d45ea8c011a3a242485d8f95123d24267e489089a3b03948dd91d098033e548c58bf09437286c5d28ba9174e43245cb4a1ba38e017c50d892b1252347448c4a1b81ca286c296902f178e42e45dc4a1b980647845e2405f80be30024feca1b1452289c50c8a25142627f468ec6e720cd3466296916a98d3441437f4be582ca469247ccde111f12f0e8d08f15093a1c8422983ed07de479247ec4d1239d19c60b2838e895f0394490421183ce066a106c5d90c6e17ea02fd1e1178500a65f2849d092211ec04580870ade479c8ee8b77085a11542ba846f08d608348db828d005246d45ea8f9523aa2d2a014c21105360a34158919523d248045d28b8d170a23f4575858503ce34746908d1918d212bc33886b10052017c1cf83c2a4030a6c146919523d247ee8fd8b3aa3ff03948fec4d109e147ee8f08b2ea3d32f1c4958ba909a20394277852b23d146568ca919323f628a2106cbe50116021c10651fba3c2282a8eacfc91f2a462e8f08bba841b15d418c836f07aa45e41064ca59ade0a0a5f2c56f08a6005c009810707c20fbc8f391dd23162ddc146842d0aea11a4879860519aa2f944f08b3b213e0dcc107886116b2452c6524cd58dde18aa5f2ca1b23aa2f547ca91b51f922eec5f2891b0b0a19cc0728cd4999f1bc43714ca5999e32928fcc66b0ce6))) (q (q (ReplayFast.packedGroup 6 0x284a5e7c0570052377a5dccbb923c22f3a803c19108c52dfe5e38bed14522dfc26880e51f870fe42784fc1864e476a768c16507212ede00a82a8940f0aa41c6498780ae2b047688e910052281c02b8a510aea261a4c7d02f1779261e072842d176e384c333867322162ddc216896f23d6114c1f78cd5131e47844c34bb796ee10b47a991eb08a60fbc5b48bb70cce3e8e8e6864a976f33545db91e117993d4e5e991e117793b467488a0701ca015c4488ed1093a114c4e18575111d3b466f58e9180ae377a745c0e1103131de02c8c76940f015c6ef8a07085a384c3338deb88d21afa503c0571bbe10b45034ddfa3d6113a4fec9fd07252f56197839297532f542274ae78db61b7c3154a07940e2b064e191eb08a5281e5038a1f23c215d45084a1da40a384a50bc7cf0f69015e2b78056939742ac48b49978a5643424aec3290d8d248637489b2923f1834303840b1f8124661cb8dea9143129c450490b864e0f3a479c1e7078923c674586c691df3a4436348cf8dbe370a45ac0e30fd92276216889c914f0ca404748a1878a0bec363489d8bb6221c35f489384724702448c34d06921b4c36684f10bf21bfa447c0e51f7217fe2968a7e88c30ca47684199897a1afa02bc5711752015c0cc88b684771bb43934199833208ec5d4805714da470c216846115ce25742ff8ade88c310b458e8e130cce1cb41cb88a1077d015e0cc823b0ae2433c02b8461111e23cc449892112320fe411c8f52911f10b42b888bb158222d2230c571085a22744538ac11145015e11d819900ae265c0cc823b00ae47442168461148e2b0470986670e4e1bb4530446181ca233a02bc42d095e433c1bb842d00ae433c2308ac1142e28742ee888d8dda1c9c443c6670c9511864f989ed0dda471c393405788c2015c4ee446193de46044f6423b8ae208ec45b823b16422ea411d8199085a11822ffc0591c26199c7d1446193ae252c529805908c2129c58e82391c260afc33382fb0d8508ee2b891d1033208ec443888d11e6224c2ff8ba9123117fe11c83f9111e24a42ff86cf0bb213b4490852b1ded223e30086390bfe248436791cf09d922365d481990ae208ec44391d1085a242c446842d111e0adc45d488fa3a210b447a88ef11ee47ac7098b69089a199c47883ef19a92236216888d1122223c4e5490b8ae2242c6ef82b7123e2da490691cf122d377e4778239221648345b9c4eb2065242e2b8888d15822242443d1d1085a22b444388a716e6270c2268491093a242c5b488a496e710b45b988a69b731b6c85b4b73913a228c15bc3f91f2a118c15b915084772ea40cc823b1b72265e2168b7292ef03948e8842d12ee377c52e497792ee265c4ce83f909e613c429584cf18012dce072895392a62dcc6efc05908c60fe45454b73a2162dca6dcc42d175212ba5eac3270ab9242e677862f04da1b0a11dc23b121603942af8fc3072508ee11d8ba9938648025b4c5dd0ce6192a11dc90b23a210b42af83930db61b7c4d8823b15830fe44e5ce130cce377c22f49c18e1226d613986c080af015c7ca423b93ea480c70986670c55015e1fc8e1305be118c8a8805900ae086c11d900690c30bec430490b833247ac2268019113f2704154456780b20af2257c93f143227c41fc81e580b2118a0eec03900d906662b78571095e482c0cc855f072207740f291ef0646023c6dc82ca83cb482c90383b683bb020c045844d002601b48d04199833215bc2b884af23a2077486791bb23860e5c2b585671402240457681e51721159e2b389b5113e242c47d49b595d2242e3748bd50e01227e0f28a668acf272c44f8de113ed07760cc856f0ae212bc905856723a2481c0ee8ba912162e9a0eec56f0ae2066425792072416159c8e881dd1206242c48041dd8ade15c40cc84af240e26ac0ee8aed03ca15ac5c841dd8ae2482c2b391d103ba2bbc485c6e722da1c020eec56b03b9228617d86c083bb15c4355842d16d207720f2c1e715820f1419782fb24120d1a0eec1dd065e0d1c11982c905f60f140f38a6683bb0ac41c68397077e2b041e08b93238a2e246f681dd03ca0b4c709848f1c0d0d2e485834a833315bc2b891d1114206644da91b5117f039445f521584660bec16451b59536233e5ea8fb8833315c4450856b2386433c0cc91b511ae233c468920f8a5a46e2902c6671e2946d62578571114246ec2b58199072e433c5b491b511860efc17d82c9046635d429688b8a36b48144554199914212bc2b791c3219e10b45b491b50332483c542419981ca41ec0cc51b5a42a485c29689b11366432e31c90caa2db14ac8b648a18ad615bc2b884af240e22828b6d1b50a3e0edc8b648a196d22282905c085011a0c4422682cb002601b2903c3212425159e370856707252da618e846e9583079c1c9838d02ca0e5c0cb83c300aa0bec16548a1895e15bc8e88571085a481c4508bcf121e2da450983f923cd242e36984f0914322845e9920b16d922860cc890b114248342959181158224320ccd21701ca0d341a48233065e0b341c9805502ca066290bca11241627aa903c571240e2a6c2969217241a229a90bc52d23be3ef45145207895e15bc2b8842d240e483c48e920b11e9483e9078afd24162b92907c1e7242a03948d2819b02ca01541c882cb072e483a90aca1d13e6482e1fc84632416) (ReplayFast.packedGroup 6 0x483687c83f3230a42bc302520b869648145ee920702ea2b6467090d10a560dcc90584a70b8607ac426520b8d7e1b1c478868f114d0d2e2b8834a904b0dcc384434ba40a15ec2be834b0dde42d467787090082178420883df04de18c21a5d2050afa482c5ee857b240e05941a58b35164e473c531434ba41a29941a586df176a29da1a5c6070c0a08cc1f9834b01c629dc4128bb506e6485e36d8708a41b2874835843314a5482e5ee857b240e05945ac8a6d20d62cba7f2c3931fca0e3a904c3010d6d2f762be857b0ae2481c0b28a8317ba299a8f0c23323c136e66dc91a0a40f42ac8d091dd8c0e0cbc8ee4bdd94ea13445ee52058ae205b2901c49b0899480625391a98b0216f2467cf9302ca233c1f990f89b8346a46e049538a62254a8fdc5530b021caa8f5cfbd150d215642a8dd183d60f120b6c16d134d355637a8bec994f15446aa855682db15f40b6423582ea08d22c3c36d194d08d60d08dd082db062c8f58a45149e290c51f84d10a5a0ddc87c83fb07ea292c4a384ef1af6360406e858702da1db46ba82350e6947d62c090cea3d715ec52051e187e618328c9d193164d41a65b69069176635ec5ed51dba156370c44e80110032104430451cf89a235ea8e3c011003210428e2c0350509470e2198a1aa36b1c0436584eca34342ac6e18606a3272c1c58c8bcb16414616128860ca17742ec428516d8a62211a89dc6e914d542ee2978b3ea15f179c2f28d4ea1571b7c2f3889ca0d32ecc2688b909ff3276c8c289d69f833a441c647718dce1dc27dfc1771b853e26227849b093a08ea7a9c24f06b935560b28d549da31774334864c9d4b0f4413c83d29bd714ec8684d558b0237aa6a8c4d722e5353e748801b02ee2272688cd111aa216ec68a4d118b6e16d46884d139a26353c2dc8d549d230cf419f801a974b2ddc2278ba50a5137ae8d48bec9bbf0e9c1e84dd597fe0c044ce4dc1874e37541c88d1d85e61ca2600c38d1b961b8a5f6c3a70e552f7653a8d7b14ad2f562048bcf87c211325e5c43314392f1e21990ba977f09bc3844bb9895a2cc25dac5dd0ce63fe46fe4bb1851a3b425d4c1ff07a52da62198b68919f1814467860c943b16147df90af02ca1b3c36586510e360a3450e4b9f871e0e4c178912695d301641084ac18cce1ada479c30111e52aee18086b88d7725fc5758b61173e0c04256863b0d75297e2f08608943328643804a2987c2114247cc4d711f128865aa863d168928663738a9c9417161438d49cb8922297a4bbc4090c0924ae37b913a91f314ec600406b806e02ac03548bf83d616fa44ec3931b820e3a014c89d1bbe15e4014489d8ada00a2447c5e70482181a121c5e70486181a3edc059032d12be37b86e280af3ef46ba8239132900a62578a6d00ae2b0401484af085a37ac3338e1314d100a602b8ba900ae113c046802923de022c22883b716ee00644bb82a9071a1b6c4e5402980523f040148057175100a601484af147100a602b8ac10fb612bc02b892b005224ac2ba892b085a223c333849d0d22114c00c82a90afa46ec709839711f22e22447d1eb17691f6e02b8ac10fb6015c505889d117d1f6e257888f00ae10b445f85db0fb62bbc57686e716d22ba4325866700ae2ddc50c47db94e22c642168b77120a176c3288e13051a0b7c58d86ab06ee1f6c2c28fbf1bda059450ec39707211f6e333860f14321b2c3ed85510b0619f250cc6f70e0214ac55d47db8fba1e843ed876b0d961b342a8855706923a944c8ceef078124168c08a6a917f12bc534488f935612be02b8ac1095e015c447919f23de0eb41d7844f1762023a447c88f1536015c257888f1322433c50c8b77120a114c1f6857d0dea147c29588bf1f71286650c8a21144d223e447857500ae223c5058a28911f223c02b8ac0911f12bc867842d111e1bb4393866714392ec619491da943b384c32585dd1511272e1f68bb0911f287402b84af132200a448290cf085a2ed4333857d1c26272c4478a8e976b114c00c872d0e4e0eb41d786db0552023c2be8d1d07252876257842d143a26c24c8c4af00ae24ae22789058dea3db2329c3f921f112be02b899100ae194c257842d12562ed4482492b92562ed62be8dde976347d42a1851e96ff0fe45884905921e478448246538ca6015c6ef846916ee1afc36388f1093a1aa422986ef07de1c241398630941712445054a29a3d2113a329c6530aea3a42329c0571582194a4fec165051a0e4a4c4c52d16811dc63748a968e2715f45b34653979e12bc02b842d0ee2194c4c484d113fa3d4c2ed8e131f2a0a342a88f930e2605945ea86d493fb134437391e114fe176c44889fd1f79262653e86e71312176c4488fbd09ce27f636a899f89d60d1481949899f8a2ec2329c9890ca6134437391e11422176c32886d5051a0cbc4fe4989940a3f145074771885a26ec4c48aa309a21aac1bb8a911c263e5444882df01ba15447c9848f037a05b43b887d1230219f24c4cbb517962efc4c6852d130f08e46ba49778922464a4a9c0e31f7112be02b8ac1179e261c02b842d095e03944a986f9133e25dc2ba91fa92a712bc072842d145226242ba8952945312bc0728bc716fe300c268857520d22f72505c4bd089d26468f58f8893132ee4885898923c226424cfcbed2216267a257c42d141628a425791e10aea)) (q (ReplayFast.packedGroup 6 0x1bc449b89f714d925962c286f10e0e14ac2a185bf03d6210215bc1df153a077c4b886cf03be15f458b8433056e27f459348a183be15f4367896513ce2f2c450857b15d5279e4fe88a115bd25964fe88a115dd19c61cb86708d9f15c44b2857114f215c40ef857d13ce295436789fd8de227de29d87068d9f2c648a882390d9d27c621982b693d703ec1ac49e989e6454406c823306b9279e37887fe93c716141c68393072e059438d86cb0aa5274625685c2939b14bc32949c98a561c324c8c52f12ff038c8c8471d8b0a1c74835864d072e2ec24b9c0e3069924fe82e889c83bf15f40ef493986de08aa41ac30120560e5c5608dd889ab176c32643659bb2128c8cf41df8dda05b40ef8dc117da05940bd858122f20d942bd84d51642379c59744d589aa2c342aa8b2a89ab1354529855514c920862198e128a6b08e41a344d589aa14d48e7884512ca1f26071910a8a6b379c58444d593aa473c4ec4365874e0cdc1b2917b0d7608841ab41df83be20840b68b1d15aa4344295854709aa21220efca4b101a20840ef857b0ae22c6226ac1eb095316fc2c08f0d233d077e49c854d1f121be40c58377147e10cc41a85551f2a384c197833f02ca0a3433382df072208ec1cb83af0b02360426a893f12e6047c0ef85350f921dac4c8834883bf16f42df80a30952077c71449739c26199c11d85811f2a0b7c08e89970b7a16fc05184a903d63894421853b19d124fe6f589d6927315ec5674821901a41bc41049379496134451f83f90866360487c88cf8b6a117a450cad911422b32410c16d0ae2208459589dd109b41cc42448219486134441083f9119e213427648cf87f210cc15b90f90a5e1ff2410c82120ee038c4ea48a188660adc4ad484d8a5e213241ac4331f2a27f42aa480d86d23382405c3f921890d0e06c8d20848b148c292849f0b6105b62b8857d02d908d6296870282db05b4122880b240a1bb41a18db9074e2fb46ec84a304690d0e0b6880b240a434429583430af620345098a0513d620d44fb480d901648140b68245068615ec40689d690db022c263480da1a214ac43689cd0a8620347da81eb114121b6868852b241920d621988ce90170cdc8d081a51ea51aee1d3917b10aa0aa2122c57b02da0d0c122920513b643cc35d89f1127e28944e884ad1576199c868823b0a5646a235dc9d70dda1aec4f48939141a27342568abb0cce19a411d8a090bc2406235dc9e30d76272449b830119c20dcc1e281eb10151aee26884ad138e24d455d8d810cce160411d4245866e37ec35d8a830d7615ec58d86bb14ea1aec122833709a220d41278dab06ba0d9c06c8e7f10ad20d612286bb12e60cdc1278dab06ba0d9c06c883510da3a0440248359d0220d2436c30110d925ce19b8b6b239e05946e1835d01b203c474088768d770cdc6fd86ba90ab0bcc77646bb848a0cdc401857b02da215454c89e712fe2d8457590af095a2aec35d86670de618b431586e304ce353a42ac2450af621544f38b1890ab28742bd8a1b177225cc56f8301049e36ac1b3885497730cdc4018433049e1f7c1f990af0c1128762bd8a6f143709144f3c337049e42041ae424582da15ec12289e71b82286c0b2906893cf091419b857b143a2f7c4c98af90602481c8344245866e279c1228a1d1789091619b8dfb13ce0cdc401857b02da2ee45b3898b170e2f2457884ad215e486455d886f0cce19a40788bc106ba1bcc31582450dc6353e1f48d4e93cf0cdc4f38dfb066e15ec5dc8bff174e26745be8b01095a375490c888101e20d7411983bf24360aea90cc52f1f69279e19b8dfb13cd4796379872894370d9467049e7866e15ec90c89e7143a26024f3d21913ce0cdc2bd921d17722bb44328b63060203c4219835d1b86059450d828d23ca45ea90ed21913ce0cdc2bd8a1d15da0c046e8521b872e0a348bd5219a4322ee419b91db10a1486619b824f06ba036483b49e7866e15ec0b689e7143a2eaa4f3c3371006279c078835d048a42bc6a7920b89be45ca4f3c33710062ee444190af0a5e279c87c520782ca47948af51dd866e476e1b38fea90db0efc1cb886d239d464e19b8dfaa1570d8c7f54bdd8a5e22fa5dcc33714392e3624d844e943b0da47d549e787e62236127860890db05948af416d8afa05b21a5c39722bd05b6436816d066e200c2bd834b13ce2e345c98bb523b62e2c0bb888c93cf0d2c5948b3b0af621b40b6833706962c2c8ed8165239d0d2e2bd919306962cd4436834b1f8a2cca1a5c57b10da05b419b91db02ca41ac1a5488d8bc21bdc37184df11190d2e1a58b1690db15f44f3834310da26a24f3c34308aa1b3c436c337100615ec8ed8177215e21b4446c4111b061822436c4df10d90d2e8e7834a90db1bc485786e2900703e412c835c8fff0da438446cf93b627644f08433143a279a1a5d06b16b10d0e1a1920521e615c4902834b0afa2f742bd8ce121a21b3c3ff880290b316041cb919e900714ac5688a551772170c2de81eb0b02467c1cb83bf06e621b418088028fff22342be8ce121a242ac0b28555146e14ac58384d11bce13bc2c080e3233e0e5c1df83730ffe0c0442c50aba15647748ed488da1a214ac59084d109de038c2a1884c8d9f482c902834b0af6290c9038165243215562198d7b0aaa1b3c2c0888ca4334344295857d160e) (ReplayFast.packedGroup 6 0x255637086df12a92dce25e8fe096d70be43544b61893e10aa543ca8713412bbe295852095d7178c7e38663044229e2571cd8d0e9a1b0a570c11702b92b7e2ae844e95971a047e34ac1948229142968a4e94331b1c50c86c0953b008c80f4a3d9b06295454e49b9937228f254ec0eb06b12a661cd8a2c95170f7c52a4a27938a0a3c5134a8798060a3c5654a798cc61a1c1534a6d8c0e1b7c2f28a678bce0d7452ec0eb00351ee63dc896694ab0ce419d801a940b101c5024a538ee21c02512c08b0855141628785050dc5287608b815a9437021404386a89433125c2634a13892a131a506ca0d108614cc58d4a0d8a6214b44234a0985ee09aa502c0fb13e127de85d8b2493e342c41ae8339003527a65af898993122c9a4f3c0f106bd278e69c8d31077a341a4dcc39b146526ae06480cb0dc507e6043808b042507be0fc81ee933f06240d6499d8bc646aa4cac0cf0a49263610e8e6c87470e8c7a449878dee18b24c2c3df130714947ae851e92f71b9c55049758aee015a4b2c08501060eda4aac3f11d21254625d8f96929b0a2478e8282926f0d847dd4891886e0d5a434c4df21ba0fc242bc80f0e0120a61fc8b148ed3166c86744bf874e3d8a0fec1fd1e3d12de1d78175071d0bfe1fc8b0883bf0eb4348872882db0eb468e838c80bb12fc25b808e80af015c0b6805d166d02562ee864c80bb15ec04a82ff00ae05b402e8fbd0a5a2c7202ecb9d0a5a3ef4548405783be2a0c2bd805700ba077c4a7841714cd015e0ef8057066e26ba02ec05d012a47ac0efc57b03be01743b4852d14d91da60ef805d012a286229acb8d174911966e783d483bf15ec02b857105fe0cdc04a81df0a6a11943b48fbd0f7314b44a5476992a2260a232c465131914d60ef8057065e14d20efc057066e025417f81df0a5a26aa0efcfbd03be280a3a7c1fb07ed1d26213862a80af15ec02b471d8dee1b8c1ffc5eb2271015e1ff80571505105e11c896480af0ffc20b809500ba15c402b871d0dce176c3a48a7509a21b544cf88908e930ffc533471d9726215c4ca4057812a017420b83ff00ad105e2bd83ff13b6476c17f83ff082e45b458d4417882e3ef417f44178af60ffc04a8a8687ff0bfc3a4852d082e1c741ff85850e9e15ec4a5474f8dce08e438d8397071e0d1c0b28df08e930bfc7de83fe882f105c4d3471d85fe105c1ff85710af611962328fc512f51196232852d14c90ffe2bd83fe8e2716042df44178af601741ff8fc5082d10de11f824d0035105e02e83ff1f7a14cc4fb43ff812a29420efc9bb10ae256202ec16d03be2a3c0ef882903be255c389805d065e14d443443f786da3eea02ec9e70e26077c04a85711536077c551818b06ee21a438e805d051a278c53e405d847240cc1ff83f70bb63e543268417057619ac33a809700ba1d243a787690f721f1c21b84b30b0a41ac2e08eef069921a60ef89b88e3b2f2c8a88239141d1c4e0ef8a8503be02544f3857115462a6c53e85db0e3a199c339906b152a059437b8a08812b05b45238095129e0254389894d126e2a0c4d788578472442c5b98d748e2724dc04a87130ae2261419b894d0afa25d4329853123b62012389c94d126e02542b88a83066e15f4389853110ad1c4e3898a5690af21a44f891db10ad21a68ed8868929b025458d4937812a077c414cb910ae2077c2be8936812b15c4520809505fe20a4499894d12a314b46ba90f90bf21c0a414ca4105fe14b404a86bb930e269a232c98713590bfe0ef8a4e857b1a2486786c1046b3d1c35f4095866e1aec04a8829057a346411a863912aa37e44a842bd812a20a48bd828d22be05942968571031611945028a79046a43e41fc83f707fe17e415e82bb1f26379c17f858300ba10e43dc874888cb119404a48298a5a15c44148a7921f20fe42be8a5c905334641cb852d066e15c423287030c721c4c4ce84d109de03641e0835906ba07ac6e181650aa61604414857d219e296a414c367105126762be8a548e270fe44f44465846a346429685710dea18e456886530e262674504816515b611948674a09866e24fc1c986dd099a18b24cec57d15c11c4e2b88ad10ca615f4571868915c111962c08de6812b02548bd828d22be05940ef85710dea28145e284d123f5025619b857103be02544ce898b0afa25e41fc89cd100e03c41ae823320650ae62d68726812b077c1cb83370572025456e90c520fa0fe4119835d01e20f040f58a1c85fb41f435b82b309a90ae658083c103d6476c4404095872e15c419b86f50bb6282450683bf0782286c17d82fd03d6194426a86670912284c2be86c30e4e129c2c08095046617e415c835d08ca03c442d4095a2a240cc15e871307fe02546f34a139106284c7f54a1d8afa216a50dc337051a0e4c0b283bf07820acc0f591510e2613442a985b709de03641ac857d06ce216a509c36711052836578857d13e22b92504c39720562b7235dc3a70d75281637a907f09a927de8ed882293cf077c5384971872e300439446bba2f61aec1108b7492cb40cc275834c926f2f6c5d9899313e22db2450c3f916250ade1fc8b0a83bf0adc0ef816d14fd0ade15b81df15051b3e4cb90f8856f15f42b881df0af6259c53a8b1b13e22c2a0efd0f303be05b42b8857d056e2cac5a58a5917962a2a15bc57d0d9e228415b89651796)))) (q (q (q (ReplayFast.packedGroup 6 0x1be2bb8182805f00bc0374fe180723f82714c52d21f1338e1508391071a1b7c06990a30cc531762518ce2832717a471441918326064462e522b8d023dfa0c9c19318b948a617082629c9339248ae52278c2e21ea750c61705c23a828bac65905513a5e246917495530a3c55484331559024e049804899331a7c35184a30e5532365e5872a8a8b15143834c638c7a43120c7cc4f1932063c6464c5d98c6063462e4ceb843a123474b4191832233aa671c2f90d49306e60d8133024e338a912c22d054d487e1168dc89d2b3a5418344c98106022c2644bcf89222f3a7c7c0410036101c90f408185b202023c6c21b05661e323c5cc4718821e2c6224737989630ec61e8c430e6e3112742c019002e0d04781410d83663a14086412182423122704c2d305663822689c2d30615243648687f303d62342688c8ed11c2161446f4bcd9a22344a57dcbcd172a14b45f349158c2a43943c487d50c7d21ee7c7883f8846002c70847fb8ff62bec41f81e311b11fee3fd891503c221ea3fdc1eb03ce1fea911c36d12153d26103859b1e921752910c47d0965487e020825aa42f0da4127921706ad0d6e1b3835aa43b09a4047521b94aa006c0738358a41b093c67752078bd6109c318435b849e223c6cb860706b60f9401f80e70035481637a87270b4a25f624d844a900b1b8436d8522900325f4402852d1001264e4c089930a5e201a4bec5330a6225f28fdc5e90c5915762ae86850cb947c61938cef0d8e1b04303860d092e178c3548a1b05ee0a0c142836d006a014a8f5c4e10a4932968b3836f194941f62ed907d0bf9476e0208c828953434429584a8a2c30b548b0416f85460a6c02b40c1804203040c6809b02de24ac02351cf88ae100a8d0c0b303ae39428c8c2ef011d45b6242913987ba106a155c2ab054e08bc32e511383820452885c0b30b8e284a876c5e30cbd246648c86c4a1771a0c3604d058d06197a672c5e91f5130be6728d05185d42be32c844ca1030f2c144507f86da0582612c4dd0b4a14a2091c1230242309283ec4d520d308cc14682c8a0bb1a0c7e3504386421b02800c2d920013e2e0dd8f8a974b16045d24eff83a63bfa719c2911c653b1e763841a9d2f186474b90e2a0671e143a19027808e000c12f4009824e43b46d687e3001200048135019863a091c1454fb1807e371c0804f97849633ba7c4c247059d1a76379869d0e513d267b1877b07560ea424b808f01720f5273fc03f082139de19d83589cdb02dc739416d8e520bcc0b6839101a6060a710c209179534c618083c29a331a3c7d84cf389a2336607084ee985b0f3c60ec2ed20852f2e1d583a9011d23be47786be9727165481a8b209597021404386a48c6b197c6be8634807700ec1278a678c0e1b7c2f2880314cd00ee2be803a81df1b6436d80d6814f102c8c2403b81de092c18e860d0c0e0b3c36f86d7007615ec7b7406f814e01ba38dc5e5080e181202dc09700b504ee30686070bca1042077c57b0276336407790b50e3615dc698492b8ed61cfa38dc0ef0c1a0c9c119813b19b242d42bb8ac10ae224ac5e587710e35285631286e290370e6c40d40ef8aee03ba495cb5f1aea26ea161cb9313c903be09d85711b8e0f8c0778d191a6233bc1288241068224aa077c13b058615c46e383e301de104400c85e513860d043038a151ede08cc3728ac11e92371c2088019068224ac5654bcb9e922b2e7de871a81df0ca439d831502760b0c2b880110026094401a82a719de2f2c1358e7f050e0dd4565874d0d52022c07781571cd92b2e09d82c306ea181c36b83e30d7e307479981570a3d0b0e1938a19010a020c0ff83b907a504ee2bd857700ae178c30382510c0a3f7c331813b0efe0b0c363413b8aee015c2f18fdf0cc63f1c17986850c0a181c1288acb07c615dc02b86631cee10441ef8dc7027604142a58d6f06ea30b450c86c701660a22616c37703160ca413d8ebf02ea06b40e581c715de338c6598c2d1c4233ca09dc57700ae198c0f7813b1ade3e2450c805105113e26194827b1d7e3a042958eef82320582740ce8114a62d7a09dc5710aee39dc20883df04f2286404189650b623bbc0d6838f0276444a777c38b1ede1b9477789e91e931c045af4eef95823a067de8a4e9cef371c1938a1903fe3a941fb8e77020a06b2502c40d1409041601f81049cff284c35f84a30d5139b60a085209927142c7b84c818bce181a51ec4df07e1096612c8a3c981f32046108c93181d38a6340865e957b1bdc8f84a1595d63e9a38dcadd15722af450a839b0e3537c62d891251bab075c1c749438736250a6dcc2e705da197a6b2cfdf1f8d336666c8fa69a9f0b9c1534d199a323e9a436c08310d934c650c8d2194361b024cfc0410c0903be00780ef133d34665758d191789347619b83589a331a142ae8fc699d30734066811c99b3178c7ef8aea9973073c0c44c9f851e39ea641c3e10035308e557852d155530762be85710c0e183435f86c10bca371c05c84c70822022c01f899e97732ee464f8c13024e320a5edc5b919712f2e2f1865f0cc61a145e2c9c308952f0619082ce97732ec460e812d19b12ec6090812318452e962438d648e3725bc2c28ab90e361b34375905f17e92e7625c86c4944f289c4a04a15942a398455f43ed87da112a5c9ce6114652af65078e611579) (ReplayFast.packedGroup 6 0x4a5a20dc47f08364a3e057847f0f6a392c70a87c325324a54623928f25254a6672587c308fe128c62b85b525264a5e623929584fe3122949c0a50d6612d2947c5b518ae072c04782d105e60bdc6228c43043a185c12f528d99d631628d0c49d0cb2157c2274a1785660c2231fc61324f2400c50b863ea25f184c3249058a023142461d4e459cce3912800c619091a392c73284231e7b002c871415982b23122733c0a505c63a5a6f6cc4d179f119c5e747d581663cea321c47f2342314a0f7c0750c2a391c3c487a50c86191c3248c5103de2dda321c3970d5e185416a8f3d0cee120c247871118a6315c0eb86430006087462282f12342301c02487450f36399c1db46438d5e185416a825f0f121f546f686429ffb1abc30a8f7b85aa38443ac8e07042e08743e882b1188a19e47fe8dc90c8e0e1444e4f5b8c2a40420f7c1af00fa07bc2538f7b204230fc0d881b71eb53dee24c86af0c2a0b548078c45043a391c6de87891c5e0acc3d2873d188219e432391d108ce31347c18e45980e1f1613e8c4883df1abc30a807d035e0b546298ceb189e12641f387c51ef6312c0f7900f188a391c3c487c70f4a391433c84550c8e11327bdc1c303763d6e62b856518791f161f384990d5e149c22984550c8e12cc79e87d10f8907be6298ceb189e126435782d503de30f40dc81bd1e5f30ec78fc51918ad07be30a807d0aca315c0e081b7187630fc06681ef208e311472387890f8e1e9425a85890cf907be04281ef22593af623e87508f0f30ec81287869ad705c46244ceb99d6400435882d9014a184c23f84210f6a392c3e787d10f86393c321867d096a0e7c2c48dec99d7184c23f8797153b392c210478f988e0b640528e97188607f60fe82b584de31220fecc590c262a746204171835e0ad461f8ef10282005c05e80cf019a07f461e8c47037a06ec62b8c4b16f20f2478f8c4f1e1e0214043902112ca316c1d886b10e22166c2d28377041e062c2be844b18a245b43d787b51c961dac3e887c302e219ec219912e856b06bc0d881b7036a30f462b8c4b19d2047c0a28519180e313c15a8e4b0e823af215ac519056a3114674878f0f2e33ac62182f504de09cc1b68c41188e0ec410d82b306ee0a52675c519056a31146278ce9028a301c08f85130a3633ac62d82f91e761c9478783b907760f1c1c38c470dc60c2c3558f2e99d733ac82980051ef507f66748c3d036206ec61f8c4b016a3d6c0fe8d6aa4e3438c62747dd85ca120c21585190a1a183c62b8c550e2a070c33e90490f521f72929c1451891421e30c83d9091a108a765cecb0a5128360478d191eda125436249f7941a27da66bc4d724a52e262988533171131fe18e92708323064484349458a16140c3714943928a250c4ac4c218a22145c114482d8d420a2a40dc81b105904ae6838c210256335a551c01104d5274e4dc8aa2826304ac098813318fd264e57688d701ca274a400c8011325219e45388669d0f14743714cbfa05a32fa662ce87198a116c6294e8788ba115c6284be7813e3a1c8fb4b7b96f62f9a910c47f0b7612d28fdc59f1ed9041e01f8106a3ef115c910501185c61d4274dc09f096a3a6c0234e8b85be404247dc6ef0d0247ea456c393039e0e3240ec1f50ba91fce3f988fb01c6229240dc81b1039229e8fb8e8b11591c1e27c85c50de21c1c29584a70b02229a76fc6df0cae44d25a0c0d30301229e2de8a448b4f1a1c36044f99b4e40a427c8f570a561afc34086670b0248c42a1853b0b4e229c9188edf1682214c2be8df311d93b7e35f86810cce4a3438b48a7914e2c7c76f8b26914f4a3c4539291962e0fe45a548a7914e3b7c5a148a787f23b7c58745a78b4e229a27cc6bf07e614ac34086670b0248c427c853b251f4a3c38b8b27166b43e459a528f94a24a363758a4889f31b1c27c856f081e1bc47d3928b84f21c22453c6bf0d8e1a1447888a6a5133f7c20750798bba41e2943c1e71bdd4a1626b84aea50733bc13582848bef17dc36a528180b203940cd527f8a663ef293ec31d04b5340e14784d48c8b0c743604093803e191404987d50e8d337e681812719bd31862e686c6831f31840c74bbf8bc21bbc3188bbf19dd49ee1598c46a4f331042fc8c4ca47f1bcc2f4923ea4ef1bc438652758032005c1a05273848e279a938c24705910cd62d28f1481b70cd406d8348a4df02bc78e526d87923c3a3d8cb1b01ca2382239c4730f6149ae1358280a4d31dc437f526788b23c12932c20707ed498e07288eaa4c316b47b6525f8232057283ed07d12c5440e3339102a4bb2c7431e8b2297172e2c299885ea4b714b429888729203240407188aaa4b314b42988876a4af2e6c5d5863717452e8634886c0972b18ec31e8b9497332e6431c8ba0a337466c1c75255983a1afa040c0a50101494e3a68528a4a317a432f52318d061afc91886c0985b0d844854365874e0d948cf8c2d1bb1493e1c58f7518013e761b78f9c985b30b46ef524d8bd21a4c32f524b80c20b3a924c2fb20f9491e4d5801aa48b08b4154524384724302920c6670d6948fe349862aa47b08e47304c1d8946307291dc693047548e637a85af0e5537560e88dd4a46f1bcc349862ca46b13741f6433386660d22919c09d0d66344a74ace950089245e31e8916a46308ec7a38dd8a45f1614881522d8ad6)) (q (ReplayFast.packedGroup 6 0x224624827704de301c62c8c411d42389c3a28c570f363b1c62582d7209e314439b8c3b038e30fc1de915b1c82156462282b118b6089c8ba4737989209dc7638c591c4e315c7538e370e6e30fc0e280bf223d3b1e7538e371d5b06bc0e981cf187602fc0874ea78e7a3a846ce455985b21562750cf211c9138c60e381c5187638c461e47838392074c0e78c3f0f0630ea74ac7670f6e1082713c1d703961cdc61f458998aa0b7c6038153187e04a461d8c49039a09dc13f827d187a310c6238c410432028471344b58f521eca16fcc55204a04cc0e38c3e84cb0b7c1328c5885bf123c7298c5703aa4092132c26518860b8c30a82df1876049c61f81c5039602fc62b82630f0a36b488942df835e071c61f809b1eb5099602181af04ca0b7c25a8c3b1896071c61f809b0fb231243c985889ca712342478c4f122b141c62b426584ca072461f8915024e36760578c0684cb02bc6038c4b05ca06bc1328127189230fc139826f0396311c6208c57013a008c2478ea284cb301c62582e51b3a30fc0e58c57091e394c0118c4104da099404e8c469ca7072c62b848f05ca06bc701809d1c9319e46234d9d8e6e316248ac0af03ae315c24781cf187a301c04d82df1c491cde33c87368f073a9c61e47378e6e316c0448c470e73301c62583bd05ae026c15a8c4100463a5415882b3188a089c6bc8d6f0552313c3078659192a314239bcc070136312c33c8c470d5e390c3cb82b50e820114620467984e631222c4c273188e0ef42acc6af061509960d782651c0512d60e481d3039e30fc61d8c3d0136049c71242df8116020c603807705be0b9416c8c451896311c85e81d3039e30fc61d80bf024e09b47838c4083df023c80782f505d631146218c47043a156404e81ef21d1106e171847b093e124c24c867d18ae314c628809f1d7a162425a4401813e3a8a1ecc07f00ee0b441ee83d90c1e1a8462080231d8d0f6603b8c9504cb008c6eb4261816a3b8a0aac275251a311a0a9c02d015f09dc624402d98b202bc6218915005a31540aa8ef502a6313c33c8d9d1e3a3114009801d188249e410e873882a700b462a841b18ae3bd4626891518863164057861707b2122c21187b51c9638543e18e47188a0bcc0a98c3b038e3b8c736849d18a6314494a8c47014a1acc8fb41539886316430b802d18aa3bd462683d90836315c24584230f6a38543d98dad04c2001c889402d922a310c62c80af1ca631340168c53092e054c62783d904ca311485e82f3189636bc62b848b1d4109966218c5902a6313c30b8e53189a3924723402d9ca624546218c59015e100462784a10cf2311416d821d005a023c77181c9038a30ec6258c3d0e6e09943c186470c1e1c44354402d922a310c62c82ed188e029435987c5043a0b6c6268c4124f200b41598a17220e08f20a9cc43122a19e4622821d18b2394c05781531e3a014c62092790026007439cc74d0c1e391c3c08739189208f413f927a922b2454729c153006a3b8248acc591886316c72987c51229394e62c86af252d245662092791229391679b81129c6b3dc421547dd88560f7c6264679894202bc85e82f31896023c77182e1038a30ec61e8e530eca385488b92a28ab3185c30a8c4f1e26316a061cc5b0d62120c052860f05a202343ee8c3b037e36ec62182ef0c42311482d87d10cf219f4324871518a2315c2ac80c29b7706fc72787611cca442a5c9c6b1014a0b4417a82f1188631147228c411c8e36ec50b47dd884e1f724f4c2d105d2310c10e826584ca1d8c72946758d623ab22cacc5b091a123c2448c4f18ae31442838c5524a2141c8e88b770af216542d28ef713d219d45c98b568e7f189c6278c590122021c04180850e7e301c05980af1d9e314c61f8c4708fe1acc16982b31c0e0c240db879d18ae1f1c808922118a91cfe10d82330c4e313c62c860f0122021c0118049192a1cf439f874518a239ac71a87390f36311c16982b3052e08f4184864724f21acc1f08c5308ce113271ac0b918a638d423f8483189e189c62d4e358172314c011860f1c6a407c6274e35816a30fc048862718b60b7c71a87d9187606dc78f52b388fe12046278c2118ad4ac61e38f0ea537047c093811d18753c2e16982b31d2a3c2c14a413f838206f40db8c3b187a30fc09f929b180d4abe3d68d791ade313c3078420a55b027439e87bf009a04cc61f9021090216d49494e9d89023a72953c1330099375e624826f1881017e1c48563093e075c80792a718a2159402f85170312196c6eb52a7893e075c80792a72557141c62a52a98c8e0aba953c09108fa1d5c3bb81290b7607b41dd8ffea1cb44f487292a58c2a3162872d0e525471f14620510b800e097a78dc14118913b0e16a82db188e3b0c622441b815e055477a81cb0b923134283910b189e314c1ec847f18b2106c251808f05a20bcc17b8c451e36310a885c57d221540460d99010a543142462a529f88464a7630b8c58a537311c052802300921cf43d6878f18b612748b68c50a53302bc8108c07004618fa321c48b0c86315a947c3cd189118fe04f80488837100462a8ef5189a0f6462d8ceb0d5a311c13d863e82a7054c6244401815e11fc20d83dd18a24a64947849d2536185c62182f7011e06bc0e581c918ae312c2da8401252d4a6e23f84208837106c94ccc5b19d6) (ReplayFast.packedGroup 6 0xbb473941138cce1064317405f988a0acc703404f816612540168c4f02a630fc0048c59011e4a5462380a1009e1f5417b82f31896310c62281b5077a185c72387851cca1ddc3cb81ed1a2616cc35584ca809f31646278c5b0c26311c0598009011e0b44027919104e209a462282c718820acc4b5404f98b2313c62d8613091a054c61f8c470142310c31787c510f6212c14181b3028a30ea016cc59005a0f9c62883df189a0f5c0278c5308f2331423e884102b2314c04f8153187e31542dd84b10f861eac2018c4104f6311c35986c71625013e01680130166014c02792531875013e01683df0a0e02cc009805307d6054c61f810b02be09f413f836d24f218246238ad5077a312c3ea8c5b02a630fc0d9827704fa310c620913d221100b624f8153187e00245b085070a32315461d802d1886189c62d8c5900be013c62980b32439013e241804e80bf002416882d90225013e0d9809f0b761ab46cc402d809e00b4629849f02a630fc004805f05a20b54089cecf188d017e5b0860f0a3230ec0d9810d1896027c8868e25188a017c61e404f805a314c0a98c3f0a3230ec0d9851116c2183c004848318b63dcc0868c4b1e761c9417c83b9009e3a42086d13d245100b60a98c3f093e146461d81b316c2183c00480b3005a316c047811305e61d9462280799c2a391a016c153187e30ec0d990e4801301e4629809f005a120462b80091d42301a004c07918a600b42408c570012313c955807918a600b42408c5703ae312c0ea8c3b039630fc0e880bf013e16ec0948589021900b603c8c53013e1cdc62181af038a00b461f8439180e132462581d3039e075c61d80bf18ae16e42e9826318aa388c08782e30ece1f2c3e985371bfe4122131c439180e056421c8c0700f2314c0168c3f0992312c0eb8c570b72027c0e28737188606bc0418f1d00a6310401a8219189a38441718c5b18b20fa413145d380f2314c04f8737188606bc041811f02423c7413f8c4121fe311a264c07918a6027c0e284c88b130ef494b44c98e6e310c03c8c53013e06bc1708e38887300b461f807918a6027c0e28737188606bc750875118ae0b8416a85b918963a9c02687430eee0efc0f6402d80f2314c04f81c50e6e310c0d7802d0392301c62582e10ea1027e04f80a31c4d071e0a98c3e838b183c0e281c7180d0fa60048c4f07ce1cdc62182db05bf44cc622426380f2314c39b8c43035e02246288cc507b612c43e187c10f7e1eac3dd87d9239e10e416d82d51882191c6228c4704420b0415441c782a630fc0048c4f00f2314c39b8c430116020c2158fe300260f7c1f48c5108f2014c816811f023230ec71d8c4b039e075c61e856918ae153c58441c58c1e002462781af0116071421583df028f051c62641c58e6e3ab46214147804a3a8a004c7371886002461d81d318960b8403c8c53038e30fc0518147180e11fc20e861918b601e462980091876071c61f80a308fe073461e81af0e6e310c0e98c4b05c21f643df81d518ae16e40a38c070962115474e86ab0eae1ea404580890c1e1a9c388858f0a9a153c6288ea30e96009462641478e6e310c03c8c53001230ec0e38c3f014611fc0d781d318960b847278e4b010607140a38053006a3d0c62641c580f2314c0048c3b038e30fc0ea8c570b7217540e28119108d07160048c3b03a6312c03c8c5308fe1622004c07918a6071461f80a308fe06bc131800904cb2a7472740098e6e310c16a8c4700f2314c0e28c3f08fe028c004826484c71cdc94e8c42838b01e4629847f0e6e310c01681c50392301c61e8c4b013e1f9a03cc263188e01e4132d295180d098e045808304c6132c2ba84c884c701e46038153187e028439b8c4305aa31640d780830d561f14620821904ca362c02992790c1a004c42482df0f2e1e4c73287d904be098c3078d8d189d0b7e61f80a10e6e310c16a8e430616312c0f081cf035a238a132c737188601e46038c590f8a310410c82fb0506054c61f80a105aa06bc08f8145187609943cb8e431896075c62b8e4f227a098c243825f189e31443078fe284cb1cdc62182d51cca097204ecdad0fc501e662c8737188601e404d8c3f038e07140e48c3b187a312c04e8e311d1236b400187430095027603c809b187e0274623808b0106099416f8c5b0ba61e0e35e84ca80f301e439b8c43035e1e0c627861710f63ab61708c4b1d4e3ab470dce1b00991e0e39b8c431d42315c03c81af0f060b7c7538c4b209a3994763850d18753b1e170825d000e1d82753c1c903a630fc0938c3a8f0701e439b8c431d42315c026873d0e8238dc8268ead189508b611682ae80f301e47508c570916313c3c1873d090e31441f3804d00920b7c00e8025189a119c7fa886c9d431cdc62181af03aa075c0e58c3b1d42312a131c07f0e6e310c30b82628f0738bc03f873718861e0c30782629b3b0abc22983771e991e0e71b80790e6e310c0d787831896367462b81d5039630ec750d163187d36762438fe318a11cde0d787371b3a30fc0a981cb0392301c62b8c4b04ca316c624827304de311c620809d05ae008c751848b090e313c62886271fc536766ce8737035e049c16f809b187631240e981d504de09cc6258c571882311c16b80230a1a313c2458ea28e6f392439b8e4181420274713cc3f02a6301a39bcea7035e))) (q (q (ReplayFast.packedGroup 6 0x126c628411380f6310c0668c3d01a2027c29b8c5318b6124c24a8491189e315c2b48c510c32153c0898b2c84eb11ec03b8d6b08f601ec62180cd187a01dc3ab87591c9e1d6c3b78e151c961ef413a8c5b07b6126462786191e7a104e23d842287b7033461e807708f601ec62187570ede1d6c3de827518b6393c72580bd002a31441ed82af06ee438420943db98a2316c23d80770eb61ef47278e4b0c8e3f1c1ed854f0827315c24f9055189d0f6e23d8017001e10f421d83db08aa104c626427588f602f400a84a1094612746278c5718a2153c87083dd04e90c7e0668c3d019e01dc05e8015072e06ec25a85370b1e1dbc18f847b0942128c24e875b189e315c62887bd0a9e43841ee83790b1610f218fc58f0ede12d429b80cd187a0e5c03d8c4301a2033c00a85d30c1e3dcc6278629063e3112314c1bb00ee02f400b821d06f244347238173090a1e042a68c511caa114c3238298863f0c7c32b84ae8ba7005c25a86a50a6e033461e807b1886033c0688009011e174c2c787a1072e0054314831f0d5231143888f8a8c53191c28d86e30cae18a2352c4b50a6e033461e8077037601ec6218017019e0344004808f0ba61d6c3de858f0ede0e5c05e801518ae1a94628854f21c20de4622831f0cae191c371843d07ba147462746a5987a414432386590c53263462245d38ba6315c2458487189e314420cc4191d0d174e28c8c4f08fe314c2e9848518a1174e31484c121ae146c371458f896a14dc0668c3d037603440678077002e1d5c2e98c570b1e11fc28c8c4e8b1f005c06780d1096a033461e81bb00ee01ec62185370eae002423d808f0ba6315c3cc8785072e005462990211dae30fc62383bd06161aac2c78c4f090a3144314860f1c8e311432c831e8c531a8c35386550e3e1b8a2e9c48b189e163e7b9874c8a6f0024048809f011e125c62944b5819a30f403d8c430012316c29b8091013e023c6298493092a12446278c5718a2153c25a458b8c8e0c7c62244b5a0ae12d43f4453798b6033461e81bb00f6310c03b853709621d5c72787a91c96162c6278619107d162e0668c3d0376005c28c850d18ae315438a90491b1a314a29bc6f70c1e316c0668c3d03760e5c03d8c4301a2033c03b80150dc617a418f8c45221a12c606780cd091e123462b8b79189d0c7e1c782ae80f70344067801504d601ec627810f8c4218a4371407b81a2033c00a826b038e316c30780cd187a01dc087807b091a02f400a809f18a6124424a8c5118ae31641ee854f084644bc3d78c450ed61eec8708275887a0ddc954407b815e01ec603410f81a2033c00a826b038e316c004808f021e301c0aa80b318a5043e004808f01220344067801504d601dc03dc1c718b612343078d6b1c9901de00a82d100ee12c462d826b00f630ec06780d1038d01ee1688009063e12c462d801500ee09ac34a808f18b21a043078537189e01fc03d80bd0b1609d4603810f024e10846248c3f0f6e09bc3a39299188109d60a9827704ea02cc0288c3f188e314c09086b3109d162e168801500ee09ac3078537189e01fc74a458998a640840598c3f180e049c026453780ee143c2588c5a8a1f005480b44b1896201da264c0b31db10c7e03b831f18b612c616c8e48863f01dc168801504d60c7c2508c4f093a31441ee84a318ae01dc03f80bd002e003c30784230f5e1dac25883771d2243840e380d5187912c618f869b05a2005400482af188a0b741dc8c4a863f01dc16880150012023c18f82af188a0b4c62384b10e7e375a258c3290d450c7e1688077002e003c00a8e9109c20b0613581c78c3e285203bc07705a202f400b800f002a002462182e305c20b5416d8c5b1896311c62284b118a6071c822808f1d9e30fc60382c106ee3a441c48c3d063e0aa48a383231882401435286a30046315c39085b9099203442728c3b08a6049c628804512564382264c60f00fe01dc3718f73189e32547828c5108aa435a18fcc4305b631141708c4b05820e2400b800f1d220b8c62d80150cae0c7c62b84e123e6146c06b431f98860b6c62282e318b6196462882e118960b041c48c3d06ee0b5462381c7208a30fc2588c5300fe01ec05e85b90a9e43842c587728583310c16a8c4700120b440e382e11896023c16d8c45002a372418f83b0838f310c1708c4b05a200240e383b905c6316c24e8c510942313c1ee84a318ae0b6c62282e1189601fc05e8377071230f4870876d1c964a7a0e3c2e318b6127462884a1189e0f742518c570962314c16d8c4505aa311c1708c4b00fe01ec16880bd002a1c4434b82a9055e0b041bb8389188230f410c854f21c21db43b987350fa6008c2c78c070b72071a258c2e318b6002424b8ec288731c9c20dc6d70cb90b7e1688481001244b47378c3d017a033c270850d0a1e313c37182df18a2153c8b687af0f661dac3d490e10b260ddc38883b885bf39bc00b82df188e106462d82e304e6310a20cc49d0807195482842df85b20b4c16f8c5a82e301ec0b843e98c2a0b8c12f87890f8e1e9420d42e5890612346298edb189d098e1368c4083ab120c1728e4e838b0b540a98c3f014212840d981c50c1e10ac7f1850707ae0f7c6288c57189a413c81687a7080631620e2c2d50142086412f8e150a0e315c24090de835f310c10c8c4f21c61e243db905282b3) (ReplayFast.packedGroup 6 0x39c42708e68884710ec6238e41084510ee21d80d1189e0994621861900f630ec17389e9188910ee0688c4f04ca310c30c831f08470344627848d00f630ec0dc807704ca310c30c8e38863f0344627807b187602f40048091013e023c62984950922315c3f28c5084cb0054132831f1c82311c1edc2e904d50c7e132831f00f630ec0dc80d1189e01dc1ed8c5b189209dc62c8c070c2639321edc265002a282218fc0d1189e00542468a0918b509960b2807b01a20c7c1328c5302ca0f6c17a842300f630ec0dc80bd0012125c736808f187e1624059873d0eba301a132c16507b60bd4211860f00f630ec0dc80d1189e01dc23f82648847034403d8537063d106603d8c3b037202f403b876087b705940688c4f00f630ec004831f05ee0f6c23d847f011e314c81080b9016630fc6238c070827049c39c43db80f603440b2831f05ee14dc307807b187606e40688c4f00ee312413b8e4d180d0c7e0778ae70c561b7406b4275815e310a0c5c025013e2f9c2598c5108aa4362088c0771d45034603d8c3b00ee02f4068847b093e124c62b8c530382027c3b040d180f630ec03b8017001e0024215860f01a2314c0888c0702a613240598c3f00a606cc134811f1c8a310a088c18b188e0344629801709c210ac03d8c3b017a0024088850718ae070408a8dad04ea047c0938c3f2042446213ace410c1e01ec61d80772066310c087862701a6316c61e848f1c4904460c58c471c82005c2708db300f6148c8128e1b0221062e0688c53002e10ac004818b0172056475f859481a3005c215860f00f630ec03b809f04ea315c2838c55005a301c18f8111204a311c3b28dad01a238543a19027188500b60a9802d025230fa18fc27518ae141c03d81111b5a40943a1826084eb027c03d8c3b00ee02f40e084810ec10986720804c81a300240c582e905ca0342088c07b187602f428390250221062e03d8c3b017a005c0c582e905d60b9c6218c4b188a10ac3078a7b04171d8c723418b80f630ec03b80bd0012023c7678091016a301c61f81270366388a089c679188503462878c5a819b1db47328e0c80f701dc05e8017019a033c0688c3d00f6044c0c58c5b05da0be41798c471896311472083790416313c28c8c570832314487084871c55082e03d818b18b60bdc62182f3188a087403b820b253a097a105c07b0316316c17b8c43019a30f417c8c4b05e631141bc821d05da311c7208113011a01dc05e80170f02399472a876b1c9e0a640b984850c8e082a0c5c07b0316311c17382e9188a310c130878104ea183c723427584c21e0403d818b188e0ba462182e7188a0874938807b0316311c1748c43019a30f41758c4b05ce31141bc80cf072a199c5bc8f9118ae316438a8615159109860668c3d00f6062c62382eb18960b9c622837905d2310c10e8113011a01dc05e80171caa1dac14c81730c8e1924105c54d08a631420c5c18b189e0984621807b011a005c134842a8317098462180cd187a01ec17a8c4b05de31147208113010a01dc05e8009091a1d64746879b031609d41dd83bd187e082c62442759c82156462c42619c82044c1308c57091e09d460392a51c8243fc951427582263d6c62c42618962390408980771c9e14648008c4e822701ec04280cd187a01dc03a81bd036206ec62b8c3f18963cec0a982f518b6301c62185191d2e313a03dc0cd187a104c627807b037a3c7a03dc0090226023c1ed8c3f204209d462d8261188e1ac42418091063e312c03d8c4308763dea1edc27518b612c40668c3d036210ec1ed8c5104ea316c0048113011e024403d8c4300ee02f400b80150eae1d643b787d10846443433f8c450c8e367221dc27518b601ec9528c428847033461e81b100f6310c13a8c5b0e224a9403d8c43019a30f403b80090226023c04887570ede104c62783db18a20c7c62580d1019e02f400b910d188a0ee41bb81730a9a114c32d8e86882709d462d80090226023c048807b1886033461e80770c32123420943db84ea316c0048113011e024403d8c43019a30f403b848907b6313c30c8413882630fc0d8887a88270244201c1531d2e301a1edc4030e2209d462d84890012044c0478091019a30f4067807716f2315c0de83da880709d462d84890012044c0478091063e312c0668c3d019e01dc05e8403189e2de41dc8c5706ee06f471590e0880709d462d807b18861864209427580120c7c62580cd01a2033c201842304ea3b7c37142758806044c21d86a70d56002406680cf01a20c7c625842304ea31440478091187a01dc05e83b9076e0ddc1dd8dcf188e0c2c3ca876b21c2146c62b443b8012033406780d1063e312c211827518a2183c7b98413189d09d632a865904ea1b8a211c40302260c7c62580d1019e005c5b5860f1ee6313c209905118a1104e0048113011e024403d8c43019a30f403b848510f606c461f8153083a301a201c0090226023c048831f1896033461e80d1019e01dc00b87110e421c943718c57037a100c628848707b7153c3ab87a90b2509d63909134822701ec621811304ea311410e847b019a30f403b83db189e127c2508c5718b606f49528e1087b701ec621811304ea311423d80cd187a01dc1ed8c5b0946127462b8c51037a3b221edc21d08f6033461e807721c618643c4910d0f6e06f42098c5707ba)) (q (ReplayFast.packedGroup 6 0x311434b904107120e148a340af805a301c0278009209a0134625929b076e0f2c61f402da52e1f140a28c5b005a314c0598009015e124c0478c4104ea316435782d11c82054c61f86150432097c6de8e6505661e5c6228e4305e2312a0a2c02d18a602cc00480af0926023c72082fb02a630fc17b82f305f2310c6228c4b077a1f14620878b1c661e32057c02d18a602cc0a98c3f0012313c0a280af18b6125c04782f705e60be46218c451896391c732879722b64a8a057c7c5188202bc0d741458166316400486170c26310c62d82f71ce500b613a8c590d66054c61f802d187607540e28c4f028a1e743e38e1d1e3d05160a98c3f009e390c6258c49028a39ba0e2c2d508fe185c94987c31c96399479f402d85aa390462c8153187e06cc0168c4f08fe489a016c153187e06cc16a8c590d6639040168c5504161d643cd8e43189631247fe827d18b60714620420b89022452016c153187e06cc16a8c590d66390474e802d18ad07f62838c4e83ab054c61f85b90b764a8462b413f85f6316c24e8c510946315c1ee809f08f6087c1138c41188a0b4c09f8e2c836b311c3598e410942126462d8c5104d6087c1138c41203631120acc6790a0e315424f8009188e146461d902504c21d040da8159011d06d604f82f505ee312c62d81bf03a905660fe852b009e00246238c4902b203461378c410e8a1e6c39e8e6b009e082c625821718763bc406881b5187d085e39e8e6b0416312c1378c410e8a1e6c0df80d181220214068826b1ade4acc622902122b630fa105c08504de3104048800904d635bc10b8f0b188907f66eb802302f3024402441739c82013c0048741009a056608f811d204905569498c58824330ec0df8786822b178c30541118292047204dc09b022a30fa021ce41188e027c6298009008601d40888ed718ad04460908c3b008601d408887b30f6e36b43a3911f0002012a090c09b187e3904623809f18a6002408f9025251e397a03acc07013630fc03a81159e3604360278009023901d604d8c3f1c82311c04f8c53001230ec62483cd00ea047c72f902480eb390462382e918860bac62582ed18b6185403a810c82230024048809f18a63904623815918b63b6c0478c4f0922400c1ee8c5081a335bc3508c4518820b740118e02819b00248c88c450e8a1e6c39e87d7011e3ae417b82f5188e316c6258e410d5e12247c68559073e3a2a05fc1b7209d02f62db83bd03d901ee05c815880f318cc621405d801201741768ed680bb30fc6038c470fc2310c02e8c0700ee104a02ecc3f180e1f8462180770e4a017403c912518a212146278627184209aa03cc0090e4a01dc05f8c3d00f20ddc1dc405d821611ec00485c700ba3e6479a86270c4a313c2428c51246a149203cc07d22b215343a987e280ef0bdc3f08c42809f002400b807b1876034462780cd187a034c06a807708f61234245848508fe316c62b8c5118a61594229844b0caa1b8c38f8d8f224a30fc2e3805d18aa0bdc17681291886311c02787e1180d01de03c811118ae05cc0908c4301a2313c03d8c3b00ee02f461f81b301dd02f60688c4f0242310c05e8c5b0222315c60e8c4702a6301c94e9160817b01e40888c5701a2313c0908c430c3205cc03d8c3b00ee21ec0d98403187d01e60908c4301a2313c03d8c3b00ee055403c817918b618646dd8c4b05d60bc46238c451726391c62987890f6e415c8438c511b12313203cc12118860344627807b187602f403a8e41188e0bb4173811518b631143b2861900f105e603d8c3b00ee02f40fe415580f630ec03b80bd02aa05e462d81fd85f2312c0df876082f305540668c3d0222315c2b28c510a9a048462180d1189e01ec61d80770c3236ec82c8c4b0c920bc462241558222315c03d8c3b017a01d47208c4705da0b9c08a8c5b188a1d7c3dd81fc8243055403b82e9188e390403d8c3b05ea312c0df8e4f1c7a02f40bc8c3f1c461f8c0908277180d07f60668c3d01a2313c2a685651d3e31420bcc153180e05541748c471c8201ec61d82f5189606fc17b8c5b010a044462b80cd187a03446278077017a388c08f90250b921e3c0bc8c531dda363a0aac0cd187a0354069801502aa0b0462d41558416055460380d103fa313a0aac0d102aa313a105c11118ae05cc03d8c3b0012314c6d78495187e023c0d980b3180e049c0688c4f00ee1d520b9c0090122027c047849518a504460b98c4300f630ec0e08679188e3124720827704de301c6208023022105ce1328c4701a2313c20c8c5b0c3205cc03d8c3b017a0b9c622820b222505ce18f817288330994623807b1876070403b80bd05da14dc3b042659c8205ce03d8c3b03820344627807701df4a7443d40cd819a108c62d807b18760344627807700120bb429b80ef011e3b3c05a80b9180e30fc629812708fe3892077c42318b601ec61d81b901a2313c03b847b093a1d6c62887b72271033662380cd04ca310c0688c4f00f630ec00481731896106423d847f0c8603bc0474419988e390420c4173819a39041328c4300f630ec3f380d1189e01ec61d800908f611fc0478c53016603be8108c070fc230fa066ce410846316c1328c4300f605940778c3b037203446278077017a005c004808d05f20bcc6258c4506f2033420c81730916121423f854d18ae314462984530d32) (ReplayFast.packedGroup 6 0x1f0c0218c53090216d40aa4043842a002c627851918ae143462a8c470086310c16a802d180e001404880b7187e04cc0db85b7017e07b462883bb077a312c4b287110b221634247854d18b63f8c3498b768017311c0218c4305aa01d439e87ad1c5e4a7412f800b083d01d60168c07000a02440278009023a047c0264049800a02440774043809e002408e8c47000a0244042802d180e013c0048043189e143428a851d0a3231541148c5704d6405c307842718b6006c62c848f05b2007495686af0fae19f403a87110e2a40846258f2b02c5010e08f8005012200b46038f27023e311c0028091005a301c02787ad18923bc413780bb22da3104628804501a2183c210915d091a313462d8bcf0e7e19646224005808639040028c4f00ee0124040849f0136315a040c0811896012403b8005189e00b46038009018630ec0e08c571e7602f462d40c3821a314c03b8005189e010c0168c070a1a146462a8c570b6a05cc3e181548103012400280cd189d012603b80430092310c16a802d180e39040a38005189e0f7c0408c45021a314c0028c4f008600240a2842b201e023c62582f3018505160218e410092310c16a8005189e1264628849f18ae413c3c9810d18a6128462d86b106160eec0468009028a312c0a98711076d054e021804918860b547208077000a313c3ad87a50fa6043462984a118b61ac470382b1093e315c0468081188a412433d8c550c8e140c2859244828b010c0248c4305aa390403b8005189e1264628875b0fa6127c62b904f0f26043462984a118b61ac418583bb0e2a390c8248591189230fc62a85b302ae07e2040c10d18a601dc0028c4f0086012462182d5005a301c7208009043a443482d8e4f0c1e1e443e88741027e31341ef8fe30e9a10ac6288c5b011a19243588081053219ec1dd839b1e4a312a09fc0250c7d043603b8005189e010c0248c4305aa00b46038e410012124c09f808f05e631140868e4f221a1d043078f831b263132086c13f000a313c2498009011e0be40864141836630fa09fcc5918b60014627849300ee010c0248c4305aa00b46038e41001218540f78e39021b312c066c1bf03863cba05ec1ef18b101de0028c4f0086012462182d5005a301c720800908f602f403b8121204a312c8078c45019a314c086813f18b6364c6268025008e1cf462c8e2f0c2a391a066c0cd18ae010c0248c4305aa39040168c07017a01dc0908c4b09063cec62d413f8012043423d80430092310c16a8e41005a301c05e80770242312c8078594821b033462b80430092310c16a8e41005a301c05e8077024204fa066c0430092310c16a8e41005a301c05e80770242312c0048481091e121c6298c5b18a20be471f4077817a30ec23d8005189e010c0168c070012394c62d80cd18ae12042438c5318a238fc7f180770d1a3ba461f40cd800a07f205ec04f0012047403e8005189e00b460380431c82047c286851918aa315c240848f18a6316c779817318961dd46248141017a30fa002c005005a301c0218e410092310c16a80cc800b1214628810d18a6002471f80430092310c16a802d180e390474b8c5b18b20bcc30b8c451c8e1e2471787b70e7a107c0028f80827f3cec625410d8086012462182d5005a301c720847f019b4a7420e40af8ab6060a024c04305f600b460380af05ee316c0868c530092027e3c78c4e809302bc17b8c5b00860bd462582ef188a0b44720802d180e3164024826918823f8c066404980460acc10d80490e7a1d14735879b052e0a5404f8307073219b43ec410d815e0bbc62282f718b6010c720802d180e316435782b51882396c04f86470c921e5c6288741179e3e0c62640cd843e010c0168c07015e0bbc62282f718b60b44046804f18a219240668f83189a010400d83df07ca313c332861304d22d32057c009015e314c71f8c51027e0434627413f815e314c0048ed8821b02bc6298009021a394462b410d815e314c62c8485008639040168c070012023c24b8c5b0c260b64758809b81363122057c04305f6002462c808f015e06d46278ceb027e09aa057cc59015e10a462740af8c1e11ec0168c0700861acc720800919d6316c251849d0d2a315c6288eaf0f6a392c3db879b0f861d1c9498e1d009a16cc61f811f04260eec919830d188a0ac4266409f85a6285a04dc171038230ea021cc470086316203dd29b187d01d62da8f610c7d012e10c80230c7e08f43be87448087044c02180090c2a185c62d8c4f05da3b52021c07b18b600b460380090086310c171809b1d7e023c622807505d6391c6258e2f0e7a013408f810d187640940df8e531c71010e0a2807b18b600b4603804f00123ae42148c4f013e314c2488c5107ba400c3db874704da31040118153009602bc021409f813e054c1314145828a044a0a9c02d180e008c23d901c828b01ec62d802d180e0024171809b1d7e023c62280751c8e38bc39e8145189e123420e4145805a301c02480250fb9026e171802d180e0024046847b013610746278edb093e12646298c5718a21ab475e83e9037a070c10e8c3d189631141c490410432310204dc02d180e026c02140af823e047203dc02d180e002403d82ed18a6023c04f847b094212742518c4f18a2315c75787b51c961edc70a8747192a008c620826d1886413472380af1896))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c1db41c583c237ba0e0c3570db61c2a0dfc26d0d8106f62ec90928317062c39541b9874e062c5f641b59ace198a0d9c8a11645030609680c082f3459c0bc862e835f2f2c91c8d1883431bcc2cf869b0e4d062e1e883cf183a1ca2008c011002a04020bcc2f51e9505ce4ee89d507f2275a0b8c0f901d60ffa0acc7f302b20384072881082b3217c06f89fa82af02a403841558de61caa0a9cf170e55051e1708400828b18fc23f90f48197032c56241419c0a2dac1c6413f86d23fa209ac0c7030504ae01b9210824302a401b806c8227037c09a410f84aa00960128076821b1fec1078d0681ff1a0c77640ef80320a9c15682f3225503461b389e6819b3b3430440c385420b3205ec4ad0d69027e7d380411ead02761248908813703e402640918d061ca2040d22b0326149c875407f862a2e8203ec68119c901ee19086c680f31a1c7a040778c1201d636f835c80bf17ac3a4405d894e1752027c017002603fa024c04901c2038c454404991fe037c4ff4047a4b62e2a022c321079d010e31b86b4805b306c0954025880e103427f89f0803b0a84331400b84a603f41ae400985f2402a003c46d1451001617686bd0659000e89f903d22822d6a000c009188619e40048c43001630ec0168c07000e30fc093800100fe00140488c4701760b64169800318b631146278d6f07b2183c3128c511a1243ac6f640099892000416d8c4505c2312c00282d5188e002c61d802d180e001c61f812701220f1c0048c4100463ffc7808c3c8013000416a8279188d001e0008005016a311c1698c4505b2316c16a8c4300fe001c957873c800f001405a8c4700020b5462192991bad000e00082d3188a0b6462d82d51af2310a000c00b000a02440168c0700060074627800120421204241804318ae316c6218507024231249368c4a8003000c0168049000a02ec0038c51187e0074627800b1876301c0048c4300021cf471b8e2f1fc6183c88587e2800f002c61d802d0912121c0034001987e0024621800b187600b460381270092001405d8003003a313c048804700ea00046268d930c1e027481940099bae002c61d802d180e049c0248c47000a02440428009008a1cf43a28e6b0f36013c622915b004a312a027c7450f361cf43eb8049188e000c00e8c4f000a02446b78d790c1e316c62c86af0ab20c2472183bb0562312c4b284cd0e22191c33b4049800601f40058c3b000a0244042802d180e002405c80b505ca314c61f8c5b0902010c0938c571886312495886331895010e00e8c4f005a301c240848318ae316c3138158803b002c61d8005005a11fc246848b18a64084003cc5b00ba315a001c0031886001c0058c3b000a0244042802d180e002400e811f024e312461f826f0792408405a8c4112ca0ec46238043009201341ba823b18b24a64359873d255e017a026c33706b90126003801d000a002c61d802d180e049c61f80b518920f2481090251e1e316c3c781fc808700b4603800b1876312400280850012049c61f83c9076202d481081b9038230f462b83871e1e012404f8c5a803b002c61d801d00860502024c0052042002c61d81c118ae00b460381590a22043a021c005003a013439e8e6b001630ec0dc8c3d000e000c6218049188e0244042802d180e013c0048043188a00946eb4043a08e07fc7ff402584363c2a00ec003188601246238005012200b46038e03003a009401180771899000e0018c41043238640018c41005a301c0118042800701e403d873d00061e2470a87b7005a301c002800b1876049c61f9021204a024486f8c570a0e313c75d863e800700140058c3b005a301c03c8127187e408403d873d04ba00b460380030c7d01ee003802d180e002c61d8079024e30fc0028091009e38bc3ec81b91d8a30f462281a1208d01e6003800b187600140488079009a1cf403d8c3f03661f6203dc3c9189101e60248c47000e002c61d8005005a301c03c81c10366315c61f9021009a1d1c3e3807b189e399c7878c5a80f700140058c3b036630fc81081c118ae06e461e802d180e013c288807b189a062c3598c5880f701041ef801b0a2e0892026c005012200b40268c0680f30124623800b187600b48888c068093002c61d8005016a30fc0d98091005a443c6034007801630ec0028091005a301c62581bf000e311c05a8c3f024e01e47248007800a02440058c3b189606fc7278e651c7a0124621825d000e29ea024c00b1876312c0df802d180e001404887d90e7a01d46268049003a008c03bcc41043e0014042802d180e013c135860f0036320c1ef8c511d62313a024c00b1876312c0df800501221f6439e804880eb00b46038025000a02440168c07009e002409f8047204201ea024c02d180e010e0bc8004801700140168c07009e002400580b5187e4a6c00581130012013c08e8043042a001400580b5187e02e46298091010a00b46038049189e143428c8c5502c6315c0db90490e220db413c83b71cc63104625839d1ed5012602187ad000a002c05c8c5308fe4a7421040438016044c39e8005001602d461f80b918a602440168c07254e31542868509189e315c23f81b7009a012408f82e118920b7c625400b800a00b46038c470016313c286851918aa315c02192ad18b1010e0058c4f0a32315c2868c55005a301c62381730eea) (ReplayFast.packedGroup 6 0x126e3a183ed82f21abc34982250db20fb424d808d0116158439747418ef6308a39ed23f0a4e0892357c0030e7a000c38f81790006103c39c83f90d5e0d0e36c83ed09363d620bcc74106860894293817886871d4451f41c186d20d7c1a181c08ea329043a0875107f21d4c3678b308ea71d441fc873f0e821d1c3a8c7410e871d0c59547418e821bcc2f48693044a1b8c2938ae68e83000c39e80030e3e000c2078753085a149c3aa83f919ee1d043a4c73f16611d063a483f90e82059c10687508eab2cac5a48b47168613448c585510a56160489847538006103c39c83f90d5f33dc3578b310e932adc5ad8b4f02ce1ba447491370aee2cf2357c3f90d5e1cfe1068b2c8d5f0fe467b8d5b0d5e153c39f81670e911d464728577098a2ce42568d608e930fe41068b5111ca15dc16e8b3882f348ec34981791bb11d061fc87408e8f0fe4367474586d2366a3a1c4d1101a434483789dd0a5641c44244741841a2aca39fcab915661ba489b859b155d1cf658a903b161d1ce60018b490e6f40ec5a14721a1662d3a38fcb2520762c7a358c3f904191abe6b18d5b0a9e33da352c073214e00e408a469586ce36aa33fcb250cfb20a45a4467ba4c62c9233cc0e7112119de3498ce48ceb165c393465b875a1a6439446498bde25f2321c6831fa918fe34990cc8c67433c559436b86d6150c6cd46318b4a148a0aac6f302aa1c9c1cb866706fa1b4432641b19d6606c2315c0f914b9189e1b1820707a1180612a82ce8b130cdc2c444a58d461c9a1fbc2471f5d0ede1278fa680d301a416743718dc20d6205ac53d016907ce5e5818a82130db46fb40b581ee3f5c08486e10a020104545857906c6376c2bd833b0ae61b6c1b8862723b6006c20383f7016a42941f982330dbe1b6c37082f303e60f3c1368631166e000c30041f38dbe1b6c37083b7094902d61b18fd70dc21b6c19d804115160fdc26291db07e61b7c85282f3016a07cc252c62b03da129413d83d51b3e1492252d08102c507ce11983cf07a20c4c19281db03e618ac0478003094a160430085c1161a12b45a340b58dbe1b6c319863f04f609b40b18631016a326231fc6db0dc20f3c1dbc3b70a3d18ce04682ed0b1d0bce32e866305e64892314c2f105a90fde1fb890b0406147c5098f3b0d7d189e19c8108897312e475544f78cd2163435a42e9935613dc17446178dea077c77686bf0d821c9c1d78ed6835f06bc5e58eec8ba7150440e45c99d060b222e3ca2117d62fdc5ff45658aca25ba2b0c7270771126e2b0849b07d9028e2dc80a28b7703a428045b58dc6138e27284e3003502d605a83cb06590b0625686b90cce434411d852b058116a600e849d1f51167e51591df1759165656d88e903ce2cf22c9c2a10595164624e90ae88fb05fc27280d6817f368c4c340a388fa028c05f8f10870f073c1c38b408997020c04584ca8b1f0f3c1ea82030011163622b864a8b1718e48624589874e0e32242c4851b45159629689668ab700c4923455989ba148a2a4c0031a8914de02487f701ca2052241c4830ce9146e5fe8c050c6e2fca28cc3b31d223f9228bc729183a1caa28ac1ad0ae20732287c2d31c9d097e05c84ca84bb097c12e43cd879a3b048b64503893a1d2a27cc5811b0113266c08433119d12d62978cf2896707440c244b18dea0f7c07a842a85c745ac29582e289333e5c4d9448f919a037c419448d9e1a1caa245c24b063a1834186c6c7061a0b3a094c12918110b1e7bc82c68913229c433890301be280a242cb6118cd11ce1ba8c8888df268c45780e5145d11b646280e514e50e6e457839b1161041e6e3810688a7114c48080e101be2802229c8650ff2039440b443da20a27921cdc39b118910ee06f918f19b1108e19890848843328c0918cda883f2d046e98180883b2f7c2978baa88332dbc47b91df16c90b961728af5121e078443a441390ee20ec0f387f688072f7c8ce892c88031fb446681eb11c10fa60c691bc87cb1a0c19a43dd873639d216ac6db0dc208b207ac5ad204503a607480f500350a5e05b829683630b5480440c1836203021ecc1cb1ec90af615e8df880b706ec02d43cd890a43ea114c0b90451017e37b805e879305447494005817200121e3c36724e50ede3928c5c873b17a491b439986420b220d3c6f7240d04860d38120863f1bd493041cd839a382a186c0ad08e505b61d6816c8617126c6f84309a25a3bfa183c3a910a904960928bb085df191c01442eb905a0a22174c03d1bd1053e0a7917e834b15ec20740af83a2031c0d280ae85cf0bcc32c8f9e85cb0b940f181eb11a50b963fa883885c71bfc36486cd0bf60d241f980d90a010b7629682dc85bf18e45a642dd89a243e47f8855085b71b4c1bf42d18de22722160c4ad23510876821821d00f50afe2d48f6c856b1bbc677826f21dd0a6633786b4852f125c00442958a924182140c409216909d688186c284cb0c64237426383da35bc1c6426189f223ba12fc25f17f219cc5ff425f8cd619bc5fa425d97fa30143348c0284a7337c614423d9a16339c0938c308453125c3c1422780b20afa112c6931efd087e0678340843b125c4858fbb016e002210cc3690e121b6c1ac42178cc6197417986a6842b495436342138a4a03144c1420b854a08c20feccfd19ba049c61341ef850207b617a826a83ab)) (q (ReplayFast.packedGroup 6 0x5e40cb8ad285a715ac022419787f23ecc89b40a3895a357204bc5310e05011602286ed216e2904022849b05a6025c5168a4309a2028c4e388cd0662059c1bf885921a9028e4598167148a469c4d34097901a011604b80a3032e011416d8aab163a258c18f81af09820cac36286670d06340c59042db808a065c04b80a305b6126c2ba89f70aca0fb418f85570a5a46bc5998167035e130419582030d8a1a0c2aa8b568aaf15d418f89f7165223840d7816709820cac10186c50d062cec2aacf87126e0cc47fc43ed98462ae216dca43012e028c5168a4f07da291a0e0c58109a501160cb80a3012e15f416d804516322aac58e8b2511ba3edc2aa4045812e028c0cb82db0afa0c840e0804516562ccc2ab8b2921962cb434490cf24021b122abc4bd00f50b6e2ba89f7063e04240d7404585b623ac02288fd13c90116022857510a212d459f42db87da0b6c2ba83fc87db13442aa83ec808b0d8c0224555a1aa154e2c08551a196134a16dcb4911c615d459b84b5109201141b191d513b90116190804521ee0eac1018bcb1a322e720e0c0970146065c5568ab9038215d461141c1957213442ba8aaf0afa231c55881c1052613bc0ed882f01ca43dc1b189be832f025c051819716322aac58e8b250afa23744828167219e37e42c0839705b6154a27cc5bf0b02432c8678b1e89a7433c524449b8afa025a1fed1ad166d08ee2889224832f0b4c11d80a3032e025a1bdc2af1d520bc43944197948e065c5998ad116520ff429681e70b7e160486590cf1659065e56084d10afa126c56e88eb167e059c8c190f9094e0fcc2ab837b032d126e2be849b119a059c6f38581219e432c56b449b89a215f487c83f32196126c25384d321aa460c2c090cf1671134e47088e523ea16f224dc57d0936059c86a85570b0210b48678479232a2ce224dc8e50d1224646fc4439857a2cb21c0c5e90c6908ee04b80a315622ae4552823b05a715d404b42938a62336211dcc23155e15f446381e7038316fc2c090cb0c65028e149916914820a4c05190d119c214ac0e0880d148e290c868852b21f217e473089a683832ab4268836906e626fc838882e81470a4c04b8a2d038215f405189d91786237a051ca4d038211541f6816709a243542c08f930476467c33383970d6a1adc73a838105a6271c05183c0838307045218439149a13441f6816721aa160411d919f0cce0e5c35b837f07021b442fe82b3128d10e65a38ad5106a25a20e0ca4309a2091c0e04343949e0d0c52343fd8afa237a1f6c57d11650a4e1498a4086f7015421684788527291c12b8292868718f452642938526293a182d2490d6d0a4e14986ff0e06203c5ec4293812e0a4c52342ab85560b7e7d986fe855731a4275916a852715d4148cac122d5095e52681cd8c7a293a0bccadb0c7a2b7204bc097147d05ae8fd8f9904ad035617882ab0686487a04bca4101aa025c0b58747148505ae59584d102d6433c39e85811b022d120b5cb2b09a22d0c9188b450bba05ac27c823a82d710cc44341699eaa192468240d5947e025c06a8b2b16322ccc17f8169165e431431c8b2d0ed22ca429691b482d31a0c3bd8b290a5a432c39e8b2c81ab035404b8a4702d205ac5929181057a2c7a0b5c16b219e16042688d81219e16045ab82dd0ed22cea0b5c4d102d605e45ab8b510bb610cc3288e131af60dec30886d482f3171c16f416b87f2202c8598b4c82d3291c06a809702d22c948c08b1f219e48ac6fc81930b0210b41cb828d0aa21b4c1be4169948e0fe404b86830d7e129c0aa842d08bd055634186bf217610e432e8f470dae024206ac09715622ae45568aab07f2035455a843321f205e470940d5955a2aac341874121f1025e0e6809716122c1c26890d119c241bc295884106d241c44ea4097839a025c06a8b1905fe4344670852b20de0da4279884501c6276206ac09701aa07341f681550e8e2c8c0b48acf0866384c3349167163d05a63a384331c263e54333866d0526155411d816902d616042a884d30ef62c6c3ef82c107fa0c1439a850e82ab025c06a81cd16422dfc367409781aa07341f68b1d168a2cac21984d1168e35ec6c0816702d205ac2c090ad11c608ec5a1866702aa15dc325829305222cdc2ef87df0b063e6c16083fb012e1cca1f6cab515622aac5568ab708660fe42b1880a839b28fc06a81cd16322c8458e843307da2c7c3798e130cce2c8c58e8b250c7a2c6459084330e4e1dec5c684c5163612b46b643eda15a2c8a0e6c0d5039a126c1f68b3116aa2d6c2e3c5db086613441fc84ed218a35ec7ca86fb1d310fb606a81cd09360fe41f68b3318c62cba1f6c0d5039a126c1fc83ed0b8e10cc2b1c5631c250fb61fc90c507da2d5a2b1c6ad08bd126e5a2849b169115866d883d489372d1c595843309a235ec0b2816711c615dc59b852d20ca27447cd80d903b601540d641cd956a2ac455b8ab90c7a202a0bcc6670e81035651f8a4102f203540e6849b07f21d2424d83f90d9e035224dc74301a90736376923b0bd2158c0e8900d0dc5035639e8a3f00061c7c0bc80030e7203540e643eda17e424a0e6c3f90e4103560e683f902ca0fb436c856301aa32e439543ed841a2cb426884ed1bce14ac2c0909882f305e41a18225147e29041f6849b0ac2126c1f68747166115861fc87470e7d) (ReplayFast.packedGroup 6 0x23a2022c0ab00e100a65208a350146265c01481c101460a4c2b7857d008a41bc25481e7032901164ed8b290f6240ba014c2930382028c0228043056e0afc0d9822d0b4a13748cf80290ad20e1c8b9831f0dda41bc8688ce921410afe8a288e3166e010c0d9857f168a169426e82ef17ca15a215bc571045a15c459b89dd165641bc42641c1901a028a0d9c3e50afd028e1498ac101460a4c0e08b3f13ca0adc2be88eb0cf6079c8c184a703650ade33f84f321f219ec2b88b328383028c022829303820adc2be82be856f2cdc4ee91df0afa238a0e0c2c1057e15c415b8a3f0382290a15bc2b705a50b0659b8b0d13ba477c4718571165607068dc81c105b9028e1498ac101460a4c2be86f505822cfc47581e70b7e160424642c1808a0a4c051857d05b60afe86584d30b0229148f188b2827f0af447240a385260114021840f057e27dc1fe813f064615941608b3f162a23ac05181e700b2139c0cd42c18aca27dc29688e116160adc02c83671b5609340398c70827f04fc4fb42bf8526011402182bf05b60c8c160896f167e2c5433f88eb03ca1f6c84890f923c610b40b284cf21122cca160d0cb09a616042d282c121f2290a191c3370dea15fc2d284dd066a1cac8b990d70ad20e2463f42db96922cdc47181e70e26433c9078b42857f0a4c0218045057e015c3418616857f01140218337096e0c7c19186f503be023c0308f8885270a4c376901485270a4c15f80448147010c16d80d901450b6e33f84f0852701142ba8a470aee0a4c42887692302212a149ca47052619fc47580e109e213442b58b32852714c48da870107f21b2c14988da857f010c0dbc6f5063e166c7b1854103be0ebc4a8808f040a17520b9c1eb095104fe8ee8042808b290451a81b7027e0afc0228a4720de05ca0d9c19b00aa13cc81783f308f2290c223843f088641420b9c20f0206065440f81e101c205cc522899120ee15bc4ec4173881e325c15b899102e5065644d88e113221fb209fc1b7057e011409f8b4711d22cf40ca836b109d0656070852f032a14bc66c84d10ade2cc20cac1b309e504fe022836b057e011402182db027e065442388f30ff906560f080e1223a06544b381650696378216dc1b7057e01140218401027e447444542bfa0520112148c0e501c220220dbc2bf008a15dc2be81b70ae208b6837822d161627544c88840845b08b416d899105210b6e3a389d885a743e459442bf808a010c2bb8337027e015c15583691b563cb468e42ab8bde482a148c747108908b63a38b28836f010c2be8b47166e2c340db89dd132241bc42441b7895a378c90c8848827f0cdc09f4045949e293452380450521060619b83671fd101162ba8a35030215ac3bd81b716b62d2433f80450d2608345a841b78ad61dec33380430b36291c0db8b13166246045a7863f10422d520dbc77b0cce166c7b1863d22d614c435a9209147e251c40f84a721260c142ea85d7149608142d480088303060429581b715aa2b740bc82da836f15047b18397036e23ac86d8850836f15042958f63072e06dc8b58856836f238c86d8848830315c42be8577148e06045ad8b150cfe2cfc599820d0fbe2d442168433044a2d5a0c0c57d0aee291c02181b70afa291c2b88180836f14b45ec82b70c7a06dc1558ff8836f27dc078804d046640da0cbcd671f51060624d81b321f22cc2051c3671a3902865ad8b150cfe028c59f404596662d6c58a867f16ae10cc2b190c48087065c021804501421bb415f856f09ba16941f2919f219e06042b491d1089a455c29480170a8639ba0c0c1cf0302139420f40a1808a15bc050418d85e20242050c043145a01140508b1d164a06341f28b210dea169418f8335191a433c333832b163e135431c828f20f906365928acf0ae223740c68b1b03ce2b0427c418d8b2e433c48240a1808601140c6819701420b4c26e86f50b4a0c7c19a872b191a433c1d5832b083e15a482891d1002e455c294854b0222163a0c6c043145a01140cb82d3036e028426e86f50b4a0cd439586670d2208b40c6831d05920b2c0ee80831e310636867818d06fa340c5ab437d95821542160c3f9056e478c46d41b795aa2cdc47183fd03ce1bd42d2872b072e0f0c4309182832f15c4022418d92de25844b6896b07f2162a050c04507ca010e021856f0089010e0218ce100860dbc0218045014215ac56d8b3d0ae2165425440a1808a169402180450ad602845678b1b095241bc0f588428143010c4cb8045145a010c0cb856b233e0e5c0c68acd15a60fe4160909b13a213b427987df014206dc36984e9090e38241be418d808a065c2b58045145a010c0c68b0b233e0e5c2b88de111b506368cf839707f213b427984cf0da60dfc0b28569085a15c41e087df031a23820cbc043008a2b542b58b37095241bc0f58848808701142b78a47008a010c5918b07164a18f41698b1b095a490419a4043832e103c523804505a613141f68b1516b619fc59f84ad008635744fb86f50b4a0cd48ab8d5f094216dc64682031a2d010e2a586f50b4a0cd4333804316a21a6c0848c8c87db0b4c523804507da126c29682b70b4a318c10690350c7e2ce224dc63d05b71bf43649093147d065e5208a4705a6065c16d8b5b07db06cc5ec91b485b701141488b15167e12b42b888eb1582460a0cbcacd15ba))) (q (q (ReplayFast.packedGroup 6 0x6c766858b880a18122c4c60d080a247a2c3c5e50909160e6e689aa8acb3edc84844958b6239c424a86be8ac711841424557863a32aa2aac8710a5a217213ac5c1078a129c17d8274852f0a5c1ea455389ae14a22a8c5711eee3b9a28bc6810d7d13e60e386c289e3171435f449b81fa126a272c5cd0d7d134e36e86210a5112fe8a784af89861b1a255c041238912a61028008893703b400d448f846635d2246c9d116e1111e7de8a1e88770d8468e833716ea08fc126843b0196121c38e81710bd203b40738446890f032c257405d8b02017222ec4df0e39116e1048df4888f0cdc5ba8361087f09346e18d1d018e040205ec66b017910f61b6909688770cdc1b08fe8887317a4942441f8102293a1ccc6811fa902d62b58b1881030ff420f8439001629445238a2d010210ec52283f70a66207c05a89a706da08741cc443b87fa10e40058a51148e15cc04043ed8b960f4a040c4010dce1c044598a41145a0fb42ba8a43147e13440b38d7b2302292c52486f70101107e21c841f001603544598a350ae63784522441f87ee002c06a83b314a2291c5168a4115820f0c1f68575081e28fc1fc841f1a6a0d9c4d343f79f7a0fda21cc00b14a215ec2bb8400883f0cc452086e7148613441da85f71cc110065608fbc87fb293c12bca4707ee095c1da43f7801629421f6c56b15810f0e5208531103d0b762bb8ac081ab28d454c8a5080871a0c06a809080531bb403f82dd0d8d002e01489fd149e0b8c021800b074e37e452391811491010e0218a47001600a42b6918108710d0e2b68a42808728b452380430686269c1ccd23d128d0dfe2bd88b28687010c00582e3145a00a42bd85791166059c19089a71cf60a341a18e748087002c1718043148e00a405a857b1166291440f853303c6154c2df434387320b2c1cb81dd01520f4a171ca4f027f04fc171800a827f010c1a18029001615ec2b68579230204fc5228de1072e37e45968b0f1dda03fc333882116990d0e0218b37001600a42bd856d0af2238c5958b0d1bc20e5c6fc80ff1dda2d0c5a2866720f10b8e56a9181057a2b5a16ec4c114190b6e29583f301b23f4a160c6f51f49035606a8168801700a4005893905810b5e0b38a2c85832934527802900160b0405a82d7148d0b061608a4c85af18f41fb89a68583293c523802922d6207c0f4c57306fd073664c872882f304240f9400b946a0d0c0059061149a05e452381e9005207342b989a707ee2cfc0f38de1072e269c1fb8579162a12b405e90950b8107a616088b282f3002c0bc8ddd0051002e1a190d1149a0b041a1802902f2010c16d82d70e22002c0f482e305ba2cfc21e83c310a10b8e26b82e310a2279459f83c381be37941a4867123490b8e17188090a66276a005c179066e0b04014804305ae0d0c16d871103d2135c8b983c300060b7459f81e7223a25bc005824721621c721e1c5d709ae17ec2fe83f3046615e47e990b101fa359c38e83c3162a2d5c27b8b50878746041bec37f10950b6e16b820f236610041be8d1e85af2d1c1bb82d682f30d0c1e1906107860b6c56d8ad5068600a456e817900862b4c1f689c707ef135c17143ed81ee15b456885791fa62b341f980bd0fbe10cc8598667085a2b647bf8ad687870b6c55282c10786271c2478e7c87870d0c3a282db10662b6c56a802915ba15cc569853322d50e86076838989ae1c7216dc34321a2293c523834305820b6c02180291166293426b863d05c61bfc36485fb07e63f4c2b680d901ee276c4df928713b10e1e2b68b2a85b7293402182c1068600a416d84d706ee0df452782dd0dfe1b242fd83f30a0215b406c837f105e211c943884486ff14cc522437d91d61fb429988e086ef422c5a442db80860b0416b916b149d0b5e47182db06fa2cda0f4c37722d6214459f81e1230637cc6f081e9078a12ac0e182d70eb21e7c1d0437d83ce460c35983c4868700a429d83430a561c0c527436b8b5a023a1b2c49708f10d2e2a783cc86470f2c28b42ff85fe0c8c22c845718e10c8e69e845d18e50bfe63a8d4108b634fa0c4ccb92472062207dc0fb1a390bbe19b83f685bb18f4427853316790b6e3818b4885a7099c87342c18af600a215fca251c3d0ade0e9852881470a1c0518282845b1a8c39740a38162014a021c5730053010c01480a306de0d920e0c291116906c617f8b2a814729040218029074e028c18f8d552472067c6e783d3016e08520d7c01106b9067e18f81ae8147010c01481c1014606c44fb40a3808600a40d8819f0382010c01483a70a9615f437a8d551dda48e42d685a502da023c11680a310a223ac21d89e48147010c01481c10a96067c2be86f51aaa0e9c77692390b4a16b40b6808f045a0a4c05191b10c7a0a4483d8b3c814707040218029033e15f437a854b1aaa0e9c77692390b4a16b40b6808f045a0a4c08180a30522334a149cb37228a41ea116c3a7066e16248af906703063dd49278db7002a005c3718ce31ee617ca0d8c6f506da06e20cfc19f0382010c0148d550b4a15fa0cfc04300520e9c2c381c1008600a41d3854b0dea355477692390b5a0e9c0d883d31752067c047869d000506c61928ed2833f0e9c1bb81ff0a2e45c4047839105ee067c6948c7d1a6606c469741c1808612fc01441b39eea060c19f8c00832b082404740a3a2d6) (ReplayFast.packedGroup 6 0x93c36f86068f3f0cf414f8589872622b409a43c3870a360c2c441e9903e0b741e181e905b91e761da8a508f370ed48628a908f333dcc294479783c219e23cac4270f27152c4c1479180b231e23c7c6e9104d1e3600b845c8b0737348b945378b060402024c5370092218a1b5c5af06d5070614881c111351e2e0058b268f13200c53647878812183233cc8d503d6244230ec0f50c3918a619b86788b0f17842c345d38df2095a269c6d709a5020637c80808b1716742e940f58dea03d21ecc0b707b1120e0058b4a870b17942c54147870a18a2011c023028d0b6616c848282db02240b647858a823d2214bc7b912dd096612c82968f0700fc7a247818a823d8c2cd8efd03a620123bec063232d1dde2a58da28eeb03f41c44773915a468a157c2cf059a0c3c157476f9d0609cc1644671849a412a2d6c90b064e19c20bcc5ad02f10e8619b83a11a391db601286fc8ed717ac9054767804a0ed23b2c24d007e0d7a3b1c49b086e0d7a3b0c427070d1d7e1d783ad011d10fe21f8daa8eaf0d9c52a87568ebb3bb42d68bca8eb72b1c31c8ac28463099c1184757a436005444841798dea05e23aacbf10c722fea162c2c51fe5062e37981a1031519e61b386791a3900363e7800c8ea7265437147478e8e18ec48b4751a00e35ea118c29f04610b4e16984da8e933de48184747924618e448d47458602089a3a1ca8d0c722a4a3a0cbcb1ec51cfe18c843c890f3d8c7d6877a85a70a7c169416fa2be45ec0ba816f011d05c60b884868e73074c39547338b5e3c5231aca110a5a27e22e4c6e9151103062a780c0813b019404e417d863a31fc6b782470c69046e2e4828481af0cfc270811b02fa035a232c31f033e020c0ff84648e5f04d46e14721a4723464776471f875e48e2389c803049e29b2023c0470c721552388ca910c722a5a37dc56d10d51b56540863914fd1a6e540852d14d511f619f847c8aab2e242aa467b864e194614582890d420bdc3604275852e093411f8274870f1b8419d8982852f0d5c1af80f914a909d63158a5506b1075e0eb81d30a4107561478cfe835f0cdc6d581af03aa370a0d7c3371b563e7c1c64109867206ba05ac6c1079e0a5c3634025816a09d40128387049e181c6cb85730bca1b7c73f835c804b042405a83870df2093c44786070dbe17941ad8a490dd21c044fb849b0049165e4368e6c84eb15d405a83870af2042437c8a490dd2093c30386df04e90e1e08483868b2b31fc123831d1ade0b3c142828306ce3baa20bc0590cf509d61ad8416816b042435780b50af609d21c3ca47052718e452442758526122c149827501690a4e14980b5070e165c3748947116615cc51f8a4b016a2914380852b0a66207c2b68595068a290a1c3c5970c7202d40058b45169615e45868b69070d165e0848a48868b10cc1f981e4852715e405ac0b502121aba08bc1170b0d02d605a8109052615dc2cb8b1f0c720d1458e4597868a042400587710b2e16a631c8a468b2f3f4459c4293816a04241498b1f0c72122c58e4293816a0a4c245810900160c7475b86c10d8e286c25d8e05061b165c1644293816a04242d48639063a0c34149406980d20b3c032813a868b15f418e824b24962862186d1b704960c3205ac0b512ea269c16e86fb14820d1432840b582121ab416e80b513c2277c49a89bf0aea0a3c4ea916f086615ac4ec44e791ca18ec47440b58df61be40408577068a258c55588dd164202d464f43458d3608cc306860707e6175c8c684e7068a1b52357ca490c76293205ac16701691ab637c8ac105b90fde58f863b16450b7608491b91491042616e857b02123e5c16e810904eb002c37c82570ae622cc5228a5107ee09d451a43f78ada410c5218667245d042635681088503251c526902b1469042616e86f90212095c1408a4b128e29344598a3f07ee15cc52243f780b23e6c219834282131be408482bd00760b741408cef046642d41f98947116628fc11388611ff5042635786f901020b7402b8109001628d44598a4514a209d60f382750b0a0d0a084c6f901020fdc5228533103e042491141d1901e25ea0d9c1d10365171e1278a050b8d034612780d08db3101c19c849a8da702b40ee46cf88660a3c02c8c6e8d5f15cc16e46ad8af60b7220bc9f70e010b7652082dd082e093c67784168cf7038400042dd8cf6105c16e86ac8cf719ec4d346ad8d5a269a33dc4171aea08cc33d42dd8df20b72356ccef04661a6e8e088b28cf707cc52f466d8df22b020f9c3f32369062e0c581f31c4237d220bc00b14a2105c7de8a470df2095c18e86f91582290452585750d8228fc33384d520d2454220bca51082e19b2338c3b9010a09a44a64417882e1be404083ff86ce0cdc6d58d1d047e093407383ff090d105e20b8a50821304241d1868b1fa919b61e18fbc882f3ef452389a71482292c20b894686c70d8c1d283a304061192328c9a71166291c5208893128d192634584290c5d18d68ec82848c6711842fd42ed85da0a2230bd0ed1e721a5c2254611935604022fdc4b90d8d17de7de8a2a8b8f093c2e345dfa4b22e3c29988628bbb223c128801a8b8f182403b85e50bce126a2dfc7011f7a1b343748347144516ee342874a8b6f24340f081e710e516a659c88e5163e477c4ef459783ba0b2a2cac71b0c0a1b742f385ba8b1f)) (q (ReplayFast.packedGroup 6 0x50e384841e826f0d840a18179212e0f54104814d026e08fc126825f06b2032c0c5425f86c2050c0bc813707aa08240a690970dc2062e0c5894c82f30c9c0a6c14d048e05340a1836104be425c1ea81f70f6605e41ac86e10db60cec19c8ecb06c210dc21384f482f3050c12f814d007a0d8484b83d503ee1ecc11f80cb09ea1bdc0bc425f868a0d840a1814d049e347412f4345829a0f441e5831302860d841278353046614fc214854101ce1e1483f81190aea48b41a2913488530d840a1814d0ae6093c01e8353046614fc08080c7085215d41c98345851a0d12214c14306c20534127825e87a3050c1b0824f007a14fc31385730202031c8af841e829b050c1b0814d026f0d5c36d86e106be0f54318813702f305e4765414d82860d84189814d07960f442a0878520fe04643d343d186c2050c2b9835f06ae1b7c36d87510c16050c1b08dab04bf14fc20f414d86260d841af83570286116c36d86e107a204dc0fb8ecb011e10a43da414386c2427c1b08143016a0c9c0a1c14d02860d843ab87ba8287050c1b0842704be0d7c1ac833b086d097e0a1814d06c205e6145803d06a608fc3d68621051105360a1814d06c2097c0bc835f06b2395c19d83b908f20f9c21b4179829a1ea40a1843b1fc60c4c18c806b0f72093c1268f0908f2132c76d4143829a1ea421d87bf0ade0d8449b8327185a0724318823f049a1cbc68e83590dc21b6c19d8793028605e43e0472f8f9a1cbc09b80cb22b22e746d447c185fa16c23dfc43b06c21efc1ab8dfb0466174c5ad8b511fda2d223dfc3370eca1ee61b08357067213d418987b48f5315e40a6c361213e053227cc54b1e8a004c5b0842b0f52148a1c4c7b90a51053621d83890626053426283610f6a093c00185d309f2350a3dac357050e0ce41354765849e107a21dc43b241a107a1c4c36107121ed41b087bb06a6093c11f828904c6107a1c4c389029a10ec3b287bb007a0d4c127823f01961c7407387bd8a9627dc05047bb86c20a2a3dcc13d0a3d0e261b083890f6b34743b2d17d083d0e261c4836106a60a2a1c4c0ed01fa0d841ab83890eaf08fc27a414d864e05320a1c72f06b21b8436d81428e5f04dc3e6852087731d945454363a3a2064c7f1414d86c20f543da8203079e07240a6819f07720bf417c8efb0d8905361ea8203079e072419b83631a3a36ac079814d026e1edc39784250ead1cbe2908c670946168c2ae8fa10e5d1ede7998a130a411ed61b083d51b6a3bec3634145803e05123d9c1371cee04723d8c2f5108a214c2c288468a6b14d400b8450882f105c47542bf8c0e33bc15f44218bca1d3220bcb15164a214420b896e824f1084096812719091ebe2f487ac8143103c05047ad957a117400d47ab9fc61d347e34587998a32fc65e42bf8dba1b7c36b85e50b0e0d7415f82128f53022c70f4769a4de1da23d3cdab07711e6e1ed828a8b5b015c152917a8143174c26280a089f32d6c58a84ad167d048e2bd857d081d03360918c1e80ef01dc07e80cc89b31b8426c849b06b90d162e9896f162a159c47542f58ffa210463b87ec831724dc0fb8327185a08fc0f682f5031616b419b895109f207b20e8c34503a10fa652a83e886e30dc42804783888a1d5a3c0cd670cbd1da66d8835e8ea300fc3084415807e1052365c2091a3118c61ab833903dd11a62348b968b6b005c0098100880b10147ed4493866e16d212fc49304bd0086010801f00010d168a6834489eb0a240f683ce83df07bc1e744999e3a014c07e835e85030cdc68e84990501132636f83f089331b7c2f585ed07d3126c1ac43dd910a2f8c0f18930868b47e45ae42fd811a3972140c4f50dc50956878825503d31e0c1af41d1a2962d620dbc6ef0ffd051e86186fc82430f741f48e7c81ef292c07b8575028e03dc01281210dfe1e7414081d08243051c0db80f703d2150417e80250dfe0744090879c85031b243bd856b0cce290c32584330c621b2a0dbc147093203dc0128345036e13247b1839705010d1624c82fd01ee00940db87691f2e132437f877b0d921ba42b586670c96296c2198a76836f15dc07b414783d203dc17e8577004a051c0db85750ad61bfc1da87711486256453188c5068a42d20dbc2fd036e03da365ca37086628ea318d20912910bde17b872885fb126407b81e9004a1da437f86c90ea2051c3bd856b03a2199c52186cb0ef6199c3188e1305fa10cc4a44751876a1d4453944c9876a1bfc36684c88ed315d407b4751876a4a443cd46cb8c9610cc52c46318ef6199c18244c9918a26ec8418a72893315cc07b42dd84664302087c6f90c6103de35685790d5a1da40f480250af60b7407b810f0dfe1c0c365852b09910b76012857b05ba1bfc38186cb0a5628d424c80d9099315b47e983f3147e132445c894f14ea10cc0f2449998d226bc4d4889715d224ca16ec0250ed215ec16e8781147e14ac2b686ff09321b2c7e983f3099222e453a84330ea113262648a428f03036424cc6ff18d21ba424c45ff8bfe29a23b4c0250df20b8c3ce463195821c0a300c4dd0dea18c20dbc5770915051e37a91fb0ed23d8c2cd8541036e3c643c08e3503ad048612a877b0b363d8c33386b70d6a0bec2538601059217540a381211fb1043e07b810e8d2b093c34a47a58db63aa40a387288f431184362435b86b6) (ReplayFast.packedGroup 6 0x45464182f2821b0d844d041018772146a051c56908d247a4828408383c6078457c4077821a0cdc68e83531b56093403b80f10106028c08085b5018e3f941c78dd5039205342ea4083821a0cdc68e8dab049a093c7f4807701e2020c08085b5082a031c2b58fe5011638042ba844b0b9a0bfc51f414d900a368c2908891157a3632086c0770a7e04343b2835e821b043429f8076821b028c20f824f1e8a07a48c240a38ae601da041c53900ef03c40a680f700ee3fa436d83370106028c386810c814701dc12380831fd20cdc0589019029a03c42a581b70d3e0ecc051408380ee3fa412380b10672429407e849b01060ce41e786db0ec1020e0eb8077829a01dc0418337087d020e03b814d010603c407b870f021b27dc1d98d3913720432051c1d101aa34ea041c1cf00ef03c40a680f7041e01dc04183371b5634746e181af01b20d4c0b280850932028c387802d0ff221e48d2883c814703c419b81af1b56021424c8315047e028c1318288810708ac041835f06b20dc412686e10db60cec4c28a54810703b4115870f029a03c4107808322fe15e40e2886d023a00b2041c22b0e1e1d94115814d06ae06a409b808301da047436d86e10ada09120e2c0f7105506a607680d901e20ecc07b820f06ae0cbc36d87090af209540d4802d1eba15b45e68abf17662be40e28912845703c403b814d041e08ac11f824d07d2005c27d83590af20cbc36d870904aa08f4436811d181e02cc09b423d81e2093c11e820f04a6303a12ac0f71036201c418905f1101094e284850d085108f609b827b04e21b0c0d38a1a845713ec1af4077829a03c403b83371a3a06bc07680890875028e37b828080ef01dc12780a324ee107a051c077049e08aa03bc0f1029a083c1af8357216203f437086db06721d8c03b8253047a04dc0428acb00be028a11ec23d0059094e385881b01ee201c3fc888310f220f40f38d30847b387c10980890106109c20e41a9928626e40d440a384d6028a03bc35f09fa42c403b822b8a76107a0a6c0f1041e05347f48247214a1b8436d8337016240641158f4504aa004c0e7823d005a207a11ece1f0426022c2158da1083d08ae0a68fe90dc20ce485280fd07d21b6c36f822b047902c609b8eeb01620b3a11ec21307ce109410bc427042d08ae0a681d789f642920e7d09f0a95061e06a8d38829b427c1ea824f049a061c2a5814d047e03c40e78a5500360d643d780c703ae0e3c20f41d78a3228940eb41cf802e17bc08083591a3a1b6c19683e7070d05361ea824f030e093411f89f70a9615240a68a550f5d05364fb854b09be05342a4418787aa061c0e7813704f602cc36341fd93c628d20e7c3d5049a08fc1f484db045607f42bc856d039d07f638784fb0431073e68e80f1002e0cdc1e88e011baa17bc11f824d0742098c1a9820f039e251401687b0839f005c1e88e011baa0d4c2f7820f0a4214ac27e83f114a2073c17a88470b0a21120e7cdd5185e07f412981cf0726196411e84450c3230aa222cfbd16a1094e1c6838f04a6468438a823c845708ac3b283d4865b29e432e418781e20f5411f824d07d2005c1278187066e0cb409b808308750cb607883d5047e093c1268187066e0e841f48263002e0a24196843b8ada0f42196c08901060cb21e8c1831fc90d4e6748e8f071d061e1f48017041e0d4c1ac857900e610ec2b68187181e04dc0428083010e0a9c1e8418790360ecc107818718be1fb221dc3e906b2005c26d8f5d08522a2c2868500885323e420f435387d217bc26d83530dc61bc420f43dd8b6e20da1eac35f06ae36ac06486e10db60ce41ea83dd0e123d14018879309f20a2c6a7819287bb0f541af8f45006203c46d583570dbe032410783dd0106047440f83b301aa094a20ec32d24d50f7620e8429011a0f72214c08f1b720a2a20ec08907bb0cb414543d586ae0d7c1ea86d902290f566d5822b083d0f462d886df0db6154c1f384270d4e19921e7c79b01450ae637a869705710f2e2d2833509c63b9c224865514aa45ca1e1cfed17a50ee63aa863b0c7a2fa21b0cb830ace24c21a2c4450cc50bf617e8bde86270a3c339864c82b7056c5be42fd97222db45e986b117ad097e7f6887c84b306a44d041fb90fe2e8c2978bd683e3107444141ef97022fbc5fc81bd175506a649883dd21a62e0a0c5c4d30f5905e64968bab1792220c25a8bde82b72e9c5fa86b117d504de78e805300620d7a078c361026e03c40ad81fb20da279a0adc275002603c43b48df500a504de09b80f11bf6093c8be8d850db61b7c19c855b02b6054409c8525077218220adc0310c22101c3054137a13e04dc68e841e826f03c409b827b0ac1050e7b88524826f03c41af835700621b6c36f813722f208ac30841379b56107a078c1370aee050c8c98143242e04dc1b0814304b200646c2857b01e207ec0a6815b049e07ba0adc13706c2050c2bd81fb0a9607c43d981ff062637ec04786db100a127c1c340f186c20f5409b83610286096400980171b0a0f0c0bc80f113ce056c162851482f304dc1b0857b029a0c4c12787b4829b005c37b8794828704dc1b0814d028611941e783d503fe05e417e80090d8105e60d48d1c829b0c9c0a1c14d028604dc1b0835901f203ac855827508ba427c4fb854b0a91050e19b86db06c2050a0a6c57b026d)))) (q (q (q (ReplayFast.packedGroup 6 0x69e04482a9115902fe230813507a21b0c0078b73082d006e00d800901e2040419b81fd0272069c4c385ed09360134018c2790d81006e078800906ce0da4080833703fa04e40d7854b066e1bdc32481a7130e02fc36e85ed1baa24fc23085b102fe10dc00d804d00620a120fec00902021a042f489b5130d0406078800906d2040407b8a4e83d32d5c58a84331665073e14f81ce838b21fc4cd81c5124904061db8100839f091c19b80f10ee60c3c16441c583c244720d8c99924122bf20d7cce9173d069613f82c6830f17b4118416f9f3e1dca0b0c4030781052e0f08894827309a42668772824718ac2f48122826f3f8c791865c824f15cc20740a1811a0284503412384ce082a08ac1e710f1033609380cd182d0406004836907f903ee2a3870e81a33c7413d84ae816316d420a4077806a362c4ae8052801301dc2bb80b1066e01dc07d82751fd634741a98fe900ae17bc004865d0ae20c2c1f381cf0a4102860468fc8805b137c667400980ee02c407d80d1016201dc19b8fe900ae03c407d8dab049e34747f583530a9627dc0508685020225940048137005a21447de8852820302c419b80771fd603ec4fb854b01e234741c7816f033a0ca40fe40a18afa0282058c07704ea01dc05881870e12034436d89ea81a31c3c38480d1039d039e8628bf48163039c0588123020244ac0e880f1076634ea080c0e700bd034636d8fea8163040406883eb07be223403b857b01e200640738115024604e412383c7016104e615685710349048e07880d4822b03441f580770272039c32e4101884e034607883b300ee045407b80e70202052c09185c7242e03444e9825d02c1048e03b81230201052e5738fab0245040608081150032039c03b80f10af606bc7f48357055a093c0d883b301aa07440a581a5148e29046a68d470a9a0fe41e641b18bd644a20d7c6e1099106961d984c503a2052c6a98d471a5a29045238b7f08ae2aa44b041618a9627dc6ab41518c6e0c12080c0e707de040466a921700ee0f842bd811501e20542058c0b103890546216814b81aa0ecc0e88a41148e384c5bf8d46820301dc1f0857b07de03c408a80e7111a04041f79128820303dc0808a8e822b039c2f7865d02960b440a5807707c215ec08a815101b208620a8c1b11481052e1f0814a81cf01dc13a807701ce04e4250801907d6405c0a88161030e1c3c38486db0dde0d6450d86a907920bb20c3c03b083d05861968247063a0a0a0a8c0e700ee05440b081b70d3d05861f581390942085a0a8c0e702a2109c34f415181ce0f7c0a5c41f022b093c08a413987ce09d2073c0770afa039a079c4f309d213b2077c5ef01de0d12073d09f00ee03cc0688feb01ce069436f86e107e209d2079c0f100ee04e42bd89f701e504e687e807681cf01dc0738feb0db604e438580e70a8604e603b80e701a2107a073d0d700ee09d40738357049e107c1f081e881cf1b6c073838681e70ecc0c340e780ee15ec0e7407781e615d4073833700ee18a40798017030203c409c912b035e022411e413981e615bc078807701ce06040a880f30c5204e41ef83371a3a005c7b88623048a11e4002866704561b946ed83d101124184175814b02c1094e5a98b5f0c72120a122ce01047908ae19b8c92827303c403b80e70c5203cc00b8337027208f46ea8b848273054407380770c5203c433881390dae28f41f986f11a3a00640658017066e1c74295822a847b15bc1e8422b81ce01dc68e80d90d2a376c0eb84f3163e432c58e41d789e629c20dac71714fa1614542415181e6039c03b8629002e060419b867101e21e0c22181af01120f4209ccd1d0032032c19b8389015f37540578fe481e703cc03b80e7030219c431480170d2a0cdc078813907ce3dc41228ddb0e1e1b9468e80d91b5608cc19b86f70ad60f4404481af036a0a3452081bf03ae19f40a841d78b521bfa0dfcb0f12d6159c472415194e247f453e413980ee039c34a8ddb081e18a468e833701e209140a88139002e319c2908a3d1baa428c7f2415181ce01dc3148019066e06040a880f3037e098c12281d709760a247a78eef08c106fe6d580f1045606fc31741d781ce01dc3148017066e03c411e81d6848b01dc2a080f2847b375440e415180ee039c34a80f31b5608cc0c080f11fde05420ebd22d1fc9054612b896f11d62c5456e874516b503ce84f80f100ee039c6ed81d71a3a36ac3148019066e0ffc13180f31ee21b94285851d084a054413d814b047a1b0c333816194a21c641cb8ac103f905461448161065241148cd40f381ce01dc31481d70d2a376c20780f11a3a36ac0c080f302a209ec0a5823d0d8629045608d1d01b206c40fe82f9035d08f60738d1d00ee04e402881510f6d03ce07380770c52006419b81d707fe098c34a8ddb01e20604144831501e606ba0d8c5ef09de13cc81784cf07e211240d840f38bde103c0798a3c84571a0434681ae83af01dc83181d683d31bc443441d781ce01dc34a83fc829b2e445d584ad16c5039e0738fe90dbe46ac03b80e71fd21b6c645841e820303dc12e89d3029a37f46018baf0202202c5c141a997322eaa073c0e7035249da0e2c28b07b60a1a0d4c0e70a8601da0a6c0f71529039e3b280e681e711242bf40e786ae0ce436f86db0dc201dc1af80f301ce293c07880f7083e) (ReplayFast.packedGroup 6 0x35c03a84c5017501d637a816d0572023a01bc2130ae200da021cafd107a2b945768af1139a2be201bc04306ce01d410b80d904ae0da408089f714e200dc4c74043842615c403a821704ae005437a836706d206d402181c703120d3c0f6843709be050e2a5814283db13842c1418986ce00540da804300ea071c10983690202085c07886f506ba1b8419c833b03da06240f7802f050a0bec18a832906d61c8429183970a560efc57e8ae515da194c57841ef835a07bc1ec8214836b0da4080821700ea095c078836703ae07f412e8233036a0914530425d84ba07ac5eb83c317bd06d61b48257042e00541b381b506b907f60fe8a9e83af075c581425d9106097c43f41b58dea1b8436f833b036a0bca03ac213049e01d41a88788842f15ec1094179842e05e2109c01500160d9c127860d04263ec4127807580ea181a109c24f0c0e1b7c36e860d002a1bd41b384b11ea613f410942598a12054a12bc015001600547b180f11dfa074c2cd86f5049e181c36e82559b46187429441ab863a06aa122ca33151e255c53e9075153508f618e8c7f217601fc16a41a58f4a0692118c37b034a07b4142830f039a0ec404585a1094907b613581ed05ed04366c386be81db055408680ed0dae3412117c88310b621fc43286b110f90836026847d086d01c675a80450e6201c40398285010a2a8a0a6c669041a1ad4709814d08ae2f745b6422d845a08ba0d5c1ab059d039e0ad85db01ce2dec01b84f716c508be4c78b9a845b2e6c2978bd28457039c26a866916f508a62d083b081cf083407341cf9c3e3be40628f5d0112022c11641c78dea073c0e3833b0b05071e7ae81c6843335fc707872883df054c0e4872a8337121c7b1859b01163c6208ac8c30336028408a41c591ae2a9c57880bf1bdd06f646b883d15e22bb425a8af8836307bc0d88afd15fe2b940de8aec8363052c1cb838f018e060c6ea872d0cce07140d89209216625e41fc8980829740ac0a583c0842f07f4050882a83af075c57e41fda23a255a0ebcaff15ca1ac457641d58cbe19842f7844a839f138428981c79cde1caa0a5c14b100d06fe89d8700836b149c3c941af9e961c9a080c101049e03c40c5cfa701ed05c6203849a82df176430d414f9afa49320a0c6e90d3504fe2d286f50c021ce40a9412ba2a61d6a076c68321761afc6a780191b0d027626b835101da0272021c6830dea0f94021410d8d06010e0218726820303c409f801481fb1a0c18f873308c242ea058c6830ef502be349877a813b03f46b3917280d709e485d401b84de0e7200ac015003604049068594802b03c40048369002a006c1278fa701ee274c30386df0bae223c906860d07660d9c156871300d615d4853809d015e26844988a871706016463640af905628cc05790db12520c4c49240afa1b6225204ec0f712be2bfc5808b0506262a9a035c00906d203c400d888f002a093c7d382ad01ee274c1d9836700d602741e080a183d60784489409d841e257c5808aa7017e0752035c0f71062221441e8879237e1fe2018c56d0a95006e0048369083e005600a81010036165200ac337002a1c4c00a857b002a15dc004836706d227dc0184037a05e13cc1fc8b66806301ac0048369002a15f45388a8f105213cc06c804d046603ca00ac01b00120d9c0788031002a0edc01b4015866e0504046808b014205bc00a843b021100de00d800906ce0da401b8573013a01ac1bb877114a21bfc31c884b24fe2ce204ec101006e15cc01880f1066e1a1c3b98657054a0a34333800906ce0da404e80af0466093426d86e30dca15b40da810c815f0cdc02684d901b21b8c12c86e50ada06d204ec579006d01ae00d8a52806f00241b4803101e20cdc08086870ee60a3400d8367006e15d4035804d04663ad420b8a47230206fa035c0370aea00241b48031003603c41b38337035e03642da80af0e9a2bbc04e800906ce03c419b81af015e006c01885b50e9a2bbc5294037803603c419b800906ce06bc1b4820f13ee152c01b804d04fa2ee4035882a806f00241b4836713ee03c4018833702021a1c3b98659003635bc06c8355016200dc035809d94e22a3c41481d680d727dc5294037806e0a14114806b08f100de398814f08f100c600481010062002407880370202027400d833706ce0134095810909f6006400a856d035e0f440458dd508561482095c2630142069c2b140378012040400d80f106ce0cdc0d780370ae61b0435f84e509e209e402685b50255027613e9177029e013201bc101001200c4004836901e2006c1b38337035e013404e90b101fa1e046b382a50cba126c22480370a563a0204ec04d00120da4078801b066e0d9c04e41398b1208bc09ac89d034e04d2095cd8d0a4102fe41e808311ad02760d785b50a96121432e8fe30a4237548928fe4806f0c2c7f1852080370cdc080801b006e091c04e81cf02e2013201bc01b03fa25d200dc101066e00241b3801b017e091c18e82cf009a3bac01b82850c4a071c30f82d30c2102fe07883370202006c346877303fa00241b38f9f0552372c9428108803703c4080800906ce0cdc0d7801b048e0c7463f81cf009a0b3c361829b1dd600dc0958285097237540c5401b803615cc004836901e207f407b8101003615d419b813906ce1bdc32489870ad61b742f6893f017e)) (q (ReplayFast.packedGroup 6 0x32048f8832700fe17949418035082103d61da846d18d1017603b86f902022b0452681011f4e01dc0c580f101ea050c2958a51149622cc51f8a41128e19ac94091d70d6a076c02e41438ad628fc5258a43148222cc21984d11af6329c16b40f5800603c407a8141a30e1bfa07ac1011f4e062c29580f10dea166c3bd8f630cce0ea41d58cef0d6e1a8c17d80f5087a147c29084e1023904fe072814680ef062c09f860d19de47c4193807f111e09ac03b836d050504fe5268fa70ae615b451f8a4b148610cc8568a4914be0fcc3ef84630273259c02c88e0826b0e9c2f18ddf22360f4a091c4e10dea26548b941158dee47ca084c1f5040a01e2080c0f10e0503e6593853110a503c67d3802481d71a4c87640e790de10cc42d40e19fc61d3433040d79aee419c29140cb8e461c940b540bf8d321a5c04740b980720b12050cb6308662e9a037c06f0e05020e1d4869c80df050437f404d810a0c44178830d059611d4362403f8172131a00acf5700490026183903e800700544068015007e0cdc001876b00de00240418247030e18ac0264083800600fc19b80150ed601bc0048083009a048c4ba4083807e09d419b8003086e006c7df406f800600fc19b80150ed6169403783931dce44cc2b7920480df0054041803f066e13748b985a500061bcc674817f014202fc3ba87768013000c00a800900ea00fc19b800301061bcc03785e90d261b8c89485110c7d002601f8009002902fe379877b0b361e62004c0090099028601f804d049a08fc00184930bd6083201fc003036e107c127803e813b15f439e40759f2e002a01fccef000500c634992510c7e479414e82288023053c1ce4003802a20340188003002a004437a871f063e077c3194011800615f400a86f5013a00c419b80030022091c0c0877d009a0d4c03a80a10a6e019c01f82cf059a0c3c1b581cd0e4e0ebc0478f8506c9028603a86f509ae15b48b9879f0b1217cc14d8f7106d6154a03ac56f05421622008c01500620cdc001801106ce18a41ac82ab241615bc09c40118202027407880150062000c05f80110aea15bc05081bc80230cdc0018575002208fc2b780d680230cdc02681090b6a01d400840c789ba45ca050c031066e005415580c7086e138437a8101000600c42ba80f1066e25c405040c78202000c018857501e20134065856f22be031c91c818281970e5c050c14b02c102760188003049e1a542bc85750a960afa018c0030afa00c400a409b8d0612e43d0408386b6002a018c0030062002c1278fab080a1b7c52a806b8816182a018c0030ade03c403580030aea091c1b38101017e00c441588c301c229c2018c031038901ae004806a80eb13742f9917280d7000c2b780f1000615d405f8367020206f4078810100060d9c05f809d0aea020c2a586f500ea20ac05089f7041e01ac67d82b31a0101d610c818d00e901ae035809a81072004041409d817e0d9c001810101e2032c2b7809c819715d400140bf8af2000a03bc077050902764fb81790137235c41e8aed19e62bc2041c8951302201c679898a8013093c00540038006002400586f50006093c7e78d970c0e00fc44786df02e23dba03ac683035e0242021c6630cba1a6481f40378c2e0f8479c400386d20d9c00a86f50006091c01b8337009a0d4c109809b05de15dc021862b0196050a021c29f0726068c1664037808615c40218037000600541b3836901e215b409f817d0336152a021c36906ce000c03a80150aee010c2bd823d048e299c3de404381e20d9c03a83690202005400180370aee091c533835d1f5e03e40d5804301b21bd40e7808301ce03ac04e80bf22e60a34065876f21cd03ae42d887f0d622192073cb81175607c43298bc8813b020c0ad809d0a5607ec6d186370b02053205fc08302b602740fd86370455027617e80e703d61232041c22d10f901d60808369006e000c123801506ce03c40be807506ba03640cd808305f601ac0e240838006091c01b91d9023501d6080803706d2000c0be8247002a1bd41b380f10dc21b7c19c81a50a6a46ac118820f02360bec0358b0315fa2bfc5728af1160202fc31b84331a3501ae41580a1078900c608a803100ab015417d82ce806f000c12380151f4e002a018c8c31056020c1e24003802a1bd41b38369006e0cdc00185a509ba15ac035893f19d200c42ac406b806e0cdc0018367002a15ac1b485a50dea01ac1a9809d0a961562035c337002a13748b985f105560134106824d19d20f2a001c037066e00541b3806b000625d4037c1391aa200460088134800700dc19b80150556000c18f844b02a9000e078810106d20d9c00a8037066e01ac1aa809d00de0aac7d38003096e03e4075862b1ace16b4152820b075a0e4c13982770346067415c81d7011e197c05d8667094e01d40f88abb100101d617e8fb5045d000e078810106d20d9c00a8037066e01ac1aa809d000501be2bb877b0d06000e7d38003036101ae01b8337002a013411f824f00d6069c6e181ed00de035a035c075006e0134126824f047e0cdc00a86f506ce0da4078806b055647cc3de86dd0dea1dec7b1859b0cae0c2412a4075806e0134127823f066e00542b980d700d601d206bc1a700ae370c0f6818280eb00542b980f1006e0cdc26b9173009a09e413e824d06ce15ec6b38071041e) (ReplayFast.packedGroup 6 0x178c0aa857b1fbd00e601e857d000a08cc0ca80130ae215ec01c922b02aa02da079c74d1b1a1afa05bc003158216fc592867f01e62d2201ec0571cf100e632c810c800b001401989750afa15ec7ab809f08220f7c6e387070aee369c1f1909f04f21c14363852910da0442002c03320520012019c221054e41042d38e78800b06742538003032a00e401e80330026003c02b82a30af615f42b8923110da361c91586a1000a047484f827906de286405b81ad02ca06842958199148a170c2de81eb02e2271c4ad87c9159d06860928198800b1d3c1b982890e12001420d419d8d8e09e484f419990a6210c423906b10890656110800304b505463348150825f074c12c41298392072c8cf4125977204c40948125025e3062094c131025230320b5cb27166a002c241816b162d064e0428f508303078c0f08ad282ff178c0848d64808b1cc40228eb50515029e44780a70b1d05c624185851655059e49480e5174d05365d180e51249051e0b38a0e821f0a3c4de40898112022c35440f580f21afa061c57d0035026e12d82211e51013604d80250c72068c026409b833a018c1da87031312025e2bd801a80c715dc00dc003003601362fa85d2803717d400581a5021e03dc00d804d0d0201f40c98199051a018a033c2390575018e08780f7003617a48808a35003611544a38a511166269c5218a4504720aec37381e70b0a282c38b85c1073e0b62026c293021e0534921809b01ee006c0268097218208cc031814701e9018e15080c300ce018c0bf8e911f8222b43af80bf0882198207ad2430af2252a04bc10f01ee222433b903b117901360c0809b009a043c0a6809702e2006c07b857918d203942378a6502ce1bfc73d80f5227506062b7801a82e3006c63482df22d613ac2bc88b6812f006c04b88c1210615e4537414d809a043c04d80f7003626944db814d134605c44998677030105c644b911d2412079c333877b135d053644b856f135a1bfc0b386cd12420e0c07ac28d2499026e0a0814d01e9013600d810f01ee06840ca804d054205c47aa83af075a110404d404d821e03dc0ca81a10d0603fc399804d0761065600d8579032a006c08780f7034249a425e868123d9068600d857903421be40d382970e05069e37c92431ff21c0a0d0c1a1021e02c407b41a18dfe1b9c0d09186821f000c087819d8bea002a087c01b034e15e408780250c7218f437c85f5035e06740d5839904a506be37c84008357167c5f041a78bea174c00d84bd211d06962fa8080832b069c0a0410f834a065408741a7876a23144c4813f14e506962bc801a8343490c4ac41958aea006e2fa80030035063600b81828037006c8c085d3077603dc023818d1491006e51a801b0342065431c863d008e08cc0d28a93004a47041a3832f087249720d2c02503470e6452441a1938e065431c8025220a0e644ef418da11a1a042f4826d130d025e1988a308037063444b81950c7a18e400d88d911aa0af4468401b804a011c119819d012e1d1c379801b1cc206e4464419d924e0e64497419585ba011a0c6c767076a18f48c088b1117a0e644604189885a0a34331404780ba011c523414d85be1c0c16d8c68806319dc0184047831a011c51f40ed80162c5a023c0ed008d046e00189a6808f0ed4023805d0df20b8c52840ed808e03dc02e8293032648ac846851701020a34150842d05f6129c22f85f90576251a04bc0ed004901ee2ec811a808f011c038c05d0015011e02e8097090601742e98fbd0dce0534012807b00ba025c023807107323f5433386d50a661c5c2c286fa829b025c1da805d1521025e03d80970f3a18e4012805d0ba601c41cc837c823708e42fe40978e0618f47de8aa1004a01741cc8710808f063403d804700e30db4193811b1431011e03d800300ba011c03880970c7a15543f88194812f177c024819480e3062403d80470006017404b80710c7a18d422340718bbe17da023c00300f601740ce81a1004a3f54340814d00e2011c0d187f11f7229a20d1c1030c7205647de80010832256402c8926834306740c4c003076a06220cec00300f6017404b80251faa1a040238bba812f000c1da8096833708e402c8c6a832b3ee492e407b80f6063602e85d28313122463440979032025c501418783021bfc36686e92276420c45e418192421bfa0a6c31923a61d24164411b80a20c94145407b80ba01ec19386c70976130c37c811b0746107a08dc327004a1b1c25d8fd50d0e053203dc327030e06045e0873f00f6410c77584c309761a04346808f029a0e9408d4181a4ca061c0c48689000606020a6c14d07a506261938003031249940c0c573076a06020c3d269030e1a3c1938f63095e2f2a0c4c6c3098612ec5e583ed0e59061e3bd92688303017408184891522103c6548cc112b208e44fa816b8bea05aa07dc37301f505fe2f7834482fb0eec2db41178bc2045a0bcc5ff0e0503b60aa90bb0d060c8418b832b0d7e38fc1d587290f461b6c77285ab1b7e03b20b8c2a119c646ea0b5c3f90f15058693a90dc82b7178c33185bb21d9053e1da80f8829b07dc0ca405d80ba15ec0a680f1021d05362bb805c829716946aa414781ca31a20a1c1a10d261bcc11286750e95040634190ec80ef07dc365405d831601748e982651f2e0c643a4405d831601dc02e860d0c0e))) (q (q (ReplayFast.packedGroup 6 0x9e188802680ab10ac25880548083122c18e8068806b02fc0cb402f9f9a017200fc6ef0a8900666c58f1d0c19004e2b590290aea006401a81e90032000c00f86bf002615dc01a85730cce27945ab84531f45007e2bb8573003e0104009803501ce00642ba80790006040c229802f01ea02ec5998cf3014103d659981310266419c650854f190d00be00980350006114c08180190aea039c03c802f0082007c60a85cd024a2ccc833854f1815039e2ba8019139600d40018013005e039c2b9810308a63042073c5750032272c01a80030026007c07385730206114c64d40e7802600d4428812d02662ccc2b9902f164902ee4948907086623d203cc0e7110100d62ba805d049600d400c80bb00f203da05dc68f09761afa03cc01f005e15d402e85771d6a01e43a0803480f3130c19580ba806b00d43b88013003215cc012814f0ed900d62b985e101a242d401a85750006007c20883271faa423c346868b0986023c08492750f1900d600c80f68027150403c80d10082004c01a40d1933e181a03cc0790c0a15d4020801f0ae6471c09d8233097e15dc00c85d5005e000c125906124ca041c44f815d02c6419c88d86c101ee3bcc1c882c280f301042f280358bc203cc864402f8aea00d413d86c70986223c00c824b113e15d4017807904fa3fbc3608adf003e15dc21e80d101ea057c833819101ee419c494890711ea3bcc219839119e234ac69b8379119503d6001807901a215cc2bb857522aa041c08b860481a309ec63040798aea034401ac6070c1a179401a9120808301042e286c6808316642ce8460803f173c00f85cb0429007e2e8801f0d7d00762f2860a803315d42f18003020a15dc03c82fb01ea48ac7e3801d0d0a1af43528fa70c0a08cc0208461223615cc2ce858b0032040c7fa813707ae012c00087791962051465640f58ad62f1425d80f480f3178c2ae80790ad62f1203cd08d020a15dc00190290bc6198c7e382a3095e01e42b986c71f4e18141f18041020e0464175811f03ee05fc1ba411f8212047a08cc59d1dba362c08c8d94823f0bac1ba854124bd04261d283d2820b178c30285e30c0e15ac2f1815b235600ca07cc221113d016e09e805a815300dc00a40838d26020c31f86f30151014e2be8052818b005438140b782863d5a054c0eb04760e02014c461005101de91a807681371d7478a406d9e6615dc036409988e2049c26340778a4e147a02dc0c50209014e125805c8097070442188dd01be275a024c24b0c1a016c20591ab0dbe1e1c7d382430afa122c7cb82b10bea15d43be847108ee0b34157807700a6000c081820f04c6026c04c8049009602dc209409b8206083c0ac804b01f20f7204cc28d1da2040c107881305ca012e6478c9d1922012c60640778496183423b82cd051a3e9c02d91ab0dae15f42458f97031620945a88a9f1da22a6a02dc31908ee0b3a02ac5e50c0900e60f383c500aa0842013c29b059500868e6864c803f000c00cc10900b617542ba8577004e011c054814d0ad616cc47884bf0d8e007c00c8039011e12848c48020807315dc2b9881d020609e46594019893a435c22586050032004c93e401f897e23c42b585750baa007c293849d00ee113a00fc4bf11e2009c2ea8039003e01dc01240398d8e04242bb8575004e011c2508099007242d42108604807312fc47885750df215ac2b9800b011e20743b3803881333d5c340874d00260c7404d401f897e23c42ea80770baa15d42b985770ad6009c023814d0152016c08486ab0b66007c081820701ed007e0008cc10b0e33246668c17003e330c5848b11086a026474d410980b617542ba8577004e011c054814d0ad615cc35585b3020e0104281841100020f7c47884bf004201dc0128cc31992333460b801f08fe116474d8531160d01de3428ee315dd00860008cd11996304c6638ba50042499a02dc5730aee009c2ea81090c8e009407b80770282016c1da8b2680b715dc072811e804f009c0b3805a8213066c44d89d713c20424148419b8336237459080df0212210a0cdc0e50382042447341678d8e055e13c870e829b09ec363405b8ad615dc2b9857500b617d433f89e5029a23d45b391ff16c505364f285730aea016c2fa867f004e08cc2bb85d5029a114c59291510212059a0a6cb25218e3f0a02dc9e50ae615ac2bb85750baa055c02d83f3216a2ccc0cd8453029a2074931820516c6042468c816716d22eba0cdd1c9004d016e013856b0aee15cc02d8b87120e03948e4405b8ae6009c2bb85750baa076c33391c908a6081c4c98a7101ca134447a810902ce10cc6bd83c50782193c02d846282af19fc48e8bbd23fe2e6a013c0270c1a181c6778f232191009e81485770aea1754363831d02ae15cc207860d13ca2d2458a88eb12de19fc0cd401f803e009c60b41998116448a082c4fd020905f67ab819482e30804752416b808e08cc0b2cd730dfd055628382b4825f0dbc10e40b586de0c9c05a411f876a23b2086c10d1386047c228844b01eb021c04580f4823f157c08f89c30dba178c90180a2823f15b47ef411d8446087a086c9cb0bc63d5c248874b0ada4a22054c0a903b903e608f890d02fa078c57940b78cf2078c3cb8af6807b1bb4284812f233d00ee02680f6800b15dc002403996be03e40b54005807a00142be80390076) (ReplayFast.packedGroup 6 0x6613d827f1ed2181a00bc1571fb900063638001016641bc00c40018002369c363888f0d82405c1428017070a2b8c2f08945065e433c009828906de1a342868251046614ac25380a7022a17ec06983b303b2076c1a380030b86276a00bc2510d8e223c36084970176004c0c98a19002e00b479c8033216a015450d40338a763cc2016c4970066372c06c401785ce0d8a000c017021a005c36384670001005e5df801700031b043638da7177e19441b783731eae016430285e50dbe175c36e80bb0c1a03e4119801300061c1429584a70cce1aac29d852919d2028c00084c1007a25d440f802d00fe3ed44ed8423155d01fe56c895b0c9a25cc087403d99d21be42fa8e591ebe0e4c01e8ef301aa024c62f8d10800318142f28f570dba2efc32883731b4e1c142948ce90146042c009853b0d821b1c1b780bb0006183429584a7092e064c4368fe10d52054c70f8057103e00b40008ad3013e01fc44c409f8302044c4e34001802602ec7da89db0fde295c09c8000805b2b3c7da8b1a802f369c363888f0176004c32880c50bc63e9c04f8aeb0e0a47cc00b8385005a21b4088911480b3397c02c8088818b369c363888f0d82125c05d8013018a064c13592830d520bac25586030dda467c0078f6f019e4452062c4710d8d024e63d8c370126356205cc6c10e5208d43934005800a269a052c0a509021d62055c52b1b4d00a637682bd014e015427080290b5e0adc91c407fa0e62b42039cb1b147205cc411401d96363df44ed400f8dea0af4007801d111e01fc05583290d8e02cc941401d880e0072007c00f0af21bd415e801300fe1c6c4fe85dd01560ca436086c70b2e02cc17580450a7a01cc57040ab863e1c841b5808f03a6335c39340738e3603a42f3860505d2181a027c0b901561cec306400f8dea0314204857b081a01cc07a80130006135c18f800f13fa2f5410c856d01da0af40cf80fb09620cac36380b30cf60db444792831f1e08cc30181230dc614ac197811d009e03fc01280cd0f1e1bf207fc347020d03ee19186c10d8e1a442cb40c58ada42d42bd80f50026003c07d819f065615e4062860d0d8e02cc07f40c59fa614ec2958013000603d4007860d0466031416140ffa16e013c33d40fb8dae181207ac5e30c0a190c82e89c30d0604042f186f501fe1ccc90282f10762102c15291f281db0ea43488eec80d701ac02e400f8dea35546e083a70296015c0b685af03062edc00740c981922872073c3a702e102060b0844a80c7018c04040d981b20f7c6d991f2819f052473780cf0a0903660be8f9e801f06140c1800f01e9013e12583550466013c06c836d01ee0d344f089f31156283c51380e72385013e120824b055a0d5475a80d90466013c07680fb08a214ac062834d020f27844f988ab141e2714367894081f70d540278f5f01da18142f0848481db0d5427f8102818715f40ea40979f960a8419f8391075e00d2040c09700fb030c01d80fb0bea46044b385d3167201f404040c3820e14b42b28107018617d47e280ec820f00ec07d85f50ba602044b1918100fa2c7a082c05f00dd03ee00d857b000619b435d40f59f8206341c840e7828e2712071c5c901061bfa04dc5a50aa23092024c0490dea323404d869906d503760e58da481b713843a940d1a28626c2065c637149902d60238233010f00940b240838e8618f481c405f83522e5492b40598252397a024c0870d2e026a022c00306e901061f98e2880731a04041402b836612ca010c5a10195007e1198038801b092c024805c800b291c0068a4d14a20014459801f1f4e178c7ab823304960fcc4a38069147e15bc4bb8a4323fe290200fc8b30026291424589470ece293c06880b5147e28d402c81e704224a0406f8a4101f6207a002c013000a007c05d8056803f00145258a2d0af6007c1258040803f251c1988e6120be08cc8f880d4800b3e9c4ce8f57000a15c42be815a801b291c00f800d0afa28fa006ca47003e15ec5238a5100be11540228a41001a292c7d385e31eae08cc128834708220cbc016400d8df219ac01086c90d9a1bac326864b068e0d24320821b086200ac06e800c804319ac7f3839700420d2407180bda0de207a010c6d1065e0cc43268ff71459007e02f804514a222cc0688a3f01b602f47d38a4b0cd6007c52080e52106479c01083330da21b341f983fb07ea16343258fe70e2e46dc39a86b9085e070c4a383030a1d007e528804500be02f47d38a4b01a228fc1a18b69178e292400f8a44817b22cc0688a3f0d5608cc1258eb523820d344a38a4101be089c02c8573103e1acc262837318e9017e0228a4f01e2090412886ab0d5e009411985e3068e0cbc3d6404594a201141da8a4e808b039c52880bd1166011451a805f024246ac7cb899d145a1b7c5248bb514950116459845501420dbc4a380450f21017e4a38a350602294490483bf0cde19ac06a805f1492292c2f6826704820cf410540bd94a2039c8798a35017a15dc522405f928e4824333866f0cd6292402f8a4a817b12b405e8d71149626744a340e7947e15f4068c8b301a215e452040d181ca47048f0918c817f1b4c05681991c7d02ee245824b0af60102050c31904ca092c65240838dde270447d405f8bd2034437790ed0c5a017c08a8d7c80f31a4c3799165010501a62b3818903c9)) (q (ReplayFast.packedGroup 6 0x183c003807b0472003c00886670ce6184c30a86c114960bec033828d0cbe198436b8fe30e124a2c1398d228023001c6fe8013002a2914008834c802b001c8378dd1103d004e00382fb077a1b1c1a684a70022291405585c28023000c14a85730aee012a005c00b1469003e065807a801b00346f58006801b001c3768003134e290486888250a5625fc40f400ba1e6001a004c0df0699001e0048007149e000c00780048013293c01d8007800e002c5274007800617d400380f50009001e5278003000e17d400285730011001e0038a4f149a000c2fa8005148a0024006894711e60dfa006ca4f0bc6000c2fa80050012092c0174007949e17d40018005000e28d2005c063148d002600780090022002c00686f50006004c00a801b14fd005637c8015002e1d1c8ef805e802b006c4d84011801a19b400581bf03e63d5a005c6f500161784007869301d63f1c8a483e700220a9408a825100d500460078075002100262be800f001615c4004801907be48fc00a4019801e3d5c00540098dea003c00480710032371400585e304a247ca00cc0190afa002c128805c803315f4012800f001205dc0bd86f5003a17747ab8f03071600da00ac00d0032290c526806f0c7600541fb804116710076006807d00320024011800f032a0084926801c804b0094005401d8b92007438040258afa0172011c00f05420094166859306360924011402580c20194011c09702ee05d401a40098ae20024029800d00fa003c0118701013a1722011c00d00fa17fa00ec6f90039002637c800d0032003c03e8009004200442e48701003b007457d863b17a10086006802280130084295800f0bc6000c00486f51eae3e9c0088e85207e43b434b8d9101b61772010c00f00321c0c00886ae8013003c37a808d0d3200847e3857d0011008600786990042003400c80230022020a011c07d02f10086046829d0185007637c852d0209006607e800e80271a0c05c400d8aee15d4001800d0032003c00e80130dfe02bc49040138006004c52685e3008e08cc00a863b016e0fcc49e89ef00d2229200ec01b001e011c1198003000e24ec4e788a313da089c17d83012176293200cc047001e08cc05780b100320fdc0b240198ad6001c001800f0162007452180190dea166c15c8f63075e254c29580d700ee02bc3bd86f90042040c02287eb01ca11cc65a854f195d00862958667008e08cc25485d5149a129c35a91c109cd007624780468033011c119800d0ad63d8c3bd82f9207e006405a80af02d602a4730812a8033011c11980b1010d00362b586f5001e003404891fb0d061c9c2d080210aea05a4042900e802f006c39b400d801a006c0038003001e00c44d88a6901a240e4634400f81ee001e005800d000d00260018080800f00242ba8009000e15e43564007801600242be86f5000e003c1d38bed0e5200ac6df833f014d003e005800f01e2000c004857d00f2178c0178186801f002c120800b0012003c07784e10bb9003e00480ef001601e42f186f50df2000c3718341023a1eac2bc8575009247ac2a5836d0406014406440098016000c02e8009004a08cc0b289a68013001c005805d001e002437a80030bc6010c0b08616801f002c02e86f5074e2fb4394800f002e015c32d813503fe037200bc00b00ba003c37a83a70e522fb40038003005636fc6e08dc5067e15fc7c78f56801f1bd41d38729001e2fb4005800701ce16840b6802b011e37041048134801f1cac2518728800f169400786f5000e013439386830c7e038a007c04d000e15ac007856d0ae2009445d85ff027e29a2007c04d000626c4003c00702960cd416083ab002e15bc007805c802f1bd42b88c6501362d0430e80c6801f1bd40018161093a113486b85910d26031c070811d1849001e001814b066a18042d285510ade017486b811d018d00060018013000e45a4918800121a214ac37692610b02169401480bd001e005c45f8a34802f295c53a90131505003e003801320de45a405d800f00e5001e00b8019004600042d1856f000d005e000808b0046004c38382610112129c36080170a5616042a1853b213e09e430683f3103e16f400e402380023bdc0aa909c803300040098494800f000413087070026131c01f8d208003000405d80130006223c1938329062a005c29585430a761bc400c909f04f2446c6778fa70c1a1b7436f85e5113e0fcc079852900b633a40518033224e0e5401e8023000e06b42bf846b08aa11c401640078046004c000832706520c5400b85430de214ec84f911b0dba09e467785e501e614a40199127007a1b7c05d888f1f4e227c67483950146000c306805b07e60064295877f009e001c22a802d805a207c06a8d15186e04b465d402d81aa207c00e80550b7200b461a40559a1e0d2c676402d825a2f6a011c01300020c9c1948315002e150c378909f22361b7413c8cef0bca03cc2948033224e00f436f80bb111e3e9c44f8ce9072a028c001860d00b609cc00c802d0efe001c477847b004603546868cf5196e30cc0608d488047349c61c8d691a4a33e46a581bb004500f60fc8ee2805b000400b8543213e446c36f80bb111e09e47d3889f0de21b7467785e501e614a46748327062a0ca40199127072a028c001860d00b6063c0d6802d0736352a019d1ef1ece467a016c0131a21) (ReplayFast.packedGroup 4 0x12052001a000c007000a459c51a800b148a207c0008a411322046a000ca45103e00042bd88b30006269c06f801f069900060008a4d148a251c18080148003046c0068947000e001401c8001148e1bbc11c8e61145a20944ba881f001222ca006c007000a3bdc2958a450dde466441284a71f6a207a002c0051491002e8378006800b0014008800f0dd6002c006860f000e04bc7ce81d121710046007800b001a183c0088a4d03a2472c1cb80d500260a3404a800b1495004e002800d0016183c0e88a4d071a1b7c8d58a4701963fb490a86b680230044007800b000a0034307831d2332191433384971bfa381435480d5004e11d490940118016292c005800d0c1e001c0028011149a054452391ab0dbe028400786730dd6003438c8bb501a9004618e91990c8a15dc24b8a1b1c0a42a4263400b8016003e0068a508017046c005800f0196293433786eb1fda0a6438c8717046e070c0b786b705c2385c052400f800a2674523400b801e001c00086eb000a00340979199063a191412486670d0a1a1c00582a10b261dcc23a80ad00da02fc04c8954801f001c3758005001a04bc32285570cce002e06a8718800b002c2fa800d00060012005c00d14a2251c523811b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30249 : (runProg 6 (evenMask 217) (s30249,get4 s30249 0) p30249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h110 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z4321 u27 27) u36 36) u91 91) u100 100)
  have u67 := (R (R (R (R Z4322 u27 27) u36 36) u91 91) u100 100)
  have u5 := (R (R (R (R Z4323 u27 27) u36 36) u91 91) u100 100)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30249 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,Z5380,Z800,Z800⟩,⟨(R Z1734 u36 36),Z5870,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4899,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5489 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),(R Z7043 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2852⟩,⟨⟨Z488,Z5019,Z488,Z488⟩,⟨Z1197,Z5648,Z1197,Z1197⟩,⟨(R Z2186 u122 122),Z7430,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z646 u69 69),Z5275,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5750,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2401,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4802 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5408,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u43 43),(R Z6783 u28 28),(R (R (R Z1790 u3 3) u36 36) u43 43),(R (R (R Z1790 u3 3) u36 36) u43 43)⟩,Z2655⟩,⟨⟨(R u7 Z342 7),Z4945,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,(R (R Z5507 u27 27) u91 91),Z1058,Z1058⟩,⟨(R u71 Z2022 71),Z7079,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2873⟩,⟨⟨Z547,Z5047,Z547,Z547⟩,⟨Z1223,(R (R Z5668 u36 36) u100 100),Z1223,Z1223⟩,⟨(R u107 Z2237 107),Z7487,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3255⟩,⟨⟨(R u110 Z682 110),Z5312,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R Z1579 u27 27),Z5780,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2437,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4838 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R (R (R (R Z5444 u27 27) u36 36) u91 91) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1900,Z6887,Z1900,Z1900⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u1 Z392 1),(R (R Z4963 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,Z5572,Z1103,Z1103⟩,⟨Z2072,(R Z7150 u116 116),Z2072,Z2072⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z578,Z5206,Z578,Z578⟩,⟨(R Z1282 u91 91),(R (R Z5692 u36 36) u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2275 107),(R Z7754 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3353⟩,⟨⟨(R u7 Z723 7),Z5334,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5830,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨Z287,Z4864,Z287,Z287⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R (R Z5462 u27 27) u91 91),(R (R (R Z941 u3 3) u20 20) u27 27),(R (R (R Z941 u3 3) u20 20) u27 27)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6925,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z453,(R (R Z4995 u36 36) u100 100),Z453,Z453⟩,⟨(R u7 Z1146 7),Z5603,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7250 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z597,(R (R Z5247 u36 36) u100 100),Z597,Z597⟩,⟨(R u84 Z1431 84),Z5713,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R Z7810 u116 116),Z2332,Z2332⟩,Z3425⟩,⟨⟨Z770,(R (R Z5359 u36 36) u100 100),Z770,Z770⟩,⟨(R u65 Z1692 65),Z5851,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2535 121),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4787 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,Z5392,Z804,Z804⟩,⟨Z1755,Z6731,Z1755,Z1755⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨(R u71 Z330 71),(R (R Z4922 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5494 u27 27) u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),(R Z7058 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2856⟩,⟨⟨Z492,Z5035,Z492,Z492⟩,⟨(R Z1205 u20 20),(R (R Z5655 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2222 107),(R Z7450 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z651 u69 69),Z5288,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1487,Z5768,Z1487,Z1487⟩,Z2411,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4810 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R Z6839 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2659⟩,⟨⟨(R u71 Z362 71),Z4949,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1072 u69 69),(R (R Z5521 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2032,(R Z7093 u116 116),Z2032,Z2032⟩,Z2877⟩,⟨⟨Z553,Z5052,Z553,Z553⟩,⟨(R u84 Z1227 84),(R (R Z5680 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2241 107),(R Z7628 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u110 Z691 110),(R (R Z5316 u27 27) u91 91),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1588,Z5785,Z1588,Z1588⟩,Z2441,Z3633⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z4843 u36 36) u100 100),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z902 84),(R (R (R (R Z5449 u27 27) u36 36) u91 91) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1914,(R Z6891 u28 28),Z1914,Z1914⟩,Z2735⟩,⟨⟨(R u65 Z421 65),Z4976,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5580,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z7161 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2939 57)⟩,⟨⟨Z582,(R (R Z5211 u27 27) u91 91),Z582,Z582⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5696 u36 36) u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2287,Z7776,Z2287,Z2287⟩,Z3372⟩,⟨⟨(R u71 Z739 71),Z5341,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5835,Z1638,Z1638⟩,Z2487,Z3726⟩⟩,⟨⟨⟨Z293,Z4876,Z293,Z293⟩,⟨(R u84 Z950 84),(R (R Z5467 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 Z1952 110),Z6943,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2826⟩,⟨⟨Z470,(R (R Z4999 u36 36) u100 100),Z470,Z470⟩,⟨(R u71 Z1161 71),Z5612,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z7279,Z2145,Z2145⟩,(R u57 Z3020 57)⟩,⟨⟨Z615,(R (R Z5252 u36 36) u100 100),Z615,Z615⟩,⟨(R u84 Z1435 84),Z5734,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),Z7824,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3441⟩,⟨⟨Z775,Z5365,Z775,Z775⟩,⟨(R u65 Z1700 65),Z5856,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2544 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,Z5397,Z808,Z808⟩,⟨(R Z1760 u100 100),Z6742,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2618⟩,⟨⟨Z334,Z4931,Z334,Z334⟩,⟨Z1038,(R (R Z5498 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z7069,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2860⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),Z5039,(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨Z1212,(R (R Z5659 u36 36) u100 100),Z1212,Z1212⟩,⟨(R u107 Z2226 107),Z7456,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3211⟩,⟨⟨Z657,Z5294,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),Z5772,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2426 u43 43),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R (R Z5428 u27 27) u91 91),Z859,Z859⟩,⟨Z1877,(R Z6847 u28 28),Z1877,Z1877⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z366 71),(R (R Z4953 u27 27) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1076,(R (R Z5526 u36 36) u100 100),Z1076,Z1076⟩,⟨(R Z2052 u36 36),(R Z7132 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2888⟩,⟨⟨Z561,Z5056,Z561,Z561⟩,⟨(R u57 Z1242 57),(R (R Z5684 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R Z7693 u28 28),Z2258,Z2258⟩,Z3318⟩,⟨⟨(R u7 Z707 7),(R (R Z5321 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u91 91),Z5817,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2451,Z3645⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4847 u36 36) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z906 84),(R (R (R (R Z5453 u27 27) u36 36) u91 91) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1922 u69 69),Z6895,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z428 65),Z4986,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R (R Z5590 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7167,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z587,(R (R Z5217 u27 27) u91 91),Z587,Z587⟩,⟨Z1317,(R (R Z5700 u36 36) u100 100),Z1317,Z1317⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7788,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3382⟩,⟨⟨(R u71 Z746 71),Z5348,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5840,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u110 Z2495 110),Z3756⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4883,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z999 84),(R (R Z5471 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u110 Z1961 110),(R Z6993 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2834⟩,⟨⟨Z478,Z5007,Z478,Z478⟩,⟨(R u71 Z1169 71),Z5630,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7356 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z624 u5 5),(R (R Z5257 u36 36) u100 100),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨Z1439,Z5738,Z1439,Z1439⟩,(R u126 (R u110 Z2384 110) 126),Z3447⟩,⟨⟨Z787,Z5369,Z787,Z787⟩,⟨Z1706,Z5861,Z1706,Z1706⟩,(R u121 Z2551 121),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4798,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5404,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6749,Z1765,Z1765⟩,Z2632⟩,⟨⟨(R u7 Z338 7),Z4939,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1049 u5 5),(R (R Z5503 u27 27) u91 91),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u71 Z2016 71),Z7075,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2866⟩,⟨⟨(R u107 Z526 107),Z5043,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1219 84),(R (R Z5664 u36 36) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2233 107),Z7465,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5301,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1556,Z5776,Z1556,Z1556⟩,(R u107 Z2432 107),Z3548⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4834,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R (R Z5433 u27 27) u91 91),Z882,Z882⟩,⟨(R Z1894 u5 5),Z6866,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2668⟩,⟨⟨(R u71 Z370 71),(R (R Z4959 u27 27) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,(R (R Z5530 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2059,Z7140,Z2059,Z2059⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z574,Z5200,Z574,Z574⟩,⟨(R u121 Z1270 121),(R (R Z5688 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2269 107),(R Z7737 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3325⟩,⟨⟨(R u7 Z716 7),(R (R Z5325 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u91 91),Z5824,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2463,Z3661⟩⟩,⟨⟨⟨Z267,Z4856,Z267,Z267⟩,⟨Z910,(R (R Z5458 u27 27) u91 91),Z910,Z910⟩,⟨Z1928,(R Z6899 u116 116),Z1928,Z1928⟩,Z2761⟩,⟨⟨Z440,Z4990,Z440,Z440⟩,⟨(R u7 Z1139 7),(R (R Z5594 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z7198,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z592,(R (R Z5221 u27 27) u91 91),Z592,Z592⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5704 u36 36) u100 100),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u110 Z2323 110),(R Z7794 u116 116),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3388⟩,⟨⟨Z754,(R (R Z5355 u36 36) u100 100),Z754,Z754⟩,⟨(R u1 Z1663 1),Z5847,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2509 57),Z3818⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4887,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),(R (R Z5484 u27 27) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1973 u118 118),(R (R Z6999 u28 28) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2848⟩,⟨⟨Z483,Z5015,Z483,Z483⟩,⟨(R u71 Z1175 71),Z5636,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z2173 110),Z7380,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3071⟩,⟨⟨Z632,Z5266,Z632,Z632⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,(R u126 (R u110 Z2391 110) 126),Z3489⟩,⟨⟨Z795,Z5376,Z795,Z795⟩,⟨Z1729,Z5866,Z1729,Z1729⟩,Z2576,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z801,Z5381,Z801,Z801⟩,⟨(R Z1735 u36 36),Z5871,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2596⟩,⟨⟨(R u71 Z320 71),Z4901,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5490 u27 27) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7049,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2853⟩,⟨⟨Z489,Z5020,Z489,Z489⟩,⟨Z1198,Z5650,Z1198,Z1198⟩,⟨(R u107 Z2217 107),(R Z7444 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z647 u69 69),Z5276,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5752,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2403,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4803 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5411,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6789,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2656⟩,⟨⟨(R u7 Z343 7),Z4946,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,(R (R Z5508 u27 27) u91 91),Z1064,Z1064⟩,⟨(R u71 Z2023 71),(R Z7080 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2874⟩,⟨⟨Z548,Z5048,Z548,Z548⟩,⟨Z1224,(R (R Z5669 u36 36) u100 100),Z1224,Z1224⟩,⟨(R u107 Z2238 107),Z7494,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3256⟩,⟨⟨Z683,(R (R Z5313 u27 27) u91 91),Z683,Z683⟩,⟨Z1581,Z5781,Z1581,Z1581⟩,(R u107 Z2438 107),Z3611⟩⟩,⟨⟨⟨Z141,(R (R Z4839 u36 36) u100 100),Z141,Z141⟩,⟨Z897,(R (R (R (R Z5446 u27 27) u36 36) u91 91) u100 100),Z897,Z897⟩,⟨Z1902,Z6888,Z1902,Z1902⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u1 Z398 1),(R (R Z4964 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,Z5574,Z1105,Z1105⟩,⟨Z2076,(R Z7156 u116 116),Z2076,Z2076⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z579,(R (R Z5208 u27 27) u91 91),Z579,Z579⟩,⟨Z1288,(R (R Z5693 u36 36) u100 100),Z1288,Z1288⟩,⟨(R u107 Z2278 107),(R (R Z7761 u28 28) u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3355⟩,⟨⟨(R u7 Z725 7),Z5336,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5832,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨Z289,Z4865,Z289,Z289⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),(R (R Z5463 u27 27) u91 91),(R (R (R Z942 u3 3) u20 20) u27 27),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6936 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z456,(R (R Z4996 u36 36) u100 100),Z456,Z456⟩,⟨(R u7 Z1148 7),Z5605,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z7253 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z598,(R (R Z5248 u36 36) u100 100),Z598,Z598⟩,⟨Z1432,Z5715,Z1432,Z1432⟩,⟨Z2334,(R Z7815 u116 116),Z2334,Z2334⟩,Z3427⟩,⟨⟨Z771,(R (R Z5360 u36 36) u100 100),Z771,Z771⟩,⟨(R u65 Z1694 65),Z5852,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2538 121),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4788,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z805,Z5393,Z805,Z805⟩,⟨Z1757,Z6732,Z1757,Z1757⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u71 Z331 71),(R (R Z4925 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5495 u27 27) u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),Z7059,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2857⟩,⟨⟨Z493,Z5036,Z493,Z493⟩,⟨(R Z1207 u20 20),(R (R Z5656 u36 36) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2223 107),(R Z7452 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z652,Z5290,Z652,Z652⟩,⟨Z1490,Z5769,Z1490,Z1490⟩,(R Z2423 u43 43),Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4811 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z5416,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6841 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z363 71),Z4950,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1073 u69 69),(R (R Z5522 u36 36) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2038,(R Z7118 u28 28),Z2038,Z2038⟩,Z2878⟩,⟨⟨Z555,Z5053,Z555,Z555⟩,⟨Z1228,(R (R Z5681 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2242,(R Z7646 u28 28),Z2242,Z2242⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u110 Z696 110),(R (R Z5317 u27 27) u91 91),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1589,Z5786,Z1589,Z1589⟩,Z2443,Z3635⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z4844 u36 36) u100 100),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z903 84),(R (R (R (R Z5450 u27 27) u36 36) u91 91) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1919 u69 69),Z6892,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z422 65),Z4977,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5586,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2081 u100 100),Z7163,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨Z583,(R (R Z5212 u27 27) u91 91),Z583,Z583⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5697 u36 36) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2294 u100 100),Z7779,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3376⟩,⟨⟨(R u71 Z740 71),Z5342,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5837,Z1640,Z1640⟩,Z2489,Z3732⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4877,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5468 u27 27) u91 91),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u110 Z1955 110),Z6951,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2827⟩,⟨⟨Z472,(R (R Z5000 u36 36) u100 100),Z472,Z472⟩,⟨(R u71 Z1163 71),Z5613,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z7297 u28 28),Z2151,Z2151⟩,(R u57 Z3029 57)⟩,⟨⟨Z618,(R (R Z5253 u36 36) u100 100),Z618,Z618⟩,⟨Z1436,Z5735,Z1436,Z1436⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7834,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3443⟩,⟨⟨Z777,Z5366,Z777,Z777⟩,⟨(R u65 Z1701 65),Z5858,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2547 121),(R (R Z4736 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z5399,Z809,Z809⟩,⟨(R Z1761 u100 100),Z6744,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2619⟩,⟨⟨(R u7 Z335 7),Z4933,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1041,(R (R Z5500 u27 27) u91 91),Z1041,Z1041⟩,⟨(R u71 Z2010 71),(R Z7072 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2862⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z5040,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨(R u84 Z1213 84),(R (R Z5660 u36 36) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2228 107),Z7457,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3228⟩,⟨⟨Z663,Z5296,Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),Z5773,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2427 u43 43),Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4826 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R Z5429 u27 27) u91 91),Z864,Z864⟩,⟨Z1879,Z6849,Z1879,Z1879⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4954 u27 27) u36 36) u91 91) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,(R (R Z5527 u36 36) u100 100),Z1077,Z1077⟩,⟨(R Z2053 u36 36),(R Z7133 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2897⟩,⟨⟨Z564,(R (R Z5193 u27 27) u91 91),Z564,Z564⟩,⟨(R u57 Z1244 57),(R (R Z5685 u36 36) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,(R Z7728 u116 116),Z2261,Z2261⟩,Z3319⟩,⟨⟨(R u7 Z710 7),(R (R Z5322 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u91 91),Z5821,(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2454,Z3647⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4848 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z907,(R (R Z5454 u27 27) u91 91),Z907,Z907⟩,⟨(R Z1923 u69 69),Z6896,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R u65 Z430 65),Z4987,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z7168 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z589,(R (R Z5218 u27 27) u91 91),Z589,Z589⟩,⟨Z1322,(R (R Z5701 u36 36) u100 100),Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7790,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3384⟩,⟨⟨(R u71 Z748 71),Z5350,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5841,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2498,Z3757⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4884,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1001 84),(R (R Z5472 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,(R Z6995 u28 28),Z1963,Z1963⟩,Z2836⟩,⟨⟨Z480,Z5008,Z480,Z480⟩,⟨(R u71 Z1171 71),Z5633,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7358 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z625 u5 5),Z5258,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u84 Z1440 84),Z5739,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 (R u110 Z2386 110) 126),Z3449⟩,⟨⟨Z790,Z5371,Z790,Z790⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,Z2556,Z4746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4799 u27 27) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u1 Z817 1),Z5405,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u43 43),(R Z6754 u28 28),(R (R (R Z1787 u3 3) u36 36) u43 43),(R (R (R Z1787 u3 3) u36 36) u43 43)⟩,(R Z2635 u179 179)⟩,⟨⟨(R u7 Z339 7),(R (R Z4940 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1051,(R (R Z5504 u27 27) u91 91),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z7076,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2868⟩,⟨⟨(R u107 Z532 107),Z5044,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1220 84),(R (R Z5665 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2234 107),(R Z7477 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5305,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1557,Z5777,Z1557,Z1557⟩,(R u107 Z2433 107),Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R (R Z5435 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1895 u5 5),Z6884,(R Z1895 u5 5),(R Z1895 u5 5)⟩,Z2671⟩,⟨⟨Z386,(R (R Z4960 u27 27) u91 91),Z386,Z386⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5562,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2064,Z7142,Z2064,Z2064⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z575,Z5202,Z575,Z575⟩,⟨(R u121 Z1271 121),(R (R Z5689 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2271 107),(R Z7740 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3326⟩,⟨⟨(R u7 Z719 7),(R (R Z5326 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5825,Z1606,Z1606⟩,Z2472,Z3663⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4857,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z915,(R (R Z5459 u27 27) u91 91),Z915,Z915⟩,⟨Z1931,Z6900,Z1931,Z1931⟩,Z2764⟩,⟨⟨Z446,(R (R Z4991 u36 36) u100 100),Z446,Z446⟩,⟨(R u7 Z1141 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z7200 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z593,(R (R Z5235 u36 36) u100 100),Z593,Z593⟩,⟨(R Z1338 u122 122),(R (R Z5705 u36 36) u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u110 Z2325 110),(R Z7806 u116 116),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3390⟩,⟨⟨Z758,(R (R Z5356 u36 36) u100 100),Z758,Z758⟩,⟨(R u1 Z1666 1),Z5848,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2512 57),Z3820⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4888,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1008 84),(R (R Z5485 u27 27) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z7006,Z1977,Z1977⟩,Z2849⟩,⟨⟨Z485,Z5016,Z485,Z485⟩,⟨Z1182,Z5637,Z1182,Z1182⟩,⟨(R u110 Z2175 110),Z7407,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3079⟩,⟨⟨Z635,Z5269,Z635,Z635⟩,⟨Z1464,Z5745,Z1464,Z1464⟩,(R u126 (R u110 Z2393 110) 126),Z3491⟩,⟨⟨Z796,Z5377,Z796,Z796⟩,⟨Z1730,Z5867,Z1730,Z1730⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4777,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,Z5390,Z802,Z802⟩,⟨Z1744,Z5872,Z1744,Z1744⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z321 71),Z4903,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5492 u27 27) u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z7051 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2854⟩,⟨⟨Z490,Z5032,Z490,Z490⟩,⟨Z1202,Z5652,Z1202,Z1202⟩,⟨(R u107 Z2219 107),(R Z7446 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3107⟩,⟨⟨(R Z649 u69 69),Z5285,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1484,Z5764,Z1484,Z1484⟩,Z2404,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4805 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z5412,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1802 107),(R Z6791 u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2657⟩,⟨⟨(R u7 Z344 7),Z4947,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,(R (R Z5509 u36 36) u100 100),Z1067,Z1067⟩,⟨Z2024,Z7081,Z2024,Z2024⟩,Z2875⟩,⟨⟨Z550,Z5049,Z550,Z550⟩,⟨(R u84 Z1225 84),(R (R Z5670 u36 36) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2239 107),Z7549,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3257⟩,⟨⟨(R u110 Z685 110),(R (R Z5314 u27 27) u91 91),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1582,Z5783,Z1582,Z1582⟩,(R u107 Z2439 107),Z3613⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4841 u36 36) u100 100),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z899,(R (R (R (R Z5447 u27 27) u36 36) u91 91) u100 100),Z899,Z899⟩,⟨Z1903,Z6889,Z1903,Z1903⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R u65 Z415 65),(R (R Z4965 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z5576,Z1114,Z1114⟩,⟨(R Z2077 u100 100),Z7158,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z580,(R (R Z5209 u27 27) u91 91),Z580,Z580⟩,⟨Z1296,(R (R Z5694 u36 36) u100 100),Z1296,Z1296⟩,⟨Z2280,(R (R Z7764 u28 28) u116 116),Z2280,Z2280⟩,Z3357⟩,⟨⟨(R u71 Z733 71),Z5338,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5833,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u110 Z2482 110),Z3694⟩⟩,⟨⟨⟨Z290,Z4866,Z290,Z290⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z5465 u27 27) u91 91),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6937,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R Z2771 u125 125)⟩,⟨⟨Z459,(R (R Z4997 u36 36) u100 100),Z459,Z459⟩,⟨(R u7 Z1149 7),Z5606,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z7254 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3018⟩,⟨⟨Z599,(R (R Z5250 u36 36) u100 100),Z599,Z599⟩,⟨Z1433,Z5716,Z1433,Z1433⟩,⟨Z2336,Z7818,Z2336,Z2336⟩,Z3428⟩,⟨⟨Z772,(R (R Z5361 u36 36) u100 100),Z772,Z772⟩,⟨(R u65 Z1695 65),Z5854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2541 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4791,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z806,Z5394,Z806,Z806⟩,⟨Z1758,Z6733,Z1758,Z1758⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z332 71),Z4926,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R (R Z5496 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7061,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2858⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z5037,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R Z1208 u20 20),(R (R Z5657 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2224 107),Z7454,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z653,Z5291,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z5770,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2424 u43 43),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4812 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5419 u27 27) u36 36) u91 91) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6844 u28 28),Z1871,Z1871⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z364 71),Z4951,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1074 u69 69),(R (R Z5524 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2044,(R Z7130 u28 28),Z2044,Z2044⟩,Z2884⟩,⟨⟨Z557,Z5054,Z557,Z557⟩,⟨Z1232,(R (R Z5682 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2254,Z7659,Z2254,Z2254⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z699 u94 94),(R (R Z5319 u27 27) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1594,Z5787,Z1594,Z1594⟩,(R u107 Z2444 107),Z3642⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z4845 u36 36) u100 100),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z904 84),(R (R (R (R Z5451 u27 27) u36 36) u91 91) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1920 u69 69),Z6893,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z424 65),(R (R Z4979 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5587 u36 36) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2082 u100 100),(R Z7165 u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2941 57)⟩,⟨⟨Z585,(R (R Z5214 u27 27) u91 91),Z585,Z585⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5698 u36 36) u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,Z7781,Z2295,Z2295⟩,Z3378⟩,⟨⟨(R u71 Z742 71),Z5344,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z5838,Z1649,Z1649⟩,(R u110 Z2491 110),Z3750⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4880,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),(R (R Z5469 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6973,Z1957,Z1957⟩,Z2828⟩,⟨⟨Z476,(R (R Z5001 u36 36) u100 100),Z476,Z476⟩,⟨(R u71 Z1165 71),Z5615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7298,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z620 u5 5),(R (R Z5254 u36 36) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u84 Z1437 84),Z5736,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7835 u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3445⟩,⟨⟨Z783,Z5367,Z783,Z783⟩,⟨(R u65 Z1703 65),Z5859,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),(R (R Z4739 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4796,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z810,Z5401,Z810,Z810⟩,⟨(R Z1762 u100 100),Z6745,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2620⟩,⟨⟨(R u7 Z336 7),Z4935,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1044 u5 5),(R (R Z5501 u27 27) u91 91),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2012 71),Z7073,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2863⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z5041,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R u84 Z1215 84),(R (R Z5661 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2230 107),Z7458,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3231⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5297,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),Z5774,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u107 Z2428 107),Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z869,(R (R (R (R Z5431 u27 27) u36 36) u91 91) u100 100),Z869,Z869⟩,⟨Z1885,Z6851,Z1885,Z1885⟩,Z2665⟩,⟨⟨(R u71 Z368 71),(R (R Z4955 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,(R (R Z5528 u36 36) u100 100),Z1079,Z1079⟩,⟨(R Z2055 u36 36),(R Z7134 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z5196 u36 36) u100 100),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u57 Z1245 57),(R (R Z5686 u36 36) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z7733 u28 28),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3321⟩,⟨⟨(R u7 Z713 7),(R (R Z5323 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u91 91),Z5822,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2459,Z3649⟩⟩,⟨⟨⟨Z247,Z4849,Z247,Z247⟩,⟨Z908,(R (R Z5456 u27 27) u91 91),Z908,Z908⟩,⟨Z1924,Z6897,Z1924,Z1924⟩,Z2757⟩,⟨⟨(R u65 Z431 65),Z4988,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R (R Z5592 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z7171,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z590,(R (R Z5219 u27 27) u91 91),Z590,Z590⟩,⟨Z1328,(R (R Z5702 u36 36) u100 100),Z1328,Z1328⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7791,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3385⟩,⟨⟨(R u71 Z749 71),(R (R Z5352 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5842,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2505 u128 128),Z3799⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R (R Z5481 u27 27) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u110 Z1965 110),(R Z6996 u28 28),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2839⟩,⟨⟨Z481,Z5010,Z481,Z481⟩,⟨(R u71 Z1172 71),Z5634,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z7363,Z2166,Z2166⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z628,Z5261,Z628,Z628⟩,⟨(R Z1443 u91 91),Z5740,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u126 (R u110 Z2388 110) 126),Z3471⟩,⟨⟨Z791,Z5372,Z791,Z791⟩,⟨Z1717,Z5864,Z1717,Z1717⟩,Z2560,Z4747⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4800 u27 27) u91 91),Z35,Z35⟩,⟨(R u1 Z823 1),Z5406,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6760,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2651⟩,⟨⟨(R u7 Z340 7),Z4941,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,(R (R Z5505 u27 27) u91 91),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z7077,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2869⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5045,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u84 Z1221 84),(R (R Z5666 u36 36) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2235 107),Z7480,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z679,Z5308,Z679,Z679⟩,⟨Z1562,Z5778,Z1562,Z1562⟩,(R u107 Z2434 107),Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R Z5441 u27 27) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1897 u5 5),Z6885,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2677⟩,⟨⟨Z387,(R (R Z4961 u27 27) u91 91),Z387,Z387⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5564,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2070,Z7146,Z2070,Z2070⟩,Z2914⟩,⟨⟨Z576,Z5203,Z576,Z576⟩,⟨(R u121 Z1279 121),(R (R Z5690 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2272 107),(R Z7742 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3351⟩,⟨⟨(R u7 Z720 7),Z5327,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5826,Z1614,Z1614⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4862,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R (R Z5460 u27 27) u91 91),(R (R (R Z938 u3 3) u20 20) u27 27),(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨Z1937,(R Z6922 u28 28),Z1937,Z1937⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z450,(R (R Z4992 u36 36) u100 100),Z450,Z450⟩,⟨(R u7 Z1143 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z594,Z5237,Z594,Z594⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5706 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u110 Z2326 110),Z7808,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3422⟩,⟨⟨Z761,(R (R Z5357 u36 36) u100 100),Z761,Z761⟩,⟨(R u1 Z1672 1),Z5849,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2518 57),Z3822⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4892,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1010 84),(R (R Z5486 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),(R Z7032 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2850⟩,⟨⟨Z486,Z5017,Z486,Z486⟩,⟨Z1184,Z5641,Z1184,Z1184⟩,⟨Z2177,(R Z7413 u28 28),Z2177,Z2177⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z637,Z5270,Z637,Z637⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5748,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 (R u110 Z2394 110) 126),Z3495⟩,⟨⟨Z797,Z5378,Z797,Z797⟩,⟨Z1731,Z5868,Z1731,Z1731⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4772 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z803,Z5391,Z803,Z803⟩,⟨Z1746,Z6713,Z1746,Z1746⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z322 71),Z4921,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5493 u27 27) u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),Z7053,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2855⟩,⟨⟨Z491,Z5034,Z491,Z491⟩,⟨(R Z1203 u20 20),(R (R Z5653 u36 36) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2220 107),(R Z7449 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z650 u69 69),Z5287,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1485,Z5766,Z1485,Z1485⟩,Z2405,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4808 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z5413,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),(R Z6808 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2658⟩,⟨⟨(R u71 Z361 71),Z4948,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),Z5519,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2030,(R Z7085 u28 28),Z2030,Z2030⟩,Z2876⟩,⟨⟨Z551,Z5050,Z551,Z551⟩,⟨(R u84 Z1226 84),(R (R Z5671 u36 36) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2240 107),Z7615,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z689,(R (R (R (R Z5315 u27 27) u36 36) u91 91) u100 100),Z689,Z689⟩,⟨Z1583,Z5784,Z1583,Z1583⟩,(R u107 Z2440 107),Z3632⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4842 u36 36) u100 100),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u84 Z901 84),(R (R (R (R Z5448 u27 27) u36 36) u91 91) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,Z6890,Z1905,Z1905⟩,Z2719⟩,⟨⟨(R u65 Z418 65),(R (R Z4967 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),Z5578,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2078 u100 100),Z7159,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z581,(R (R (R (R Z5210 u27 27) u36 36) u91 91) u100 100),Z581,Z581⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5695 u36 36) u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2284,Z7775,Z2284,Z2284⟩,Z3359⟩,⟨⟨(R u71 Z736 71),(R (R Z5340 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z5834,Z1637,Z1637⟩,Z2485,Z3696⟩⟩,⟨⟨⟨Z292,Z4867,Z292,Z292⟩,⟨(R u84 Z947 84),(R (R Z5466 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,Z6939,Z1951,Z1951⟩,Z2825⟩,⟨⟨Z469,(R (R Z4998 u36 36) u100 100),Z469,Z469⟩,⟨(R u71 Z1158 71),Z5611,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z7256 u28 28),Z2140,Z2140⟩,(R u57 Z3019 57)⟩,⟨⟨Z609,(R (R Z5251 u36 36) u100 100),Z609,Z609⟩,⟨(R u84 Z1434 84),Z5730,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2339,Z7820,Z2339,Z2339⟩,Z3430⟩,⟨⟨Z774,(R (R Z5362 u36 36) u100 100),Z774,Z774⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2542 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z807,Z5395,Z807,Z807⟩,⟨(R Z1759 u100 100),(R Z6738 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2613⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4927,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1032,(R (R Z5497 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z7068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2859⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5038,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u84 Z1209 84),(R (R Z5658 u36 36) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2225 107),Z7455,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z654,Z5293,Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),Z5771,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2425,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4814 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z5421 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R Z6845 u28 28),Z1874,Z1874⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z365 71),(R (R Z4952 u27 27) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1075 u69 69),(R (R Z5525 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2050,(R Z7131 u28 28),Z2050,Z2050⟩,Z2885⟩,⟨⟨Z559,Z5055,Z559,Z559⟩,⟨Z1235,(R (R Z5683 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2255,(R Z7683 u116 116),Z2255,Z2255⟩,(R Z3263 u125 125)⟩,⟨⟨Z705,(R (R Z5320 u27 27) u91 91),Z705,Z705⟩,⟨Z1595,Z5788,Z1595,Z1595⟩,(R u107 Z2446 107),Z3644⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4846 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z905 84),(R (R (R (R Z5452 u27 27) u36 36) u91 91) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u69 69),Z6894,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z427 65),Z4984,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5588 u36 36) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2083,Z7166,Z2083,Z2083⟩,(R u57 Z2945 57)⟩,⟨⟨Z586,(R (R Z5215 u27 27) u91 91),Z586,Z586⟩,⟨Z1316,(R (R Z5699 u36 36) u100 100),Z1316,Z1316⟩,⟨Z2310,Z7787,Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u71 Z745 71),Z5346,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5839,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u110 Z2493 110),Z3754⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4881,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z998 84),(R (R Z5470 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u110 Z1959 110),Z6976,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2830⟩,⟨⟨Z477,Z5006,Z477,Z477⟩,⟨(R u71 Z1167 71),Z5616,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7300,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z621 u5 5),(R (R Z5256 u36 36) u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u84 Z1438 84),Z5737,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 (R u110 Z2382 110) 126),Z3446⟩,⟨⟨Z785,Z5368,Z785,Z785⟩,⟨(R u65 Z1704 65),Z5860,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2550 121),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5403,Z811,Z811⟩,⟨(R Z1764 u100 100),(R Z6746 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2623⟩,⟨⟨(R u7 Z337 7),(R (R Z4937 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1046 u5 5),(R (R Z5502 u27 27) u91 91),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2013 71),Z7074,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2865⟩,⟨⟨(R u107 Z523 107),Z5042,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1217,(R (R Z5662 u36 36) u100 100),Z1217,Z1217⟩,⟨(R u107 Z2232 107),Z7463,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5299,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z5775,Z1553,Z1553⟩,Z2430,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,(R (R Z5432 u27 27) u91 91),Z873,Z873⟩,⟨(R Z1893 u5 5),Z6853,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2667⟩,⟨⟨(R u71 Z369 71),(R (R Z4956 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,(R (R Z5529 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2058,Z7138,Z2058,Z2058⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z573,Z5197,Z573,Z573⟩,⟨(R u121 Z1268 121),(R (R Z5687 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z7735 u28 28),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3322⟩,⟨⟨(R u7 Z714 7),(R (R Z5324 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u91 91),Z5823,(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2461,Z3651⟩⟩,⟨⟨⟨Z265,Z4852,Z265,Z265⟩,⟨Z909,(R (R Z5457 u27 27) u91 91),Z909,Z909⟩,⟨Z1925,Z6898,Z1925,Z1925⟩,Z2758⟩,⟨⟨Z436,Z4989,Z436,Z436⟩,⟨(R u7 Z1137 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7192 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z591,(R (R Z5220 u27 27) u91 91),Z591,Z591⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5703 u36 36) u100 100),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7793,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3386⟩,⟨⟨(R u71 Z751 71),(R (R Z5353 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z5845,Z1659,Z1659⟩,Z2507,Z3800⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1004 84),(R (R Z5483 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u110 Z1968 110),(R Z6998 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2847⟩,⟨⟨Z482,Z5011,Z482,Z482⟩,⟨(R u71 Z1174 71),Z5635,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z7375 u116 116),Z2171,Z2171⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z631,Z5264,Z631,Z631⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,(R u126 (R u110 Z2390 110) 126),Z3472⟩,⟨⟨Z794,Z5375,Z794,Z794⟩,⟨Z1720,Z5865,Z1720,Z1720⟩,Z2564,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4801 u27 27) u36 36) u91 91) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5407,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u43 43),(R Z6762 u116 116),(R (R (R Z1789 u3 3) u36 36) u43 43),(R (R (R Z1789 u3 3) u36 36) u43 43)⟩,Z2652⟩,⟨⟨(R u7 Z341 7),Z4942,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,(R (R Z5506 u27 27) u91 91),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z7078,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2872⟩,⟨⟨Z546,Z5046,Z546,Z546⟩,⟨Z1222,(R (R Z5667 u36 36) u100 100),Z1222,Z1222⟩,⟨(R u107 Z2236 107),(R Z7484 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3254⟩,⟨⟨Z680,Z5309,Z680,Z680⟩,⟨Z1563,Z5779,Z1563,Z1563⟩,Z2435,Z3609⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R (R (R (R Z5443 u27 27) u36 36) u91 91) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,Z6886,Z1899,Z1899⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u1 Z389 1),(R (R Z4962 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5570,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2071,Z7147,Z2071,Z2071⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z577,Z5204,Z577,Z577⟩,⟨(R u121 Z1280 121),(R (R Z5691 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2274 107),(R Z7743 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3352⟩,⟨⟨(R u7 Z722 7),(R (R Z5328 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5827,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4863,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5461 u27 27) u91 91),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6923,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z452,(R (R Z4994 u36 36) u100 100),Z452,Z452⟩,⟨(R u7 Z1145 7),Z5598,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7248 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z595,Z5245,Z595,Z595⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5707 u36 36) u100 100),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u110 Z2330 110),Z7809,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3424⟩,⟨⟨Z768,(R (R Z5358 u36 36) u100 100),Z768,Z768⟩,⟨(R u65 Z1689 65),Z5850,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2524 57),Z3823⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4896,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1013 84),(R (R Z5488 u27 27) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z7038,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2851⟩,⟨⟨Z487,Z5018,Z487,Z487⟩,⟨Z1196,Z5645,Z1196,Z1196⟩,⟨(R u110 Z2180 110),Z7425,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z644,Z5273,Z644,Z644⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5749,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u110 Z2396 110),Z3498⟩,⟨⟨Z798,Z5379,Z798,Z798⟩,⟨Z1732,Z5869,Z1732,Z1732⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30249 ok30249)
