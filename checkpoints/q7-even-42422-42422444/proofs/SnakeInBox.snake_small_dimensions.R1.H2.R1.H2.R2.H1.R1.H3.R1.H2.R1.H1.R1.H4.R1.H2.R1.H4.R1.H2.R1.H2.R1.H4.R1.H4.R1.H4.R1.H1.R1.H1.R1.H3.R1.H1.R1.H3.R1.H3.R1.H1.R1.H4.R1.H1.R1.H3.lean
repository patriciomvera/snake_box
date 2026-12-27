import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18729 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6493929528659879837704) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 7305793449980110340134) (lf 12148056227) (lf 12148056227)) (lf 62128917192781) (lf 3211591)) (node (node (lf 1663115) (lf 855785093397463048) (lf 1663115) (lf 1663115)) (lf 7449600047) (lf 15101321435) (lf 1080963975187660854)) (node (node (lf 1220629) (lf 7674737324360576057356) (lf 1220629) (lf 1220629)) (lf 12752076954) (lf 15906676941) (lf 1117024660526858284)) (node (node (lf 1279039888305635348) (lf 7674728322658879438870) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 12027736546106405347394) (lf 3318163) (lf 136354878619750))) (node (node (node (lf 1138823) (lf 8781343808202534502408) (lf 1138823) (lf 1138823)) (node (lf 1324087980348203042) (lf 7305766433879904206896) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14295916739) (lf 3408225)) (node (node (lf 385055) (lf 8191237149027105013768) (lf 385055) (lf 385055)) (lf 132504104607917) (lf 15101206689) (lf 136354475335776)) (node (node (lf 117108525670533) (lf 828750302298767380) (lf 117108525670533) (lf 117108525670533)) (lf 106115691389105) (lf 62129856716849) (lf 15302295658)) (node (node (lf 4228112407) (lf 6125057710773940551712) (lf 4228112407) (lf 4228112407)) (lf 58829979623499) (lf 3211535) (lf 81372987424776))) (node (node (node (lf 1409392645) (lf 7010501413119470108680) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1071971072872398928) (lf 828759099600830600) (lf 828759099600830600)) (lf 1826967) (lf 3219847)) (node (node (lf 1695919) (lf 7453151215494289850380) (lf 1695919) (lf 1695919)) (lf 101716973625493) (lf 130307497435301) (lf 1117002668951797784)) (node (node (lf 1253401) (lf 891813891221798932) (lf 1253401) (lf 1253401)) (lf 4765294659) (lf 2023635) (lf 1117002671636152384)) (node (node (lf 53330676293661) (lf 936849888300892192) (lf 53330676293661) (lf 53330676293661)) (lf 112713566560397) (lf 3195163) (lf 114362497499206))) (node (node (node (lf 1122439) (lf 8781397851398063046664) (lf 1122439) (lf 1122439)) (lf 130303739125901) (lf 16711950489) (lf 116558434197528)) (node (node (lf 14026940557) (lf 8191075021639542636556) (lf 14026940557) (lf 14026940557)) (lf 12416639157) (lf 2040039) (lf 1026943870812553244)) (node (node (lf 12416458905) (lf 7674566193072293806102) (lf 12416458905) (lf 12416458905)) (lf 125907840311491) (lf 69826438225983) (lf 136352864485448)) (node (node (lf 8264866511433774596240) (lf 7305703376888051138596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 6375989323) (lf 3309863) (lf 5534689829625983565832)))) (node (node (node (node (lf 155659) (lf 7453160220494521352200) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 7305703380186586021930) (lf 12148121765) (lf 12148121765)) (lf 101553901350691461298487312) (lf 3162443)) (node (node (lf 81000833945388945089052676) (lf 936849886690279432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819226791) (lf 14967070879) (lf 125357748445256)) (node (node (lf 99516071190675) (lf 6124994653782087483412) (lf 99516071190675) (lf 99516071190675)) (lf 11732417495893667069982) (lf 62129856929895) (lf 1080973873812209736)) (node (node (lf 88521223348365) (lf 8191246163922941165590) (lf 88521223348365) (lf 88521223348365)) (lf 15503777987) (lf 3178761) (lf 136354744451162))) (node (node (node (lf 1204363) (lf 6493974564656153624584) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 7674737344151785357360) (lf 15503646887) (lf 15503646887)) (lf 1728659) (lf 3457387)) (node (node (lf 1187975) (lf 8191246156226359771144) (lf 1187975) (lf 1187975)) (lf 8855301943827497320592) (lf 15504023779) (lf 16644137066)) (node (node (lf 7822122132367603810436) (lf 6493992585651732906004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 141300197744817) (lf 17248952559) (lf 136354878357606)) (node (node (lf 10805829783) (lf 7231862355198526914592) (lf 10805829783) (lf 10805829783)) (lf 120410416439491) (lf 3326223) (lf 107761266884616))) (node (node (node (lf 4630683653) (lf 7674584199774221926408) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 7674737355146901635140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1108007568218308758) (lf 3408255)) (node (node (lf 2214731789) (lf 7305586270103599759372) (lf 2214731789) (lf 2214731789)) (lf 101167217803412) (lf 196819964190790) (lf 1117015863091527704)) (node (node (lf 18143619751945) (lf 7305793440084505690132) (lf 18143619751945) (lf 18143619751945)) (lf 13624713411) (lf 1728691) (lf 1026943873228472384)) (node (node (lf 87046201075363972919787536) (lf 7674728328156437577760) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 130306155323533) (lf 3391773) (lf 5682227753418909384712))) (node (node (node (lf 40133852209157) (lf 7305676339897124077576) (lf 40133852209157) (lf 40133852209157)) (lf 792728653582860428) (lf 190221820583962) (lf 1035911486239457304)) (node (node (lf 14027071633) (lf 828753600296828940) (lf 14027071633) (lf 14027071633)) (lf 136902151184565) (lf 1876169) (lf 136349911695388)) (node (node (lf 85232590831888008332066826) (lf 7231871356900223533078) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 125908377247941) (lf 17249018097) (lf 136353670594636)) (node (node (lf 8265006124671490523280) (lf 7674728330355460833316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14027448523) (lf 3244331) (lf 6124985639985762959368)))) (node (node (node (node (lf 548883) (lf 5903651732698609958920) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 7305793452179133595690) (lf 15369412773) (lf 15369412773)) (lf 132506252353681) (lf 3178833)) (node (node (lf 112711552868493) (lf 7305766411889671651336) (lf 112711552868493) (lf 112711552868493)) (lf 11215908654132681342992) (lf 193520556818512) (lf 123159530496096)) (node (node (lf 117110136283283) (lf 7305586274501646270484) (lf 117110136283283) (lf 117110136283283)) (lf 106115691372719) (lf 110620845065368920025317422) (lf 136353133527116)) (node (node (lf 86321998758028) (lf 7305631313796454940698) (lf 86321998758028) (lf 86321998758028)) (lf 40136939708425) (lf 3293449) (lf 136355549839472))) (node (node (node (lf 1597587) (lf 7305631303900850290696) (lf 1597587) (lf 1597587)) (node (lf 1515687) (lf 936856486981271620) (lf 1515687) (lf 1515687)) (lf 14295916693) (lf 3375473)) (node (node (lf 1302667) (lf 8191291192222633558024) (lf 1302667) (lf 1302667)) (lf 12148170899) (lf 15504007331) (lf 1026906487148216344)) (node (node (lf 7822230220957885309060) (lf 828753600833699860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 141300197695649) (lf 16175177905) (lf 1116998272918487094)) (node (node (lf 12819095707) (lf 7305658338692754096160) (lf 12819095707) (lf 12819095707)) (lf 981896882577490058) (lf 3293461) (lf 114358605185036))) (node (node (node (lf 11074084997) (lf 6494001586253917896712) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8191264204709729747014) (lf 1417261) (lf 1417261)) (lf 1745049) (lf 100064618266635)) (node (node (lf 3288473609) (lf 6051252709085342334988) (lf 3288473609) (lf 3288473609)) (lf 101717107957911) (lf 16577847527) (lf 136349643423768)) (node (node (lf 10268893333) (lf 7674737328758622568468) (lf 10268893333) (lf 10268893333)) (lf 14161600707) (lf 16577781943) (lf 136352327614528)) (node (node (lf 123708011454623) (lf 7674737335355692335136) (lf 123708011454623) (lf 123708011454623)) (lf 1062963875027697804) (lf 3277089) (lf 6493884492663606050824))) (node (node (node (lf 7379382255801213173892) (lf 828759097586614280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693858444) (lf 122060489179290) (lf 918828891043889196)) (node (node (lf 1812127763) (lf 7305703363693911605260) (lf 1812127763) (lf 1812127763)) (lf 12953526425) (lf 2040009) (lf 1116992774689177644)) (node (node (lf 14698127515) (lf 7231916392896497319958) (lf 14698127515) (lf 14698127515)) (lf 8412670172896167502018) (lf 17248821441) (lf 125358957035610)) (node (node (lf 11476967587) (lf 8191291207615796346916) (lf 11476967587) (lf 11476967587)) (lf 14966972619) (lf 3309873) (lf 7305577260705321746440)))) (node (node (node (node (lf 1138821) (lf 7305604282303086018568) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 882806693846089776) (lf 125906229436549) (lf 125906229436549)) (lf 8855446076609906933904) (lf 3162463)) (node (node (lf 6346382602072256233604) (lf 8781505937789120135176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12953460911) (lf 17248821471) (lf 16644735111)) (node (node (lf 99516071190661) (lf 7674539170375017906196) (lf 99516071190661) (lf 99516071190661)) (lf 35738356162593) (lf 131957436039342) (lf 136354073051226)) (node (node (lf 4228128799) (lf 891813891624452122) (lf 4228128799) (lf 4228128799)) (lf 13490495625) (lf 3244301) (lf 136354877915238))) (node (node (node (lf 872488965) (lf 8781370829800298774536) (lf 872488965) (lf 872488965)) (node (lf 1351817) (lf 936857586492899398) (lf 1351817) (lf 1351817)) (lf 1728711) (lf 3539313)) (node (node (lf 1433735) (lf 5903624713299868942348) (lf 1433735) (lf 1433735)) (lf 1466531) (lf 15369789605) (lf 136351522684952)) (node (node (lf 1252030385236410391) (lf 828759098391920660) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1153027620231119008) (lf 16174948529) (lf 1117019163639726134)) (node (node (lf 1318945) (lf 7305703374689027883040) (lf 1318945) (lf 1318945)) (lf 44535388872717) (lf 3277079) (lf 107762877497376))) (node (node (node (lf 13221601413) (lf 7305658325498614562824) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 8191291228506517274698) (lf 26941055082509) (lf 26941055082509)) (lf 2040009) (lf 126452897726475)) (node (node (lf 5436219409) (lf 7231844329804901122060) (lf 5436219409) (lf 5436219409)) (lf 9076626847213796245654) (lf 16711999717) (lf 1026926278626246684)) (node (node (lf 10805780629) (lf 7305604289999667413014) (lf 10805780629) (lf 10805780629)) (lf 1613893) (lf 17249018041) (lf 125358554284104)) (node (node (lf 123708011454621) (lf 8191291205416773091360) (lf 123708011454621) (lf 123708011454621)) (lf 5436465223) (lf 3162407) (lf 7305541231908302716936))) (node (node (node (lf 614411) (lf 7453277314084833198088) (lf 614411) (lf 614411)) (lf 7449485359) (lf 69825498701915) (lf 16644472967)) (node (node (lf 14161191059) (lf 7305793435686459179020) (lf 14161191059) (lf 14161191059)) (lf 12819194011) (lf 199018987479082) (lf 125358554054700)) (node (node (lf 18143888236565) (lf 891813891356016662) (lf 18143888236565) (lf 18143888236565)) (lf 8412670172896167501956) (lf 3195139) (lf 15302557802)) (node (node (lf 1315075282931302404) (lf 882806693175001126) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 53331750412361) (lf 3522881) (lf 5682272789415183171592))))) (node (node (node (node (node (lf 155653) (lf 828744803935240200) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 7674728331454972461094) (lf 15369281699) (lf 15369281699)) (lf 62128917192777) (lf 3227975)) (node (node (lf 1155085) (lf 882806691161735176) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 15101321423) (lf 918839886160166976)) (node (node (lf 10182728842672787832836) (lf 8781587004781436207116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11946770586) (lf 15906676909) (lf 136350985601068)) (node (node (lf 88521223397525) (lf 8191237156723686408214) (lf 88521223397525) (lf 88521223397525)) (lf 1468229558850871362) (lf 3326211) (lf 16644735082))) (node (node (node (lf 1204359) (lf 6051252706886319079432) (lf 1204359) (lf 1204359)) (node (lf 1324114368627269666) (lf 7305793455477668479024) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14295916691) (lf 3424615)) (node (node (lf 647199) (lf 8781532959386884407304) (lf 647199) (lf 647199)) (lf 12953460881) (lf 17248821409) (lf 16644866187)) (node (node (lf 117110136348821) (lf 7305631310497920057364) (lf 117110136348821) (lf 117110136348821)) (lf 106115691389089) (lf 202317723713616) (lf 131956697628784)) (node (node (lf 6375596055) (lf 6272631663363885400096) (lf 6375596055) (lf 6375596055)) (lf 99739700883462732043010058) (lf 3244303) (lf 82472499068936))) (node (node (node (lf 2483134469) (lf 7231862342004387381256) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 7305793463174249873470) (lf 1400875) (lf 1400875)) (lf 2023623) (lf 3416479)) (node (node (lf 7600842271574581133446) (lf 7674512144379207122956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 101167217918116) (lf 1062975421309026468) (lf 1117004867975086104)) (node (node (lf 18143619768341) (lf 936849887495585812) (lf 18143619768341) (lf 18143619768341)) (lf 5033730115) (lf 2023603) (lf 1117004870659440704)) (node (node (lf 53330676293657) (lf 999900283084193824) (lf 53330676293657) (lf 53330676293657)) (lf 130305886871693) (lf 3244315) (lf 130855843250256))) (node (node (node (lf 1237127) (lf 6494019600652427411464) (lf 1237127) (lf 1237127)) (lf 97318390243469) (lf 1117015867118911640) (lf 981868290710913048)) (node (node (lf 10805715081) (lf 7305649320498383061004) (lf 10805715081) (lf 10805715081)) (lf 12953526455) (lf 1892553) (lf 1117015863359963164)) (node (node (lf 6789122479188201341064) (lf 7231862349700968775702) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 125908377182403) (lf 210015244632158) (lf 1117024662405906504)) (node (node (lf 8265006124671624773784) (lf 891813892295540772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449731147) (lf 3326247) (lf 5682263782215928414216)))) (node (node (node (node (lf 286731) (lf 7674521149379438624776) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 8191147095726255112234) (lf 11611185285) (lf 11611185285)) (lf 123709085573325) (lf 3195211)) (node (node (lf 81000834017446539126980612) (lf 999900281473581064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16040583343) (lf 1008928926708908190) (lf 136352864723016)) (node (node (lf 117108257235091) (lf 6493929535256949604372) (lf 117108257235091) (lf 117108257235091)) (lf 12953575607) (lf 69826572574827) (lf 136352865091656)) (node (node (lf 720662262378037388) (lf 7674755344256643710998) (lf 720662262378037388) (lf 720662262378037388)) (lf 8486430125394151096454) (lf 3211529) (lf 136354744500320))) (node (node (node (lf 1335435) (lf 828750301493461000) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 891817192172601406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14698569923) (lf 3539307)) (node (node (lf 1302673) (lf 7674755336560062316552) (lf 1302673) (lf 1302673)) (lf 12282405043) (lf 15369789635) (lf 136355549077616)) (node (node (lf 7822230220957885309074) (lf 7305649324896429572116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 141300197744801) (lf 16175194321) (lf 16644472938)) (node (node (lf 12819112095) (lf 7674584212968361459744) (lf 12819112095) (lf 12819112095)) (lf 8043708269824413548682) (lf 3178773) (lf 108860778528776))) (node (node (node (lf 4630814725) (lf 8191093033839028895752) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 8191246189211708604484) (lf 11745468587) (lf 11745468587)) (lf 1843413) (lf 3473791)) (node (node (lf 3288473613) (lf 7674521151578461880332) (lf 3288473613) (lf 3288473613)) (lf 1499191) (lf 196819964190758) (lf 1117019161626460184)) (node (node (lf 1261025489527685140) (lf 7674728321559367811092) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 14161584323) (lf 135255098540210) (lf 1117015865775882304)) (node (node (lf 87046201075363972785569808) (lf 8191237162221244547104) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 130305886822541) (lf 3178785) (lf 5903588682303826657288))) (node (node (node (lf 40133852274697) (lf 7453250292487068925960) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907620) (lf 122610245001371) (lf 1080947482513244184)) (node (node (lf 14027202705) (lf 7305658327697637818380) (lf 14027202705) (lf 14027202705)) (lf 12416622745) (lf 16712081609) (lf 1117024659453116444)) (node (node (lf 10671595675) (lf 7305658333195195957270) (lf 10671595675) (lf 10671595675)) (lf 117111747289221) (lf 17249018049) (lf 1117015866581188684)) (node (node (lf 2617548835) (lf 8191237164420267802660) (lf 2617548835) (lf 2617548835)) (lf 14027448519) (lf 3309867) (lf 6493920521460625080328)))) (node (node (node (node (lf 548899) (lf 6125012661583527231496) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 7674728333653995716650) (lf 99517413499013) (lf 99517413499013)) (lf 8855446076609906966728) (lf 3342673)) (node (node (lf 95118293049477) (lf 7453340364479616499720) (lf 95118293049477) (lf 95118293049477)) (lf 11216124826914795126800) (lf 1585320401457250336) (lf 15302557831)) (node (node (lf 86321931657349) (lf 7674521155976508391444) (lf 86321931657349) (lf 86321931657349)) (lf 106115691372703) (lf 131957436235982) (lf 119860995981402)) (node (node (lf 87971467526284) (lf 7674566195271317061658) (lf 87971467526284) (lf 87971467526284)) (lf 44535120453641) (lf 3326217) (lf 16644866174))) (node (node (node (lf 1597603) (lf 7453205256490795139080) (lf 1597603) (lf 1597603)) (node (lf 12416589989) (lf 999906881764573252) (lf 12416589989) (lf 12416589989)) (lf 14295802005) (lf 3408241)) (node (node (lf 1433739) (lf 8781587002582412951560) (lf 1433739) (lf 1433739)) (lf 1499315) (lf 1035953273856082082) (lf 1116978479695626264)) (node (node (lf 30238650343447) (lf 7305658332095684329492) (lf 30238650343447) (lf 30238650343447)) (lf 141300197630113) (lf 132507057660081) (lf 1117002670965063734)) (node (node (lf 14966579355) (lf 7674593220167616217120) (lf 14966579355) (lf 14966579355)) (lf 981897982089117834) (lf 3162391) (lf 108861583835156))) (node (node (node (lf 13221568645) (lf 828753600028393480) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8781560015069509140550) (lf 26941055131685) (lf 26941055131685)) (lf 1843401) (lf 105562176487435)) (node (node (lf 5435957257) (lf 6125039685380314759180) (lf 5435957257) (lf 5435957257)) (lf 7010591510958326464662) (lf 15503777959) (lf 1116987276057215004)) (node (node (lf 10805780631) (lf 8191246162823429537812) (lf 10805780631) (lf 10805780631)) (lf 15235342531) (lf 2023607) (lf 1117024661869035584)) (node (node (lf 106113677893785) (lf 8191246169420499304480) (lf 106113677893785) (lf 106113677893785)) (lf 1062962225558880396) (lf 3195173) (lf 828739306377019400))) (node (node (node (lf 106507) (lf 7010555456314998652936) (lf 106507) (lf 106507)) (lf 3288719403) (lf 120410617757850) (lf 116559776374828)) (node (node (lf 10134659219) (lf 882806691430170636) (lf 10134659219) (lf 10134659219)) (lf 16711688377) (lf 1117024664420122824) (lf 1116998272247398444)) (node (node (lf 14698143899) (lf 7305703369191469744150) (lf 14698143899) (lf 14698143899)) (lf 7822338331541218279556) (lf 1157561459784024256) (lf 136354073313370)) (node (node (lf 11476983971) (lf 8781415882289246978086) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 3309887) (lf 7453151213295266594824)))) (node (node (node (node (lf 1204357) (lf 7453178234893030866952) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 891813893100847152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8855446076609772716176) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 7305793433487435923464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 132504104607919) (lf 15101321377) (lf 125359359058016)) (node (node (lf 117108257235077) (lf 6051252713483388846100) (lf 117108257235077) (lf 117108257235077)) (lf 175926223028272) (lf 1080995317645164718) (lf 125359359426656)) (node (node (lf 6375612447) (lf 7305793443383040573466) (lf 6375612447) (lf 6375612447)) (lf 14027399305) (lf 3293453) (lf 136355548889194))) (node (node (node (lf 1409359877) (lf 6125057697579801018376) (lf 1409359877) (lf 1409359877)) (node (lf 1515697) (lf 999907981276201030) (lf 1515697) (lf 1515697)) (lf 1728663) (lf 3252619)) (node (node (lf 1695879) (lf 6124985642184786214924) (lf 1695879) (lf 1695879)) (lf 1466515) (lf 15906676933) (lf 1116992773347000344)) (node (node (lf 1252030385236402194) (lf 7305703368091958116372) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1153027620231053472) (lf 141303419117745) (lf 136351656525878)) (node (node (lf 35736342749213) (lf 7674638256163890004000) (lf 35736342749213) (lf 35736342749213)) (lf 114912724082885) (lf 3293463) (lf 108862389141536))) (node (node (node (lf 11074183301) (lf 7453232278088559411208) (lf 11074183301) (lf 11074183301)) (lf 97318390292645) (lf 1646745) (lf 16644104203)) (node (node (lf 9731940489) (lf 7305631306099873546252) (lf 9731940489) (lf 9731940489)) (lf 9076653869361651826838) (lf 1892581) (lf 1116998271173656604)) (node (node (lf 10268876937) (lf 828750302432985110) (lf 10268876937) (lf 10268876937)) (lf 1459208065340948484) (lf 2039993) (lf 1117015866312753224)) (node (node (lf 123708011454617) (lf 7305658340891777351716) (lf 123708011454617) (lf 123708011454617)) (lf 6376005711) (lf 3211559) (lf 7453115184498247565320))) (node (node (node (lf 1155211) (lf 7674638242969750470664) (lf 1155211) (lf 1155211)) (lf 3154468903) (lf 69825498701903) (lf 16644472971)) (node (node (lf 10403111059) (lf 7674728317161321299980) (lf 10403111059) (lf 10403111059)) (lf 12013887643) (lf 16175177957) (lf 1117015864433705004)) (node (node (lf 18143888236557) (lf 936849887629803542) (lf 18143888236557) (lf 18143888236557)) (lf 56629748359235) (lf 3227907) (lf 131956697890928)) (node (node (lf 1315075282931302404) (lf 891813892429758502) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 62127843434569) (lf 3547567) (lf 5903633718300100444168))))) (node (node (node (node (node (lf 286725) (lf 7231799291609604079624) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 7453376409769309945894) (lf 125905692565667) (lf 125905692565667)) (lf 53331750363153) (lf 3293511)) (node (node (lf 42334217805837) (lf 891813890416492552) (lf 42334217805837) (lf 42334217805837)) (lf 11745452199) (lf 15101321375) (lf 136352327852096)) (node (node (lf 10182728842672787832836) (lf 5903633724897170210836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1564735) (lf 15906480301) (lf 918844287226576968)) (node (node (lf 88521223397517) (lf 7453376400973216923670) (lf 88521223397517) (lf 88521223397517)) (lf 13490512067) (lf 3350935) (lf 136355549708400))) (node (node (node (lf 1335431) (lf 6125039683181291503624) (lf 1335431) (lf 1335431)) (node (lf 1324114369164197927) (lf 7674728336952530599984) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1794259) (lf 3391851)) (node (node (lf 9961593105864873607178) (lf 7453376393276635529224) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 16174817457) (lf 141302345375905) (lf 1080990363466727526)) (node (node (lf 117110136283269) (lf 7674566191972782178324) (lf 117110136283269) (lf 117110136283269)) (lf 141300197744825) (lf 202317723713584) (lf 16644866228)) (node (node (lf 6375858207) (lf 6493992592248802672672) (lf 6375858207) (lf 6375858207)) (lf 113813212455107) (lf 3260687) (lf 87970057289736))) (node (node (node (lf 4630618117) (lf 7305649318299359805448) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 7453376422963449479230) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 2023575) (lf 3359103)) (node (node (lf 1187857) (lf 828744804203675660) (lf 1187857) (lf 1187857)) (lf 101167217918100) (lf 1892455) (lf 125358553890840)) (node (node (lf 13745439023113) (lf 7305766418486741418004) (lf 13745439023113) (lf 13745439023113)) (lf 5033746499) (lf 1859795) (lf 125358554218560)) (node (node (lf 87045020344130017658339344) (lf 7305766425083811184672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 130306155323589) (lf 3277083) (lf 5460866824533992112136))) (node (node (node (lf 1368199) (lf 828755799051681800) (lf 1368199) (lf 1368199)) (lf 130304007577765) (lf 1794139) (lf 1008889888475185176)) (node (node (lf 14026940553) (lf 8781388846397831544844) (lf 14026940553) (lf 14026940553)) (lf 12953526453) (lf 1974501) (lf 136354743943196)) (node (node (lf 1269787) (lf 7305649325995941199894) (lf 1269787) (lf 1269787)) (lf 125907840344261) (lf 210015244632126) (lf 136352864649288)) (node (node (lf 8265006124671624773776) (lf 936849888569327652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6375989319) (lf 3162411) (lf 5903624711100845686792)))) (node (node (node (node (lf 548875) (lf 8191029983444245594120) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 882806693443436586) (lf 15369347237) (lf 15369347237)) (lf 132506252353741) (lf 3244363)) (node (node (lf 95118293082253) (lf 1071957875511640072) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 1843297) (lf 1008918475777507404)) (node (node (lf 99516339626131) (lf 828744804740546580) (lf 99516339626131) (lf 99516339626131)) (lf 12953575599) (lf 69826572574823) (lf 125358017249356)) (node (node (lf 87971467575444) (lf 8191291199919214952470) (lf 87971467575444) (lf 87971467575444)) (lf 1646665) (lf 3227913) (lf 1117024664016519264))) (node (node (node (lf 1597579) (lf 7010483398720960593928) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 936853188446388286) (lf 11879637157) (lf 11879637157)) (lf 14698569875) (lf 3285391)) (node (node (lf 1433745) (lf 8191264170624869285896) (lf 1433745) (lf 1433745)) (lf 1482931) (lf 15369789603) (lf 136355549110384)) (node (node (lf 7822230218758660702340) (lf 7674584206371291693076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288670369) (lf 16175194289) (lf 136355549446256)) (node (node (lf 14966595743) (lf 6494001599448057430048) (lf 14966595743) (lf 14966595743)) (lf 927853687049044106) (lf 3195157) (lf 114358336749576))) (node (node (node (lf 9463472261) (lf 8781388844198808289288) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 8191291225207982391364) (lf 11611234467) (lf 11611234467)) (lf 1745097) (lf 3539327)) (node (node (lf 5435957261) (lf 7305604284502109274124) (lf 5435957261) (lf 5435957261)) (lf 34638307581975) (lf 16040911075) (lf 136349643259928)) (node (node (lf 1261021641035644936) (lf 8191237155624174780436) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 15235326147) (lf 2040055) (lf 136354744238144)) (node (node (lf 106113677910173) (lf 8781532972581023940640) (lf 106113677910173) (lf 106113677910173)) (lf 1062963875027697860) (lf 3211553) (lf 6051162634893771505672))) (node (node (node (lf 1188963496839159812) (lf 7674611221371986198536) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1062946280693907596) (lf 122060489244874) (lf 136349643497496)) (node (node (lf 1543675923) (lf 7305676342096147333132) (lf 1543675923) (lf 1543675923)) (lf 16711622837) (lf 2040049) (lf 136349911859228)) (node (node (lf 120407194837147) (lf 7674593214670058078230) (lf 120407194837147) (lf 120407194837147)) (lf 125907840311429) (lf 17248952545) (lf 136354744336460)) (node (node (lf 2886000675) (lf 7674737337554715590692) (lf 2886000675) (lf 2886000675)) (lf 14966989007) (lf 3211569) (lf 828743704423596040)))) (node (node (node (node (lf 9518817198302440800260) (lf 828747002958528520) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 125906229502117) (lf 7453376411968333201450) (lf 125906229502117) (lf 125906229502117)) (lf 8265082710607389065360) (lf 3391835)) (node (node (lf 112710479093893) (lf 7674701293364533772296) (lf 112710479093893) (lf 112710479093893)) (lf 11216124835161333678096) (lf 193520556703776) (lf 126458065379430)) (node (node (lf 99516339658901) (lf 8191029990041315360788) (lf 99516339658901) (lf 99516339658901)) (lf 864796144030826654) (lf 131957436235950) (lf 15302557876)) (node (node (lf 2214846491) (lf 7305658335394219212826) (lf 2214846491) (lf 2214846491)) (lf 44535120437257) (lf 3178765) (lf 136354877751398))) (node (node (node (lf 7158066364012550996100) (lf 7674566185375712411656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450149) (lf 1071964475802632260) (lf 1450149) (lf 1450149)) (lf 117112082825364) (lf 3457393)) (node (node (lf 1695883) (lf 8781650052977196253192) (lf 1695883) (lf 1695883)) (lf 12282388643) (lf 15906676963) (lf 1116987275788779544)) (node (node (lf 10256632915856673923090) (lf 7674593213570546450452) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 869299194036617376) (lf 17248952529) (lf 136353670414390)) (node (node (lf 12819095703) (lf 828759099197227040) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 3211543) (lf 114359142055956))) (node (node (node (lf 10000375941) (lf 7010510420318724866056) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8191291226307494019142) (lf 26941055131661) (lf 26941055131661)) (lf 2040033) (lf 112159246352395)) (node (node (lf 3288604689) (lf 6493974566855176880140) (lf 3288604689) (lf 3288604689)) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 136351522717724)) (node (node (lf 12416393367) (lf 8191291198819703324692) (lf 12416393367) (lf 12416393367)) (lf 15235375299) (lf 2105593) (lf 136352327778368)) (node (node (lf 106113677893777) (lf 8781541979780278698016) (lf 106113677893777) (lf 106113677893777)) (lf 1062963875027648652) (lf 3227941) (lf 7010393326728413020168))) (node (node (node (lf 221195) (lf 7231916385199915925512) (lf 221195) (lf 221195)) (lf 3288719399) (lf 999919527894007962) (lf 1008900883591462956)) (node (node (lf 10403094675) (lf 891813890684928012) (lf 10403094675) (lf 10403094675)) (lf 9150449853405433594008) (lf 61030076604459) (lf 1117002670293975084)) (node (node (lf 8043492070650799079562) (lf 7674638250666331865110) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8412634141899923931268) (lf 3162371) (lf 125359359688800)) (node (node (lf 15235113123) (lf 7305703377987562766374) (lf 15235113123) (lf 15235113123)) (lf 16040845519) (lf 3350935) (lf 7674512142180183867400)))) (node (node (node (node (lf 1335429) (lf 7674539163777948139528) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 936849889374634032) (lf 30239724199971) (lf 30239724199971)) (lf 1745107) (lf 3342687)) (node (node (lf 7527046280383705464964) (lf 7453367386077380771848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12953460909) (lf 123710025113761) (lf 1035951068658057312)) (node (node (lf 117110136316053) (lf 6125039689778361270292) (lf 117110136316053) (lf 117110136316053)) (lf 175926223028256) (lf 131407076245678) (lf 136354475704416)) (node (node (lf 2080595991) (lf 7453376403172240179226) (lf 2080595991) (lf 2080595991)) (lf 1646729) (lf 3326221) (lf 16644030570))) (node (node (node (lf 2483101701) (lf 6493992579054663139336) (lf 2483101701) (lf 2483101701)) (node (lf 1450121) (lf 1071965575314260038) (lf 1450121) (lf 1450121)) (lf 1827015) (lf 3449251)) (node (node (lf 1433759) (lf 6493920523659648335884) (lf 1433759) (lf 1433759)) (lf 101716973740181) (lf 15906676901) (lf 1026926278357811224)) (node (node (lf 12282159251) (lf 7453277320681902964756) (lf 12282159251) (lf 12282159251)) (lf 1153027619828400288) (lf 9445818464107209818288) (lf 1117024661197946934)) (node (node (lf 35736342732825) (lf 882806692772347936) (lf 35736342732825) (lf 35736342732825)) (lf 130306155323595) (lf 3326231) (lf 114359947362336))) (node (node (node (lf 13221666949) (lf 7674593206973476683784) (lf 13221666949) (lf 13221666949)) (lf 97318390292621) (lf 2039961) (lf 774702707851493400)) (node (node (lf 10805715085) (lf 7453205258689818394636) (lf 10805715085) (lf 10805715085)) (lf 9076653868811560468630) (lf 16712081639) (lf 1117002669220233244)) (node (node (lf 12416393365) (lf 7231844335302459260950) (lf 12416393365) (lf 12416393365)) (lf 117111478853827) (lf 2105581) (lf 136354744303688)) (node (node (lf 123708011454609) (lf 7231889378995314442276) (lf 123708011454609) (lf 123708011454609)) (lf 7449747535) (lf 3227943) (lf 7674476113383164837896))) (node (node (node (lf 1269899) (lf 8191147077034557440008) (lf 1269899) (lf 1269899)) (lf 4228243495) (lf 12913153249393756454942) (lf 1008906381149601846)) (node (node (lf 12013723795) (lf 8191237151226128269324) (lf 12013723795) (lf 12013723795)) (lf 12752142506) (lf 16175177933) (lf 1117019162968637484)) (node (node (lf 15944730714125) (lf 7305766419586253045782) (lf 15944730714125) (lf 15944730714125)) (lf 56630151028807) (lf 3252619) (lf 16644866260)) (node (node (lf 160531180961796) (lf 936849888703545382) (lf 160531180961796) (lf 160531180961796)) (lf 53331750395977) (lf 3227973) (lf 6051207670890045292552))))) (node (node (node (node (node (lf 548869) (lf 7305586267904576503816) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 7674737338654227218470) (lf 125906229436579) (lf 125906229436579)) (lf 62127843385361) (lf 3342663)) (node (node (lf 80999653353768227677749252) (lf 909828288926007304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12819226795) (lf 14967070927) (lf 116561655423048)) (node (node (lf 1243006692703223812) (lf 6051207677487115059220) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 69823350956087) (lf 1080994217999302828) (lf 125357748813896)) (node (node (lf 86322065875085) (lf 7674737329858134196246) (lf 86322065875085) (lf 86322065875085)) (lf 13893165251) (lf 3482023) (lf 16644735102))) (node (node (node (lf 1597575) (lf 6272613635771236352008) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109418018) (lf 7453376415266868084784) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1728707) (lf 3441003)) (node (node (lf 1187979) (lf 7674737322161552801800) (lf 1187979) (lf 1187979)) (lf 132504104607889) (lf 1153045214564843680) (lf 136354877988966)) (node (node (lf 6641530511650192507012) (lf 6125057704176870785044) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115691323553) (lf 16175194349) (lf 15302295678)) (node (node (lf 10805829787) (lf 7010501426313609642016) (lf 10805829787) (lf 10805829787)) (lf 120410282221763) (lf 3293455) (lf 12349145096))) (node (node (node (lf 2483200005) (lf 7453223270889304653832) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 7674737351848366751806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16577716423) (lf 3383707)) (node (node (lf 1140957193) (lf 7231799293808627335180) (lf 1140957193) (lf 1140957193)) (lf 99517749035156) (lf 61029808136231) (lf 1026943870544117784)) (node (node (lf 18143619768329) (lf 7674701299961603538964) (lf 18143619768329) (lf 18143619768329)) (lf 13356277955) (lf 1859763) (lf 136353670496320)) (node (node (lf 87046200935750735069642768) (lf 7305793446681575456800) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 114912724033677) (lf 3293467) (lf 5534653800828964536328))) (node (node (node (lf 1630343) (lf 7231889363602151653384) (lf 1630343) (lf 1630343)) (lf 130303739076749) (lf 190221820584010) (lf 125354527219736)) (node (node (lf 11879587985) (lf 6494001588452941152268) (lf 11879587985) (lf 11879587985)) (lf 106115288703129) (lf 2040037) (lf 1117019161894895644)) (node (node (lf 10404098780955983101962) (lf 7674584207470803320854) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 117111478853765) (lf 210015244501054) (lf 125358554316876)) (node (node (lf 8265006124671624741008) (lf 7305793448880598712356) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7449731143) (lf 3195179) (lf 6051198663690790535176)))) (node (node (node (node (lf 286739) (lf 8781325793804024987656) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 891813892698193962) (lf 12148056197) (lf 12148056197)) (lf 123709085556881) (lf 3342667)) (node (node (lf 112710479126669) (lf 7231979435594699227144) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672337) (lf 53332689952801) (lf 1080976069815566412)) (node (node (lf 117108525670547) (lf 7231799298206673846292) (lf 117108525670547) (lf 117108525670547)) (lf 12953575583) (lf 69826438324327) (lf 1080976072835465292)) (node (node (lf 87971467575436) (lf 6051252716781923729434) (lf 87971467575436) (lf 87971467575436)) (lf 44535120453701) (lf 3260681) (lf 16644866154))) (node (node (node (lf 1335443) (lf 7231844327605877866504) (lf 1335443) (lf 1335443)) (node (lf 1368229) (lf 891820490707484740) (lf 1368229) (lf 1368229)) (lf 14295916741) (lf 3342703)) (node (node (lf 1695889) (lf 8781559980984648679432) (lf 1695889) (lf 1695889)) (lf 12148170915) (lf 15504007363) (lf 16644137086)) (node (node (lf 7822230220957683957892) (lf 6494001592850987663380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 141300197695665) (lf 16175177937) (lf 16644472958)) (node (node (lf 10671579287) (lf 7231871362397781671968) (lf 10671579287) (lf 10671579287)) (lf 981897982156300426) (lf 3227925) (lf 81373255860236))) (node (node (node (lf 10000343173) (lf 6272640657369000624136) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 7674755370644922777670) (lf 783720904639398026) (lf 783720904639398026)) (lf 2040021) (lf 83571943604235)) (node (node (lf 2214731785) (lf 7674539165976971395084) (lf 2214731785) (lf 2214731785)) (lf 105015777091763) (lf 15504007367) (lf 1117024659184680984)) (node (node (lf 88520954929301) (lf 7453376399873705295892) (lf 88520954929301) (lf 88520954929301)) (lf 13624729795) (lf 2023655) (lf 1117019164310814784)) (node (node (lf 123705863954589) (lf 7453376406470775062560) (lf 123705863954589) (lf 123705863954589)) (lf 936861435992506508) (lf 3244321) (lf 6124949611188743929864))) (node (node (node (lf 1188989885118226436) (lf 8191120055436793167880) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1062944631225090188) (lf 122060489244826) (lf 83571944439832)) (node (node (lf 1812111379) (lf 828759097855049740) (lf 1812111379) (lf 1812111379)) (lf 136901614280857) (lf 1974473) (lf 136351522848812)) (node (node (lf 10537361555) (lf 7674611229068567592982) (lf 10537361555) (lf 10537361555)) (lf 125908377182341) (lf 17248952513) (lf 1117024662674341964)) (node (node (lf 11208532131) (lf 8191246171619522560036) (lf 11208532131) (lf 11208532131)) (lf 13893198023) (lf 3244337) (lf 7231790284410349322248)))) (node (node (node (node (lf 1106053) (lf 7231817306008113594376) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 7674737340853250474026) (lf 125905692565637) (lf 125905692565637)) (lf 8855378520966094717072) (lf 3473755)) (node (node (lf 112711552966797) (lf 8191210127429340741640) (lf 112711552966797) (lf 112711552966797)) (lf 11879702701) (lf 15101321425) (lf 131955623518320)) (node (node (lf 117108525703317) (lf 7305604288900155785236) (lf 117108525703317) (lf 117108525703317)) (lf 1581121) (lf 1080995317645164718) (lf 16644735156)) (node (node (lf 2214846487) (lf 7305703371390492999706) (lf 2214846487) (lf 2214846487)) (lf 1646789) (lf 3195149) (lf 1117024664419172454))) (node (node (node (lf 1089541) (lf 8191075019440519381000) (lf 1089541) (lf 1089541)) (node (lf 1515685) (lf 909835988728627270) (lf 1515685) (lf 1515685)) (lf 1827027) (lf 3482023)) (node (node (lf 1302663) (lf 5534689831825006821388) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 15369789637) (lf 125356406407192)) (node (node (lf 1252017190694215698) (lf 7305676346494193844244) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1153027620231119024) (lf 17248952497) (lf 136354744156214)) (node (node (lf 14966841503) (lf 7231916398394055458848) (lf 14966841503) (lf 14966841503)) (lf 44535388921869) (lf 3227927) (lf 104464342564896))) (node (node (node (lf 11074117765) (lf 7231871349203642138632) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 8781587036667273412678) (lf 24741897609229) (lf 24741897609229)) (lf 1843353) (lf 123154362793995)) (node (node (lf 5436088337) (lf 828750301761896460) (lf 5436088337) (lf 5436088337)) (lf 9076653869361651925142) (lf 16175128805) (lf 1116992773615435804)) (node (node (lf 88520954912905) (lf 8781587009179482718228) (lf 88520954912905) (lf 88520954912905)) (lf 8338874188302428700867) (lf 17249018041) (lf 1117004871196311624)) (node (node (lf 123705863938193) (lf 7674755349754201849888) (lf 123705863938193) (lf 123705863938193)) (lf 5436465227) (lf 3309861) (lf 7231754255613330292744))) (node (node (node (lf 352267) (lf 7305703361494888349704) (lf 352267) (lf 352267)) (lf 4228259887) (lf 1826911) (lf 14228553863)) (node (node (lf 12013707411) (lf 936849886958714892) (lf 12013707411) (lf 12013707411)) (lf 12819259547) (lf 199018987479114) (lf 1117004869317263404)) (node (node (lf 1286173) (lf 882806692101259286) (lf 1286173) (lf 1286173)) (lf 8412670170696942895236) (lf 3187075) (lf 136354475966560)) (node (node (lf 8338730055520019054755) (lf 7674638259462424887334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 3473729) (lf 8781316786604770230280)))) (node (node (node (node (lf 1597573) (lf 8191047997842755108872) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1071957878195994672) (lf 56628540203047) (lf 56628540203047)) (lf 14698586323) (lf 3375457)) (node (node (lf 7527046286980775231620) (lf 7674728314962298044424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 16174686381) (lf 17248821457) (lf 1080987064931844192)) (node (node (lf 99516339626117) (lf 6493974571253223391252) (lf 99516339626117) (lf 99516339626117)) (lf 175926222913568) (lf 1974385) (lf 126459139489894)) (node (node (lf 4228112411) (lf 7674737332057157451802) (lf 4228112411) (lf 4228112411)) (lf 1663051) (lf 3162383) (lf 136355549003888))) (node (node (node (lf 4630585349) (lf 828752500516749320) (lf 4630585349) (lf 4630585349)) (node (lf 1515657) (lf 999913478834339920) (lf 1515657) (lf 1515657)) (lf 2023647) (lf 3187075)) (node (node (lf 1695903) (lf 7305577262904345001996) (lf 1695903) (lf 1695903)) (lf 99517816152213) (lf 15369543845) (lf 1116998270905221144)) (node (node (lf 6715326495144419672198) (lf 7674638249566820237332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1597507) (lf 2023651) (lf 136351656689718)) (node (node (lf 53328528777241) (lf 891813892027105312) (lf 53328528777241) (lf 53328528777241)) (lf 130305886871749) (lf 3424537) (lf 114362363281476))) (node (node (node (lf 13221798021) (lf 8191102041038283653128) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 15101239449) (lf 918817895927611416)) (node (node (lf 11879456909) (lf 7674566187574735667212) (lf 11879456909) (lf 11879456909)) (lf 106115288719541) (lf 1974503) (lf 136353670201372)) (node (node (lf 10805780617) (lf 7305631311597431685142) (lf 10805780617) (lf 10805780617)) (lf 117111747289283) (lf 2097388) (lf 1117019164847685704)) (node (node (lf 7084274890716363292816) (lf 7305676355290286866468) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5302214727) (lf 3260711) (lf 8190984947447971807240))) (node (node (node (lf 1400971) (lf 8781442887394336833544) (lf 1400971) (lf 1400971)) (lf 7449468967) (lf 12913288357932668928030) (lf 1035927978913873974)) (node (node (lf 7748434236364146507923) (lf 7453376395475658784780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12752142490) (lf 16175177901) (lf 136350985437228)) (node (node (lf 18143888187405) (lf 7305793441184017317910) (lf 18143888187405) (lf 18143888187405)) (lf 1468216364308684866) (lf 3293443) (lf 15302557822)) (node (node (lf 11611185315) (lf 7305766428382346068006) (lf 11611185315) (lf 11611185315)) (lf 62127843418185) (lf 3162439) (lf 6124994647185017716744))))))
set_option maxRecDepth 524288 in
private def p18729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93a005c6050c062a1c0058ab4960701ec06e80c29603016404d4aed81d22bb21c0c38115be01ba140cb0110e60a0443f430984ee0c641844b0184f209dc44c4aff809a026a57ec487084a11b257dc50507a52be60d082cd02691206212848108d92bde06680450772022a2bfc57f04452bd604b818e94b329641ed83e5149d296652c83d914a12bce1a983510a952bc60bb810486670ccc2af43eb87d60e2a577c2ab058514ee1da80888a6714ec299855e95db12740f24ae58ab6118a56ec19f02cd173618a82b3060503de094813101ee0b0a2d7c1c70112165c2e64103820616bc2cc45b78b6e071a567cacf02052b661dc8088894b2b5406e84a495ab14d4297855e864b0c942af4acf954616aa2e1c1370b8605a2566c2510139091e068827300ee095401c8246956f06d4557c0f3027d2ab60ce8136954312fc1bb4a7580da190e2c48aa30c5919062fc831c86970d341a5854a84cf015c13383cb01390a2e14583148c7f09d4065804304b218fa2cfc0e90829129620c84a5082d0b6e02a81890b3d0b4e169854305b5029606c80a48c7f01cc556458180e6160231ec197154118ee13e8ad88c6f0f84557462f832e2b92316c197159d17660cb85d88c5301cc56a462384f62ada0b3c07502cd022e039808a82d301d40b4408780e6021a1d1c079074502260398088849301dc124461d8c7a188a2dfc63d0b7d172632185c88af718ec2bd45d58c7617522d7c63b0b5d182631f8acc8aeb18fc2ba45fb8c7e18222fcc5fb0bf1186e31b86288beb17d431746138bea18722ebc5f50c25174e30d85d68ba318b42e845798c8215e22c1c6410ba500562c180148af715ec00a45798af200522bac57500290a1603f82848763016c53a43ab81020eaa04fc07b013d027603d809c875b02041d6439981020ec2115c0650455093e03f824e8717019c1c5413f80c604fa038c06100e1026e03d809a813301ec04c417580fa05d2029c0530731296e0328a5a951b14042af414f8352018c0a78a8c8bd715cc2af45e781a22aea252c3c90949172e198855f0a020b9410d459f81ba01ec04d809903c2167c0ef459b8a0a09aa123c2470bce17ac320861b0bda166c1488087062e2b722cfc57114b9029605283db091e167c31f85cb0c220724146840895d7128c2af4ae9835a126c0f04ae78916183e21284728be7186c2f945e18bea183a2bfc0150afe1782572c0ed028604d2571c3f309a9029606c83db014916962d280a495a3005456885988b031604045400b8016088a570c14500d92b7e54d858895bb05dc0ef45ff876a105a1bfc5890c7e17fc1bf45a1814a182c2d04225844a029256dc6010c17190430543af81020eba1d9c08107652b660cf807515b1000e166800295b303c4166857c95af131c1c14ad58072022a2f4c5a30bd12b4e29c84188b5316a40524ad18c7615ea567c147026d2b362cf80a495972a0c111426384c617822eec63b0bb92b2654785ce951300f403645d9828e033c13a8002801f131428e40038006186c2f08221001e001454440038b2216ec00142258bb208922d9c5890c7e16cc09c4ac781da04da2e1caa90b852b1630d85ea8bfb18ec2fe426d83e209b2303c5f50c0d16062c080a4958716840524ab98b461662122c0770489098e30d859a81bf01ec06f8263157115de2bb86128aff186c2bf46158c8618522d3c5a7014917762ee82208b1b18ec2c6806c8c6b037431a4ac187ea122a2f2c63f0bc92afe31d85dc8b6f173c2d1c63b0b1915f605285a30afa16dc09d4abd846e09aa0abc04f02ad2aee01d806c8b2f19042cb4ab980ae026255bc07703da2acc12385db154f19042f345d9954e17722c2c1d9067916062cf863f0b2915de05285850b51001e2ec85e10aee16042c48605000d2ad62d180a4800f001c03746038c76180a559c1ed04452ac62638aaf868a0e0a001c06d000604d2556c0870522165c32085ec955702041f480c2954b2a940524aa98c7616da553c63b0b452a962d285b9026917c62c085f0800f001c1c0463580f6062431a4aa38c7e16ca550c03d019e051c54fc06d1503029454085888b8b18b42e24a9d8c7e17622e0c6410b812a6e31f85fe953315f4301837e952f05a405285c10c82168254ac58900d92a4e0788a91814a168c547c57d0b6e04da546c0f3027d2a2e001806c951304d403685b30c7e16222d6c6410b5929ae0408a6a950f16042f04a858c92189632186249507178405285810b4d2a0631f859e94ff08d419e463580aa02622c3c5870c6929f61088a70811f023c1ea4a7b85560b12177c115055a0bbc1624117822e063208ec2ad023a0b12153c2ff06020ae4127429b854e0a6c06146478a4e157a142c285049d191628083690799106e2b185230c8a191c3184413882602bc20d4a79803600c41b94a7785fe0c0c03f81f1050e093a53ac2bf01ee049a539c08107de0d3c1d94a7185ca0b0a537c0af017e07820abc06101c6055c03845b98c5a16e2536c2ad058529ae1f883b294d3156c0b08462892711e4249439981c601840af839900e1299e0ac84628c3318fc30c4a6581e604a20f4c0a9016e07920f1c1e90156078a531c3ed08311296252855e94c315c42af4a5f8432081c01a4a5d8a0a157a211c6470c89108621084230069296e0f9828504551dae1ff84030ed5) (ReplayFast.packedGroup 6 0xb2c18a849082d310141fe83f9072618342b785290a6e0e342ae822702d2144412481948a23119405b80a900ca018c030885310be1ffc430885108d609e442d8079068a0e8c2f085a9032e209416ec16103cd0926212846500c60184288846b0492203c16e88088a2302e405b806700c6018445a8449098e154c2a78315092219fa124c4650d0e009c00b824908a20ddc26b8511032e150426386948a83018443f88af04ea01e41a285a10745144603086a7098e22340b088388493119434380b7015201840f38249107220cc16ec34515622b6c1d142498cda070c3424195871e0e4c1fc83fd07ee1a1c05b80a900c2220c450860b08d611441e681e70cbe1a0c0e1882e82d30e3420283f907260e3c306856f0a52089c23283fd0d0e02dc054806500c6018458381951106215c40288a3102e182c13f845103ce05a20cac465016e02a40318061172610cc22881e704920b7413f85110ff61f843fc80ef02f201d40ca8a968a230924030816910221f8c0cb80ed02861a020b4c0b9016e018403a80f1033a18ec5498ac30afa17041658169062a06fc41642dd80c6018440788210fee144441c424980ca018c03087ff10261fa42888824844f02ec05b806500c60184013848b10be203445a827f044e207c03a819d0b52181c1d98ab11159089e05d80b709160184032885f116a131c0338063044e124412484490aa6153c33f424980ce019403185410a8a152426a82dd0cfd089e05b806100ca217c45a84c704fe02ec05c802705f20c5443782cb03da089c2ed8249076622b2306c38f07260fe41fe8687017602dc0308b9111062284305848b00c2228420f860d08e6157c323c0bb004e2e22306c46500c2019442b846b113a0d141d1860d0c062ac432388a28c1701841c78063072620141c6846314d205040ae882f0d2e065c07681370b6a182c5ca84650a22205c235889d068a0e8a5cac0bb016e122a5c9c027002e13941bb4b91871a2e342af4b8f859a2a923e4c7c90f9605f440847c982fe05e43e44b8d804e005c27e84bb06e92e2e05b80a90282079c3484103820602225c4c4fd07591956030807300f219543e983c1110d1a0654884510c9d14b613f8275111a14b4438438197062212009c6810cf90016009800507012e1e1ca897e970b199421183fd09fa197a5acc06111051a5e033869707260e544a4469780ce01843f8838f0fdd1a46031806116b11a1e227869109e20bcc343840309da1a5a340c4030d012e0e1c98395145d2e06013801709760dda22cc5030abd108e33284030cd5087e5448589043e1822179c42308b20bca5accb5917021fb403180610286200a5c0c06316b201844154b5996b2051c0a4890c96b324840a2895a912f202c0a187f485e70bcc2ad80bb015213645ad42f3816e113c0a080a900ce009c00b81e70ad6157c33382f309ce0ddc44b8a3914620e44343489780c22222334c14512f5199e05d80a916b1187e05480bb09b32b5420c449180c6018440682cd112d108e26c845d0cca19bc248861f0846158c28684ed0cd5136622e866909b2199a10dc21b0abd2dfe18d8b7d8bf2193210dc017004a1404282821a96f703b45484b79828e05244894b7785660b725bac06700c601844bc8885028e26fa592cb2505852d6e031806112f622240a389c0861302ec0548b5a84932a9c27a8248833306641844b7384ea002a5b8c2751595001e003822296df013406d807096db02bc056851c87570f041a483aa8c47039c193849b03c917d603b807510da178e17c881c8b4f068c2d345c3884e0d542a5422784f6089a288c19d01e205e40a185c2851f131c03c84f503da2b2c11186230bc60a3c2fa851083af075c2534b6b811a063a5b4c41d16cf154c2a546178c2e119a5b2c18f031a015404e4b6385620444163446788f2119a5b0c30706392d7e51a888d072228f25aec07b00fe140c10a826e96b714ac20c4b598a5e10620edc1db06792d5e211856496ab13ec2af4b5380f601f40ec818e96a312a42a5460f810201f43074b4f80f601f40c848cf82fe05e44674b4d80b202720fac54b03ea0c0a5a5c07704e6169a5a4c1eb0ae92ac61f18ab0968f01e41f08608834b09f40d28ab4968b032c06a87ca83f307ac0fc42e785ce046608c82c896870efc2af405180a201c21a9c427088e0d4c2a54b4196820bd415681ab03be08dc1638183165a0c0a5a0c1ab168127ce13c89f2968311540f34b3f815a079a0b3c19d01e2059a576c237107914ee2c68598893b031c01c8aed093a10540bb853a967b08dc4244b3b8af2162a2f4c5e904892ce612a815f83da0912071c0e302be01c248ac4af0aa2152a2b4c3ef0ad1186e48a843d1221185e30b861b0a1613da59bc44b08a60dca59ac30b05660bf2599c09703252cc6201841a965f082416141318ad6157a095c131003604aa2e4c5c90c412cb6143831496570fd428d4569869e0e2a1bcc5690abd0dc61b8801f06f12ca6070809c964f01641e0834906e52c962a384c296470ab41814b21883e10d258fc2ad058d2c761b484349637154c22442d78aa60b5a58cc21105912c5e2b6855e962b0da4261433983b20ce2589c56f054a0cf2588c56f0abd2c3e0908434961b12b425580349617107c2364b0982e22c1e212846e83af075c0e780c2960b048c163460583e2)) (q (ReplayFast.packedGroup 6 0x27be0338027002e292c4e9843306ee0dcc4f5c4a3151923f6404806700c6008c00b80cf11fa292c51d8989086605740cb812d02520b040bb89e313dd23f6404838d072627c424f844b017602e40548023002e00944e28a3302ba04b456a855f0582105c1e4850513d623f432e824f0476096412b8a0a95270ddc546837293e3033c0318023002e293451f898d086605740cb87f9025227c40bb89e38b6e2a22404c38d00ce018c0138017101210cc1bb83730a02157c251849f093227640a38989072626324ecc9d90726274a404c06700c6278c1c98a4b12fe126c40449e393c629344c0849b028e27224f1c4970942260c0a389ca92a714444a6c6870d411a6e4f4814703111a362a98b768cfb139420c40f18a220e340338027002e19f434d89510d2e2534078868d06ea0ffc4a940f1929a19f403380610fe21a6c4a889410d2e018c48880651266144405b80a901e219940a38923046e08ec0f081e7125624ec0bb8317066218fc2af83cb117d03c6288867d00ce1a6c4a88941129a11440a0806700c21fc4069869700c624440328933071a009c00b87f906ee12dc07883fb12a7139434f494d8cfa019c34d89510d2e254c1c68499129a117c4e2494d80c2019c3f880631222254c24d8923028e25044a3c55b0cd924de34b838d004e005c1b9837508be197c1ff84e50cd51a6e033867d12a6125c288838d017602a420c84e50d351e8620e84348cfb1e84288838d129a187c1c980b7015201940318913128624d449b8665028e24940f3832305c6251c166867c926f236c178823b126e24fa4a6c38d0f420e441c9894c92ab136c1bb494d8896278c4aa894d093e27124f1c44b092e252c5c084990abd27165c0855e8f4301843d0499180c201943f482750f8308ec3f54511891a0e3405d80a90a2213643e0495f84b216023e0c4050cf11eb611d887a8cf301843d64511880a0e34343806500c6144433c822702ba257c3e083911322033c30f8a03130207ac0a38a890c9e162411d8a9d144a09d431e837d04452646343822713222b540c4c15d016e02a403281889323057405d80b70152019420c81899392280c11d82dd03c20624512831702ee18fc47d47c182ba02ec05b80a900ce01943e089910832281c4e8823b05ba07840c48a29062e05dc31f89009323057405d80b70152019c56a8a5513a207843d981830c8e2b9a3e0c99115aa019c3e049918d0e02ec054806700c610644c381470cd9257e1c68511080a257c1c88237017602a403384d913d9257e33c838d0d0e1444113840512be08dc288495f817602a426c89e8928b2c440f347b396220b7233cc67900ce1eca33cc511080a0e3430f867911b708dc496467991b61a1c49b82e50cf124de032893504ea03440f58063122602dc16e892516f2065c2ec8a8900060b2c2c48947153a0a2c11184c712ad0b7605b80a905b9236e11d893e919b199c2af4511880a0e3405d80a90a2213644a14511880a14440ac838d0d0e019c2318433116b187c4104511871a1a1c031851102822dd41c88463086625dc0a389bc8a231a1c288866c904328e4306c39114611446202838d00ca11442888391103e27f44e08a31019e1fe430689e4903f0e3430f47f9804e005c550460b96e600341c1451180ce187c51c4405871a1a1c033806500c2009c00b840502d2144444289fb1706182c4a0843308c60ddc0a084bf0c47278c306c03d0c19182e288806702d201844428a3b00c625e403289fb07fa101420180b70202051407687f90b12162c2c88aa30b2e16b42f88af91456207c47a88210c16058c3118185155a2662305c16900c2019c288888500c625e40a2860a9043018c033897901da0184442803b028a01944fd80a9002e286c13a829304a22bc404c481f80c2019c442803b016e0224314817702fe05f44df899905f2188c507825514351fe60308067110a00ec0318ae112f1040e0bf81028c37186c4c8817d11b5186e0bf81791199168627283748a2314441ca816907f20ff42028403071a1a1c03380630b42050430d87f9044e25fc404c147138d1fe634380b70152019c0328063004e005c0f081e703060cc419186950abe19fc1ba897f14021eae521863b13351a562af850109f61a3a30dc5a1028214441ca816908060e3434380b70152019c031861b0f56079c19887f9028a25fc231842f0d291fe60b485110b42018c30d87ab016e050405481e70662100c1c6868700ce1a5c4a9843708c61a5634a87e38976157a30dc149028e186a3d5c06700c6257c0a289228d2b1a1c05b80a9004e005c0f38331086a1a162af83750cff13f435545a18a220e540b483f9080a0e340338063004e005c2d0860b08a219fc1bb86848cff19fc1ca806700c61a1634b897f02c200ec0768a75138d19fe033806500c6058433f896b136224cc01d80ed14e919fe25f84b700ce018c078861b12ca00ec306c1eb1512162c2c181fc81e3183403380f10b122a2455d892a81e3019c55181370272002407680f1059a182448b894504f60be449b460d82c2019c0d0819d032e27144c889d3087e10dc17b854a8c171a1c33645e1883a2c722d0c6870a830574336451180ce05a403087aa8923141404b83d482d3100c0b486870d550926279823b046e131443a884303d62dc2113c15d0866118a0cac0b9016e) (ReplayFast.packedGroup 6 0x18c03087e1018e00e40328909032a08dc4834577801a0e3430f87b4865f0cbc2af4407818e00e40328935032a236a006c0f100220f94004838d00c20e4c0068369080e12342478a690fc9101e03083ab097e1f9c4c880630fc2068c1da84070ab203643e045598aee1022203c40701490eae03980790f8a0f043f940a580c201943f481eb1322018c3f081a30b52184c23f8acb0a3e02ec05c8061098a143428d87f6801b00441c9800900c226442ad80f100c61f840d180650fd20ed41f2838d004e005c1bb80a50756147c20384f3098a08dc00587e7070607ac0068aca875701844c880630fc2068c05d8559171a19fc3f280d70812184430c8b470c1211f43f9807308ca0eac3e2467f88961eca2acc44b0d3d0296004801100c20e4c2ad80f1016e02a4246848f080619fc3f2816103ce00f6198855e802300241c680f1016e02a40338027002e00442ac89510ab600f4246848f08060ff4491816103ce0cc434a8684807b019c03087f1115a156c031891103460f6c069806512660e340138017014a21bc55a85a90baa2afc2eb803d06ea0ed4204851f09e6131411b822303d624aa01ec4bf125600f40f581fc814b019c03087f1115a0f6c0318911071a009c00b890d1246051c0528375126e12fc32b887d8c7a24aa052c06700c6244403087f1028e22b40d180d308ee0ed405288bf0782253c2368b47083e16243fc8a89125502960338063122201843f88147115a068c1ed80d300e600e42c080a510f92436232806700c21fc445680631222068c1ed80d3121a16a4309847c921b02a4033801700e601e403a88bf129e245c0c283c1013522b60328067126609d443ec23b127521be05d806700e601e445f83ab129d132628684c88fdb019c03185450a7e11222acc38d001210cc4f185590d3119f62868663860e1592008c38d00220f143d34011871a0f14033800901e211dc05d80a900c6106420a83bb002224444a781a307c219f4217846d08a2019c031891100c21fc43d98923028e198c33284790cdd19f603380bb0152105400883c7117e156c03080670fe201cc031891100ca24cc05d80a90832118c0a086290a7224ea008c2270ab2278a004c38d017602a4013801700120f1400883770cfa1e9e24f855e8c47127c4f1401180120e34078806700c610cc4a0890d07ca068c00889210273128430f401180ca24c4031890d00c21fb405d80a90372051c0b1864f0c52112c56989388013019c030800908661fb44a083931285002603080f1071a0194031862307ca1e9c4a1888912f627f40d187f90aaa27945ad89c1007a033c036858915362a8c09c862d0012004410f83828f4f188c1c980610f4d188e1c68067128228e4311855582b2278c251855508c5188e0308067110a2dd431189be90bf1524425c543089119ae05c80b70ae20c52314c0d104ea1824548858915150f1605d80a9078a2e3420b45df81a2019c03289db11d600f429dc2590a7618a22d0c275032e0b3418c82210ca62a0a288c0a9071a02ec20b8027002e16821bec01716520d6627f855e832b09d40f582590b02022c1be8599157e088a09dc06500c209d4139884e81e3254c078838d00c20d6409d84970942127c445883700c2065411d887c832b018c030880d032e035405d80a9032a12d656a8416832b01844f188a10abe0ed4030806510be09d403388a9017200944048505079222b412787df07be21bc02282550b0104ee1ac895301e20e34032806300c2144425a88b11116217c406838f07b2228433582370abe212c2b884a303d6065441b819701ae08ec43e82750442177c55f85b9156a002409d44b581e2254c1ac8511071a126c24c84b5071e0184013801713e2274c505888293e301940308027002e282c42b49e38cd6157a4e9c9d30abe00041ec80a900c6018400b866b100a20bc2ad819701ae23ec433828f0492140428184bd013a210c02187d6851f09ec030828e93a7018c030855f0cd62014417819701ae156c47ec3d900c223ec433807704f618242ca88fd04920a3e29386470a62228c44e828f10e923f605d80a900c2009c00b85010a0612f404e83ad10861f5c44e8257076e022a47dc0b900c20094127850309fe098412480730fad19ae2198b80896b0d6403080f112a62224225815d0932008c00b812d0abe0af421f84370a9612d4349451186b2018403388850ab6254c225869886b3254c07885110cd6112c1ac4809817602a429783bd082d0d661c8839506b2019c0318809092e128451d898913a605740a386609013019c0318023002e208452a898702ba126c096812913a20b040bb80cf028e065c4f189ec8cd7254c0788511071a019c47e8497093219ac0ae845f138a2022311c38d019e019c032839313f61fe4311466b92a6144407888fd0932125c1c68067004e005c3358a0b10132e0c518466b81e2254c28888fd092e126c24c89f11012112c067838d00ce018c0118017025a04a416081770abe2e0447d839312fe19ac4f348fb819e018c4c089e90cd7065c4f1465f817202a400b80250a0213ec281865f0cd6027432e824f07fe23ec509825713d127c61c68067004e005c50589d893df27041c989be93b3271c1c989c891fb0e340338027002e23f44f7839313b227c4505c433152527c652684a113952766251849f13b1))) (q (q (ReplayFast.packedGroup 6 0x4ec4af4011871a02ec054806700ca018c0088069072a06244fd896b140e187c250849f1362051c2af8ad5082e08dc11d83b50792177c4fa4189831211ec3d384f4825f008c00b812f08be049a27ac81f08f706240348395002200240788477071a02e405b806700c628e44a8898702ba068c2ad8237047628a423d846308621fb422484c30a9e154c2798b110f660c544e88a47059a176223dc27501a2018c0338987017202dc57589d1094e051c2ec857100060b2c18a8a468787051c123c5b700d907f658b87b2831301a41ca801101e20e3403381fd048e06240f681eb078608dc4f643c3817602e40548067004a14bc20b82370a0a093c4ef424780ce018c48889511012086c456894f124601e41f0823710f907f6034803f072a004400480f1071a02ec05c80a900ce018c012882112f214bc404821b0346105c51b8b75137e141403c83e1019e093c507827b153d06262ad815d00d200fc1ca801101e20e3405d80b90152019c0318025046e08ec0c481fd0a5e202420b83b50a0a14041e4824f09e6196c262824712e626e45048a270346033c13d83e11595091e033806301a209d411185db153a2a1c2cb858900da091c4b2821f1191091e2d3814707c2273a0fec55d08ee019c03189871452274425381a3028e193c332862908f619ba0c4c069072a00441c68067043627b45148069072a018c0088067071a086c4c3803f01e211dc05d802701a209d40c481fd098a088c2ed8a870b2e196c2d383e114b20eb41da83c31202087e12c808a843712843334189817202dc0548067002e009429784fd09fe149c323818883fb02ec05c80b70152019c0138017004a13cc2808503082e0eb428b8189849e02745278a57142e086c48040698022002407880a900ce01940318a2f129225fc500815d034601a452480d307b606240fe89c70946157c123823b144609d410f822105960b3452184b586462d02123c06700ca28040f5823713cd087e0338065140209d455f8a87156a2d2c0398a1111f2098431a421b89ea091a0fec067145e25240ae806312fe051c2bb418980ce29241ed80d302ba018c4bf818913b2123c0a386648313019c0328a0100c625fc05b80a903ce078419181830f5501a61c6861f00120044033806312fe12844e38147145e15044a440118012019c0318391072607f40c48011104212d44bb40118022062424f84a1043e07f4035806907220024078821b072200240c484a103fa051c3dc421b876a0194031896912ba066c2af83c9118e08dc11d8963032a25c20c4c1fd0282087c1c9839100120e3403185550a4206240a3861f1301062605b80a90c3e06244e489e903ce0cc4160821a8aab0e3403388b483fb0e4c1c880f107ca00241c680bb0152019c03280610aaa068c0fe882113f216cc20c83090a722d7c50c84c701a2182c31445b388ae15da0fec38d00120e441c981fd02ba115c29041fd81e200241c883930aaa068c1f281fd0c9e019456a8a030c5208ec51245218c3e252a0fec38d00120e441c980bb015215dc20c894b001202ec054838d01e215dc20c84770fda14840fe457788aa19b2290c06700c6153c22484310a4115560318977121e15062ad85408a43057433044b5828e0cbe25089bc843f0e4c1c88009071a00343df41fd8ab60e4c1c8806313020e34279823709861a6c32f401187260e4400487be801b02ec05484b480130e340138017001a0dcc2288017071a009c0068375097612fc004855b00c20dcc219842f002203c423b80bb017202a403380630896112420a854f0aa6087c17a832f09ca146c2aa87f50fd61fdc0fe85210d4915561f2806500c60e4c4898935125a24fc4ab81a303d603441d5c275098e1964565421f81e211dc0338063071a009c00b800d06e610bc224854308660dd425f82c683fb019403087e9098e1fda006c38d001200340ae8433002e009c1bb80f10ab6089c00889e30aaa196c0fe847f0756087a23fc06300c2066c0d187fa875700342198009002e009c1c683770ab6089c4f1865b03fa15b431185550022136c14080bb0172018428d83ab080f131c35343ab9166035c41c428180ca018442e80d71049087e2b68571047612340118017025a0b041f280bb01720194030821f0b52184c23f84db0a360b8433586a70502131c2b0885485030194031806110c2203c426887f107222640f585a0843f15b40118017025a087c170866a843f08ec05d80b900c20a0426d851a83fb00441c98009001a008c219801702ba04b4160838d01e2156c113823b0c460f940328063043e033c0cd866100d2051c4b6897512ce09d40f58ab50baa07f210fc011001a10cc004838d0ab6089c2aa862307261ef2052c1a3032900360788011001200342bb848d07ca0e34030855b043e1fd41d583c7081a12843e287e501921aac052844b0ff21f9a10fc00901e2004400685770c22068c1f2823b043e101c1e387b4880f019446188bb117a0eec25088c1117201e40a38628843f0f941da8611034608ec0328073018e101c1dd84a1046e19fc497891f125218640a38a89043e16ca33fc0c7007201cc032867f028e18a403689270b1609642cb808a8cff019448e81951235186648f893d1252051c31b8adf1511101e203893e8c230ed40318913078e128445b89050336184411d890a8c23) (ReplayFast.packedGroup 6 0x524067803b068616342e74343891a05740048149019e071c033800902ba0ee40bf8063119203b403288eb11ea0524067803b071a1e9c1e288f90ab6202411b88ff00da238c32d8343169216221dcc38d05810576033806100120e340318885100e03b40ae88310286065c09b8aa90b9e0ee41f088a708f60324206447b891a01840338063100e065c0a181c702fe103616087d887c31234030806700c6201c0cb80ed028604dc55485cf0b7a184c05b80a90046005c06b81c702ee05fc0bc87d91032026c04c81750a0a11942af849911520f6c23e43b980c2019c0318807001222140ae8831032e03b40a181371552173c1c6861f114e035c1de81c702ee05fc1dc87d8877b123c20243b981ae01840338063100e065c0768143026e16ec2f885b900ca21640548017013209441de88690772097420183fb10ee195c13a85a4877b01840338063100e065c0768143026e16d4553806510b209ec0af43b98152005c04c825100ca019c030885904ba21dc13a80d5052507f60bf81fc84bf02a400b825f01310c8603b81ed0af1092602081fd819202220aec06700c2018c40380ed071a092416e833102ba2334453415d85ba01840338063100e0c8c44881a100ca2164196887704ea0b340ae80d903fa15f431d8073103206143ec41fd80c2019c1fc83d707f6229434f864703f90926033806102c212840318807093622a40d188a707b6128c076815d03b2019442c80a90896092440c8075064208ec43b80d90c7615f444882cb16810c86030806700ca216413a823b10ed09260308067114e05dc0328859071a06143ec855f00e601040668b8111362b6411d859510ee09d4304415d82c20194033806110b2018c40380b701522ba40ef81e111520cb419184a1034621dc44888a704ea036416683db0afa1a3432840f182fe16ba022c54508690026022881f001100463d0846280130044004806700c203c44428883071e2222078c00900220114078806700c2156c12482db02ba229c24786a082bb0024008852b02ba156c1c680f108ee019c031804508c610c4224854f0642092416d806500c219e41c7848f10ae228c263869c864302ec05c851c85b7019c030828f905e20d41c78830849303c423b806300220024295815d016e011405481e7064607840c1838d00ce29a421884490a860bfa119c38f10b904be3ee838f0fad01a643a838f10f50116008800901e202e405b806700c601840128069025e08cc124889b1062201c3f881610942068c45382db07b61f6402280cd077208ec43b82750b02094412a824f10d109261c680b700c601841f283210fde2014417815d03461284575889f05b611543eb8073019a23f447d804310ce210c14784bd04910c86030832109420ef411d8828877b0c84250855b093e0e341bec55f001709d4030847f07ca11dc15e847b10122d142628833001618da190c341071e0f9405d80b9016e01842958541106a05740d18aeb05b61f7411d887b0642181c1c184c5098e22cc293851a864301cc13a80cb0b5108ce09780110012019c0308885110620ac1c784a1111104be0348011001203c41c6806700c2066c097888511060f941c783411112051c11982c10fa508ce2ce80bb0152018403980c9008a16a4296827d04f6105c4408865076a02240bd81b985f220520a3c06100ce22141f280bb0172181c1c184c5098e13d4446412f80d2004400480f1071a019c03081470fe2019c030889b025e1f6402280c9033606e423b8321093e2b54119855e8643018403387d91136129c453855d0ae215b41dc823707aa08ec347868304e221dc1468670825f01840338063100e06e423b82c1094e229c2b883db01ae08dc11d884510ee07ac13a85a1112219ac16582e1044204bc2ed81770b82061c0b388188583127c15e855e846702ec05c80a900ce01840128417076a14141de824f114a21a41f0827b0b02095412b8877046621120a3c44b028d0af62ae80bb01520f241be8416828f03c423b81b900220b042ae84a700c20af427d83c9028e1f1215ec0f108ee06e4004801105821574253838d00c20af400683c9028e1f5a15ec38d02ba0044078806908aa008c00b812d057a11dc0dc82c10aba129c1f2819b017202a4012834109f6103428283c90cb6093c17e85550b4e0c8415445a78372018429085a9168a03243e8452184ea14822aac3e5037211dc3038383098a11ea27dc38d017602a420b84fb0d2515060318061100a0e3c40542c181e211dc3f680090022157c24f852b0046057400b844b025a0b0426186928a57018434b87f4828f156c004801100c21ea4078801100d208dc1c780c900e6066c1f281b908ee0e3405d80b901520184012823b028e21ec41e849f03d62b542af841708f61414262824f1596148613d8862828f0d041c780c900e60f940cd81b908ee0e3405d80b900c209d42d4860707061314263847b04e2051c12c8849109a13d6295851a88f702ec054855d094e2b5420b850109e506261c680bb0152018c03088050f8e0e3c02280c910162b5420b823704760ed43fe81951001051e225867280d3004400480f1071a019c032806300c2216442987ff10ae0f940d1838f10ba128424f88250097018403280bb017202a4012855f15aa105c11b823b076a14141e4883b10a2093c3e7804b01aa)) (q (ReplayFast.packedGroup 6 0x21c209ac04100e603b40cb81fd019216642ca8aa90af6182410e8134830b14441da800900c201ac1c680a30fa60104031880301da12844158107832e07f406fca8f0b31028e1e280bb01520f1c20a8b17082d01ae03580cf01a2031c0018393071a037c50e88ef014626d206fc06b019e031c0018391071a02ec05480df0a72105c20c8107078e0cba083c4a111ad037e06f85310a6e157a06fc06700060e4c410806b018e23dc004806312f603b406789ef00ca27f401d80b9015208d44f281eb00da0f2c19982a9012e2bac0f4406d8152005c04e80ef04a216c42e981fa80d7002401d806d00d60024001839300c625ec076858b0b5a00ec083406b80d6037c1c6813881bf037c00480630b122a8c0018393138225ec0cb8ac681bf0184004810100c6058c1c6858b0b2e000c1c9803b017602a41e287a7082a0ed41e3818501be11dc179866c830b256c0fe88c481bf00242c48aa301da037c4e1815d834604da06fc0df001101ae2c48aa300060e4c1c8800900c628c44bb80ed00d6128431689bc80d7000c1c8806513f20e4c51885910be2162454e838d017602e4054806700c2009420c83090a3e14e45af8a19098e09e41498ab304a2093c5064003871a02ec054806702ba000c0358185170628e425084d8830b0024031806700d625e40ae8145000600ec1c681851472034c54a806b02ba0024031806712f20514076838d0076000c0c28a3901a6067c24d8a3b03460f6c0d284a303ca286c19381bb0abd0796033806513f609d40fc419f82ba01ac033838d001200ec001806312f205140c28a3901a603b403289fb033e28ec0d183db034a079450d82750bce16240fcc60900ee01d450782f913310796035815d0012018c0338979028a03b41c6803b0006061451c80d3033e28ec0d183db034a02dc054832703ca05dc09b815d00d6019c004803b00c625e40a280ed159d0696031806712f201944fd82d3145609f416686511549067e0358067071a0574004803b0006018c4bc8145030a28e423b8687080a1a820c2c06300ce25e405d80b701521284051841508320c2447a83bb0a3e14e451e8073018e28dc0368a1b04f20f8c2c4858b0b2218242cb85f103460a5451d8317093903be054801715e2026a051c0bb094901ae1c6834300120574001823b0076019c080806302c2072c11b83bd028a01ac4c3897312ca028c4be81a511920b2c0cf818501de25620d2c06300ce01940a2896b02c200ec054807304b208840bb8ae903f226242ea83db0349088612c80870b3217540fc419f80c6019c032896b04ea0e340e5898702c202a400b82cb030a08844ac85c70b8a01d40cf85f10b4a0fec1eb8293130a09441e0809c859702dc054801703be078404d83cb14c10886031806702ee061456e89588147018c033806512d608dc4b281eb04ea156c0b080b70152009c00b832307ba077c16581770442176c2cb80871192028c25d83e187960dd2043c259010d0f761918b1f05e90ef6001855b02c219b21a1c15d0012000c1a1855b02c20ef41e1c1450cd90c7e146831e877b019c0318b87130d0d0e1c681ca848f0b9433b41cb817602a410d84a10f6610620ddc0b90152009c00b8b8d05521414281837481472bac16e40038006019c3dd40038012057401d838d00ce018c06781490686000c0dd82470146065c4bc898712e60e5412e85e712fe162c2c785930ab6160c2e885d703960ef4350845f0cd90ef6031806700ca25ac01380170ff20dcc4b283b503d6102414681fa848f0574004814900ce018c1238987145203b41f0424782ba00240a480cf0076097412341bb8006057406780090076019c03181bb04ba08ec1e1897884bb12341de41bb86860574004806300ce261c076814902bf033c01d8a7481bf03b43214003868605740048149019e02a4033806500c6005c0bb817f02f206ec50389871202267c0cb809904a2000c06f825d13da285c54481eb04f617a2001c06300ce261c0328a07145211f42f380030b12291c2f282f902be285a0ddc00902fe05dc0ae8149019e019c054806500c6005c1ca840d07ba25e44b588c912fe026c04c83c104a208ec4c2897308fa01e41eb85e70b12164430485f103760a421eec177001205741ca840d02fe019c0548065002e0f744fd88eb1402026c04c823b07820f2c4fa8a0500f20f5c1fc825f05f2276c4ff82770c790fe611d8abc87bb0024076817702ba0e54206817f0292019c1ee88f5047623c41f0c6430bcd0f7605b802302ea05740338009020202a400b809b013214141ee80df04760b241f08b830abe19dc24c83c1085e11b21eec3dd08fa02a400b809b0132141405b802302ea065c1ca8149019e019c1e0846b1446292c2af85d9091e0f6c00182cb08f6290c335865687bb11f405480170136026428281970292033c033855f09ea11ec1ed83f907ba0f5c1fd8a5114a61264294869e89eb01dc03c8a1505f2000c522447d80ce09d413e827b14420be4504447b832e0524067803b153d10360bc81770292033c03380a900ca018c00b861b132a26644ac899b0136065c1e0899d047601e41eb89970bce09d454043c3832e0f0a1f0c34302ba00240a4810100ce018c0308a3902c60ef433243438686065c03180670336262424b881e86870d0c40f43b99572179a1a1c15d0012) (ReplayFast.packedGroup 6 0x714190857902ee05fc43681eb025e097c424407580c201dc03a865310da20742b782f90675057e0308319112a17d4030889f00920d040cb808b01da05742bc81eb167905762da8136828f000c036808b00c2035c03482750002058416d80d5032e050400480ed0152005c1c783d904ba051c18c888f02c6071c0bb8179102e0be4433807702fe156409783b50135051e06a819702b903be001806d00c2035c034800102c20b6c06a819702820024076814701de09740aecac9039103be045827502c20b6c06a814101da03bc57c82cd0b7617cc0cc40ef80c2227c024834102c20b6c0458141112a0bc40cb80ed00c2194c56481c502be03bc43683211585051e030806d01ae000c034800102c20b6c18b8319028e0f640778894828f018403680d7000601a4000816105b60c640a3812f011609d406a819702820024054801702ba0e3c12e888f02c6071c0bb81790132205c12882f910ce07b41228ac51695058e0cb80ed159105760b082db0632022c13a80d5032e0504030889502ba2dea0afc06102f2178a0aec0610be9051e001806d0116018406b806904ea00040b082db01aa065c0a0800901da01cc020817f1592071c0e2825d062e0c6444a80ef0c1216ac08240ef80c202e405b83e707ca22cc4588b2b0516134426682cf086e152a06bc23b00010286459838f1145022e03280610466215a036c00102c205040018009071a0e4403680d70116028c050823b136d028605180ed017602a42f38589154605744e5849709b1022e06b806d00060e44004803b000205840a0838d00ca022c4d788d3046e04e406389a1076a08ec29d89ac8117000411d80d700da00040b08003001203bc04580c701a22352045c38d02720eec1da8161028203b405d80a90142179c2c48aa302ba022c0a388e10a3e125c20c4139817602a40138017082a117c1b9408b8bce162c2cb803b0272022a050c03b01da235405082371349051e01d80ed0bce09d42c485910be20a4c09c88dd046e01e41a28b4911a104e607685e70b122a8c57c858b0b2e00ec050808904aa05f411b89a713460be44c740ef81ae000c1c88009007600040b0814101da236405082371351035e004814101ad01b60018009000205840a080d707220e4c01d80ed00ce01944ec89b300da237c11b80a1135501b60368237135501b603289b3007607ac03683c10476275c4dd8079068a2cec2f340a183d601cc0638a890b122a8c54e8b49026e0dec050822281af03b40af406b81aa2a42000c00902020004348814100c2000c1c6806300d6200c1c981470cd101ae0048001028a01ac0308009020200043488003071a2d641c78139111101ae030800100120514080869102820e3403281471112035c0358b8b0946157c0dd824080d70194030800100120514429838d0282040434881471112035c41f81eb01de009c00b818502c60dd425d806a830b0004004838d02021a44251855f02d3112c5c04163800200240a283b50caa03b408086910282000c05b80a900c207840bb806b07960efc3e98887019a02241a28ad0828f02ec05b80a9043612844a2841881af00040048101071a1fe406b844b1715035e00b838d004e00040048145097e0dd41da806101ae1f4c066800301de019442980ed0172009418b81470a0a0efc1278887046a21942908345033e21c412a85ed0521051e530806b9622019403080010012051442981010d22018c2af832b00d5035e0328061000200240a2885302021a440a0838d016e02a403180d681df019403080010012051442981010d2205041c680b70152018c0208049008e1f4c441883f01af028c133855f1112128c0f3832b0ade01ae1698881059a004a000c00300120e34031806100d6200c076814711120e3c1ec888302c6068c0c28871034a03bc1da800100c201ac1c6800900c6200c07681471112000c1ec838f1106058c0d1818510e205a42da85ad0b2e035c0328853017202a40dc8b810ff220fc0f58579068a221c1e083330fa603340458a9104a214b415441b980c2018c40180ed016e02a40828177089611440f040ef80c201ac1c6800900c6200c07681471112000c1ec838f1106058c0d1818510e205a42da85ad01ae02dc0548027002e0dcc1ba84bb097e0ccc41f8047020a05dc0f4845f03bd00060b485b50b5a01ac0308003028e22241c788830012018c40180ed00e6000432a87d3076a03ba0c2c06100c6200c0328853004e005c13a80d915221a0432a83b506e5058e06b806b00c2000c0a38163111105a606b806b00c2000c0a388890012018c40180ed02ba058e445849b02d2253206bc06b00c2051c444800307b20024031880301da04040b1882b0c9e065c06b825d151e06120d2c047046a20fa0c2c06100c6200c0cb806510a6173c55a81c704fa09ec0bc8881037221920a3c06100c601ac032885300060024080818511060d040d285bd0b72181c0f281631056193c0fc8497028e222a0fcc06100c6200c0cb800300ca214c1c680bb0152019c20c83090a5a14e45af887107ce03542d241e580060184441834100ca214c1c6806709420c245af83e715ad06961c6813900c201ac0048063100603b44158197026d06161c680bb0152061426c419f80e601940308853017200942cb8579064207ac432883f049e094412d808b0196)))) (q (q (q (ReplayFast.packedGroup 6 0x4041c680118ab60042009c00d00160004004838d001e2b9408087a0801f002c2bb400d80160004004855b001a050c336400d8012000c000800b001a004c0078946802700042ad800b00120f0c1c68001002600340058027002e00542258954802b072c11b80611092019442e80b70152009c00b807505ba07842af823b062e05dc25d887b0c7e0dd41e587dc802700042ad838d0026005403a855f171a12ec27940158896128c1c689c4802700042ad800d0016000c004866d001f0e3405d80a900ca01840a28825106a0f14051823b0f9620a40208b450f4e10541da8014801b002c0048027002e00340a1825d0cca2cdc0048101001e0da425f8b1f0ced003e004800d0286002c1c6825d0cca009c00b844b06ed003600183d907260e34000800d001e004c001839300c21e92009c027002e0b7403a801306460cb403280610abe2e341e583bf0a021f3c3e887d50fb6156c27980d904ea06841668079098a0892007c00d00060e4c1c680010012003c251849b00460f6403280610ab608dc2af8b8d07960efc25d823b09e61f3c3ef87cd0fa21f6c26281a303d6036413a80791595008e251838d004e005c009c7e306e9003e0138017166e0e4c030800f008e03ba007c06107261f2c1e08833068a0f2c0328825071a156c1fb80ed00261914007401380f201840328825047620a413a8b1700c2019441284f3098a08dc0248822801b000c0058009000201040068023089603341ec8393071a02dc054806500c2009c00b802500960b740f08075065a05dc2af8b8d170a12ec1ba83b50a0a02242e585990c06156c27984c505c60e0c00983450266216c43c8195108d012e1c9838d004e005c0258375097601b2025c061072620cc1db808307ee0e341e88b8d0476029441440238012000c000800b0082012c0358077076a03341c9855f00ea08ec11b8061105201944128083104609c401140a5872601840328825019a108c00ac01501dd01de035804b000600041c9855f00da01d619882dc80db005c1c6802706ea020c03084bf0476208c138882904b219d41fe867080d702ec01383bf0759012e00480030002002c225800c8047096432e801583d609d410f81950b3204cc2ee400d819a01040418393071a01940308027002e0dcc1da800d002a1fe4011882510462d0c24c823b106e0294414402389462d0a00ac38d15c900361c68b81004e005c1b983f707a1002e0018009000201b40058023001a0f641fb816100ca018400a8281104a216c12e8079009608ec428404b80c201940b08825032e0504076813715222aa413b813b0b9e21540e3817905f2204a00ac45700060024000806d0016008c006816108a21174007825d0d41003e1c683d901da02ec05c8061106601e41a287f91046011c0f580150c0e2ac41c1800f107101260f5857e801b05840a080ed00ca0184006807300820124455885d106a0f7c1a2819702fe03240828b7b0b562a8c2ba821d0c5d0126006838d02c2050409c83b504760104076806500c2012441280c902050126020808301da0e340308049105220cc5a2827507be0d1402581a3033a068441b8811105a125c035860115620c2441c406b80c20c8417c882680970124020808300e603b40308aa502ba0b342cb8321105a022441382f90f91012602080ed020d00360b0814101da0e3403280610092028c3ed87cb0f9e01e41ef823b001a1f42024c16100c220d43d6806111560f7c03c806510ba0504076800c8047002c1c68027002e008c22883728047035c00583c1071a0124036800102c2018401180730fba1f2c12e84570cad008e00583c1076a0e34024806d000205840018009020202dc0308023009620d441487cb07b2036403581a3033a20dc408846b032605d2035c04100c2019441282750b020964077404b80160f041da838d009201b40a0800901da000c032806100961f743e787d107b2003613a800c8097065c0a0800901da012a024c3bb0271002e03a80490015012e0bf80df049101261c68809017602a43d384d88017000c036807500ee035c000816102820024076806500c2002c02583df068a012442b882f10ea223c13a819701aa2e3a024c0ed00ca0184024806b104a20b457c85b50af207ac077c237104501ae02480ed00ca0184035887310a22be42da857903d62bb2035c04901da0194030806b10aa09dc006406b81aa065c076806104ea2ad4552857b059a07ac11b884080970e3403280611066216c43c8893032e035413a8319059a2b240e48aa5091a0f9c18488ae8017000c036800102c2050400480ed00ca0184005883310b622740cb8341009205742e0832110d60be440d817902cd00360cb806a8017000c000806d00ea035c004838d017602a4077800b082a199c1e9400b80ee05840a08061092e127c230800b032e068c41b400b8abe0d141ef838d017201940308025001a0ed457d824f028e012c4128829001620da025c3df00960d141ef8061026a169c2aa87de828f01940308857105e04d43eb400d871a003203bc07701df0e3405d80a901de0f242af82c10a6a1062077c38d017602a4160841480ef01e4039838d017602a403087db15aa20243d3841880eb000c036808b00c2035c034800102c20b6c06a81970282002407680ef0a3e051c44f83410092057c03a8ac902ba) (ReplayFast.packedGroup 6 0xc0c1438a6d025e00ec584818101520c52020c36502e2050a01dc171061e0c8c5b280af00762b9c02041bb8b0e17da0dcc42714bd059e1f883ae8273139c0b382ad14fa04e20d2c4270a9504e6273813909ce00543bb801509ce1e1c3b98783034a0e843b441a588f2185c06c878109ae1e120d1ca7705850686011819f80b206420cec303165a0bfa0cdc4e702cd066606a8472832f0c541534181884a154c0ae40dd848613e2011c18d0322037404e400f966a003c18580228173140400f809506da02e20b3c0150e2d057e2a384ad025d050e2128473164e0644533818e82732a34074c4e50ae502a60588138804301f40108176811f058c17e408981d2023a030c4ad0406130a00ac44f03020dbc1b18369002a0ab409182c5169e0b1c26082070abe02a40308166802b0604044841f002a05c423983f102bd02260c08369028602220cac40108061c120a1c18106d2135c38e87110e561cbc38c872908f2050a0c4c50909f106060c0841f002a10d423b8123089e1134272871d0e5a1c2c201872b0e5e142c20d4181889e139420e8435024611340c0872d0e561c64397870b030b11e42858b308303107421a81230e3905fe0b082ff03560632044c72b0e321c441d0808882ef0bfc180807f02c505a603e807f0601059e0b1803502de04ba054cb4f032606345a6816f015200d20b1c2b9057600d2050ca73075e02842244161831a064406e81e6817302e41e9415f86d20d241d6415d857212b42a541478742185a011c5530045050e1d080d8827700245204139817a06dc1534137851a149209ac4ed020904ce1b583d4825f0c0c17f8287049d041e27e8b16820b139439241038a9e152a02fc05f00b610d203ac075049d004627f801081e30c5417e40d981b22a140784075895a01d2078c50f0ac503be12782fc81db154416c405780ae027a06fc54f16a1036628784f681af0d5425940d5869e0fbc1d640cf8c821932066c20d04d503261f48418817707040de86c681730ecc1f483d480cf019c36c40b7817e0c52052c36b161d028e000868a814302fc09f408b884e00d2044c72d0e3a1c6430b872e80d30a740344087806a0aec041c4290a9501e6214813d163501de05e81e680eb07c42614073853a09c2036c36d042e130a035c50d0ac90046150801080d308341384067837e1af2032c1c1092a17240c040638a9a15ca021c043043d0186251807480970c1c2b3404985ca2c62023c4df09de0e2a002c4c7000901060b88470807702b4057824f00660eb2013c1d9094d00560b8801480470acc16a4007855a0bfa002c005000d005e06d8afe802b107c2374013896200d2008c56f0a79003e0f98284801b15b41ac400b83de08aa004c51301821452001c34107b22bdc54c85988003018c030800b0002000c1c680b7015201940138017001e002400887ff0ff605840e5807505ba07840068317065a05dc40082370ffa157c31f84bb07c21f1a008c063071a02ec0548027002e0e4c0088415001a25841ba80750fc500461c680bb015213641c9801100c600344b083cb00ea157a008c38d017602a426c839300c602dc054806512da25844658161046e0b740f0823b12ce0c5c0bb863f12e900260078063001600040018009071a004c01d8393029200441da80150c3e232c11d81fd077225d200ac011071a02ec05484d9076a0524067839300c602ec05b8065001a25b41e0823b131625d403c83df068a09d42f385890bf618241d1819b08ca122c4c64011871a052406783930076018c05d80a900ca009c00b8415001a25b41ba84bf0476259c4ba81eb1512162c2cb8583002207ec56688ca8027018400580630f4500460bf8086801f002c0018009071a003c00883910076125c24f84a1091a018c05d80a90abe0b041e2895d1306231c0678149033614bc2ff80f08023003c005800100061e9c250849700c60184406847f0ff601943ff838d078a0af40c4400f8016000c1c6800d02d2018c0058061001e202c00080030ab608ec40080650ffe08dc3fe81eb0abe03641ec806100c601943ff84a30ada1264406847f0022131432d8b708023018403180650ffe02ec05c851b0756203a007c38d0006002c00680630002002408080b900ca009401d839312da156c007896116f2033c336845f0ff2259c0f58a890b16160c0fd8251047625d4129824f12dd003e2ad806300ca25b40138017046e128c4b381eb047625d406882750abe2e3425d837509e60ed41e584c51196088c131821e801b018c2a0839107262602005c00b001200340008101071a00440048013028a003a009c00d001600240008003071a019403080130286156c00a80230942127c24b8837047620941be882880470184001800d0012000400580130286005416d849b004622841c788b08047002400180010016003400980230286005416d84a3011603b422580b7015201840d183e50abe08ec02480690aa609d4023812f00e601040658ac30afa165c166804b048e077a025c0cb017202dc030817703b2021c11b8315108101260248003001a022c00480010016004c0a1801505b6126c3f680610ab6019c03280a109aa101a024c0bb0172149c28c40478152005c04e85030d25008e0a1801505b6126c3f6855b071a02ec05c806700ca2bac27e850109e6153c28c84d4802b)) (q (ReplayFast.packedGroup 6 0xb4600082d0869300045554139800204e21a2c00116190916000824483f300040fc40ff800203fa0bfc00102fd07a600081e8839300040e440238002008a0ecc00103b104b6000812c82c700040b14177800205da1a1c00116050a6e000829a8683000452f40c38002030a01ac00100690cee000842086730ab41758b2e84a3000405f825103ad0cbe2828130865b141404b826e86570bac53642bb85760ab4093431f8212057e000815e83770c7c0dd813684ff14041ea41eb8002047c0f5400584fe001210ac21504e10ca62b8858483ab048c0ea8b04864f13f458842b7872227420eac549086906e61048b048147025c15b40018146000434c40a3889a0004051419f824610d42a482c48003139c27880010d1105f60ea8b6a82f701740cf415d845e06e2043c15d010d05e60bc817d02f624920bcc7af02f2237a0d2c421086902760d2809c86471e2c3c987910f1e185c3c44321885a10ac01a40c7882214f2002c0c700090ba605580bf083106a609f81a913810b7e17482de857b0b8453d40cf819e01aa105c38b089100a6014812683ff07fc1058034854f042c08d803482d305a4153425b84ea2ce2065c0cb04b50456175811484c700e41314021805a0082072c39b01c9060e0c182bc80070e3c00141f9884a07e2010c01900410c661a383510869016602c834907820dd218ac3290abd0c3e2358a6a86130e0451c40d581aa2c2a179ca5d0029012e0e0804a85e31c84273872a85df12a410d40cd8a060a7406642e985d21e5c287879a85d3142c286879485bf1e643cf85090f3909f628784ca82a712240a940418082148a0f3c05d04f9039e07381e685bb0904144c28904550b6e0d8831482ff0aac0bf42d585460cf2169c01d005e04a2168c11f021a004a07cc25904aa2772037c06f07b20dfa045c0f901150b3e1768b2e85972c3410a8290858303d40ba42bd81ea069c0ba415b80aa026a072c15b01c90ae608f8b1e856f141413842b58062007c09342a992f6250c0a28888854315c419c42938a12148a148c5030985084e1098125058d04e601a842102710a362ae81e5879a0f4c070809880df0e4c037415585f20cd2069c155027e10ec22281e480df034c037428b89361122143c4430872152a0fec30303620bf2072c0e503f90a160de811285031074081425f82462d3a040c50106d20202034c50300d1012e12f804a84fb10cc1bb427b80fe01f459142798ad20fac1e8411584120452022c369008a086a13bc35f074e2bea113c4ad040a086a0dcc4d509e5062e1268302813b062c01a408f836606e2015c55b072e089a012c0330056009400e808e809b013404e42738a1613e2133c2e115dd00161f3800484c7031c037425f96fa2d8212ec02f024d096e12a82730521094605580bf082d006e00d803106e905860b081a90319092619b855d04d5091e5b78240848b07a401a8109058908ce16f8a7a844b0b7c577422389fe2c42068c0d100dd088642984c71109087e28180450985087604b8afa804f15c4013406d8a0a01b210dc5011629010e06580428407017453c812883fb013c03841fb85620b12040c07b01020f4a0f6c56907d60f320c5c1d903d902ce03e807b014e02c40c5402180fa01fc05880b30b9a008204ec0db0139038e071819283f311b42398afd0366030a07fc16301fd07261b781c881ff108407f803480ef02b403b41f5884e0d5a0d2c553034907ce1b483d48107153c04141f180fa01fc18141b9836e0bfa0d7c2ad058903ee0d780fb027d05fe0bf81ed037107be1f9838a82ff0aac5b3416d874e0f320a9c16d08dd03fe087816f01fe06340a9817e838f071c51f41ed8aa6020a0f5c10d006907a615782b1006907261b181c883b30ad40ec41e585a2152a0efc4450876152a0ecc2b70069072e1f684148393048c0e441a3834605820e4cb63058e0abc01a41c79482158451641c582460b220d6c55308520adc2a54115822a0b22057c0af017e079a0d1c1ad0319062e0f3818a83371c3c1fe8708832f02b405583148303112c00a416785ca2c4a0afc12d0585051e11782d882270c1c06786628047103c20580c2802b005408980230f15044e00a80230e4a008c00a82ad0226048c1638a7702e21e240b282c50f26051c172874c828f051c1708736828f11e402586490c2a11a2050c1670141050e2a7854b002712bc009413986be10d2096c201041e00d2089c023002a1df2054c4fd07a9025621389148047008c00a844f0ee901065ab863080770a345bf4023802a008c096856b055a0ba401d82c3058a060c53f4023802a008c02080a9012a1c9c386872108f20e840a380d90e3e13743914095822602a4177844f0ece1dfc04a87790ef61b141d084eb0386119c3ac861507fa188424940a9889e1dc2020c015008202a4227877a815302a400a812d889e1c52089c44f0e8902a600a82ef089e1d1404ac6f90efe1b143bc828d0386142c29286390bf20c7a020c4fd06f1008e0b880410a9a2c24212848708e602a41d682ad0576007c011844f08ba04b2020c1710a9a183c5848425091211dc2398687074e02a41598163012a065c0208b3f031d02a60fa812e8083044c04a819080770ab417481a2802b066c09c817102be00541568a7714da00ec54685010986155c020403b82720ab40b88a77000e) (ReplayFast.packedGroup 6 0xc277800305ca0b0c278822509d20abc013824109c600e40cf877c804f0b94112829900060b0c13d8027023e0a8c2a184f109d2151c2a48385072e0d5c02483a507520282024c39f0186054c1914027800613c4172800309d20b2401381250ef9009e1648003089a03da001c2e50005008e5368209002900161048a6c8007000c11c8a6c80070b94001800500460a84188831306522d4c119810d044a29840bf81b704ca077406184830682009a011c21900050016001800505ca0a84194857116a629840db80b100060b94002832905420a0c22b8b5306ee07740118031084e030c53e813f09060e1c425402380060b94002832905420a0c22b844b16a60ddc0ee8031084e030c09f8483070e009c2248023069214fc1b881f4800b09ec0248003022a012400182e506ee082414e8033038a0012024c0150005002e2e183cf0a0d001616e846280070014112855305ca0aac001800b028e076c155844b0235002e002800305ca112c22b85530556089408d822d05b100161728003000a076c041820908960d92002c2a50016000c2b882e504f601240ed833d03a207ec00282c50a92150c158828b08aa0844096838909e50016001804904f6002c02d82e503b615c419e81d103f611541088201011613cc2a78004810709ec16185430a920b242b8833d0702053c002c0830515000e0028003065e0014227845d06c9020e053805b057e08042678082814f134c1204005800a029c172816714ce06ba053c00504f60754001846305ce081c05382e506d613ca002c003064e0754053821309e5000e1728005044a0aac2a9800308ba113c08d814680070014001826709e6099c11286a306a900160628005089e11741048364818b0b940028003089e11740d284e705ba0a74283813080df05442244005800a0126172823514d900fe1b8838a800b000c002803f00de0124279406f80de029e10884f280df0b941618241055e0a245338334807f09ec002800308260b9401f82c9058a012410783710eba07a41c4826e807f09ec005805b057e080404581430212118a005c2e514d9001617281af08a2000c1728005055e0afc120800b00730a241c1822a8017000c00282e5024a09ec0f4841309b60e243ae843304dd0016088812504f629f412884f2800713b415282e5000615bc19e8159035d000e2b782e5066e0c2c1728003040606ba001c2e50ade0cf419b81ab08c6078406280a714de167c1be83430a3e0c5c15681af14da016c088836706b214740058a770c0a060c10082c701aa0cfc1378003000a00e447482630b2217c414a80cb13e500e613a82950bde168c0688263007e23ca002c00511ce27d44fb803900dd001650f8a1b000a23ba001c0030a4221c414a85ed154e1f4c12d886483f7053c0fd813e836f14cc0db802681ab10f406a40a1814200c41cc42038866080a0dbc48509060a6a041c08305aa00d2058c1b701610e6e3b1875708021d6a1c6c3a901850e2e137875c87070df419a40038006214216ec56b09c20b721c0c2c3055e0b72001c8570f9e217442c884f04aa000a1bfc031003e04a21bec0ad017a07821b5c50106c22c921a0c7a70046141a16ec2dd066d01460288071024a0b220eec57103b90c26285804084df0c24137860d1111042e13d82ad035e042c2a384af09620db4162432b87fa1dba137cb83071e220a08dc2c3058a016c532410b8862152a03fc34503b22da2022c081008a086c085811b068900060228369044e085c000407b80fe01ec137431f84220caa168c121021e0d12123c4db041a140c27482468597296c120421f8a060834148821f00c212ac090836a839308440e4424784d609c452d82468427086c0408341008902ee5b182cb0522151c109406786fa02ec033874884bf0ab418f419f84be067a0eac27b05a1031e2b680c68393072412f81d480df0e4c03742cb96ba0b2a1bec6d90d62070c37041c984be07221bcc1bd16c103c60fe80f086772c7c13d8125055a0cea1b3c27b055a06bc088825086ab0aac2a882e104520b6409e80950259040e13d8102858f0db409682c8848b0d54536420785d607a410341f7848607da10cc2c70029081e122802f02bd075609181d5086a0864103431f85d60c7c0d742e7841e0b9a1aec1bf09290c860b7803482e705cc190419f85ca048c0cf82c506ce0d740f44377823e083c1008376823f0b0c164811f03d10dde0f581e905890b6e1568a6d06ee0b6c53b4377855a29b430282fc834b0abc0d2433b96c60942103c20706750d4e0968b1e82070bac1568a6d035e080410781090026040a133c21104cd08562818214868312ac256836c82ff0d04255817e83df0d4c0f74321864211d21b9c41d0891054e212815286db0494088803486d7043c01a42d185ca06bc1568a710402083c163808b0206050c168811102120d92081c08b02050b56213814283bb077416a4365855a29c41728355841e29dc0d7834f81ea04a2169c09306e90b1e15682e5165d076e2b881da857b0d6400a4251883a050a0ebc123035d058607d81608363048c15e40b1816202f405f81b1035609440eb83c9031d069616982c6800300040d2432180020c8204ec0010139021e000808683ff00040ff42a780020a9a165c0010595022e000808a83af00040eb40138002004a0a1c0010285))) (q (q (ReplayFast.packedGroup 6 0xce2a282d1086900ae1988458804f033414e824703a6055408b400b8eda1e241d0878e800b002c13d800505560b8411480ed012a04f40af4005800a115401582ad059e0052002c027000a00ac13381b10ef900ae01382ad14da06bc5978211041e29dc015834f08ba1df2015c027000a154c1568a6d041e09ec100809d0422035c019802b161500ce01381af055a2cbc5368201009100be5bc8896805711040a3402785c2002a006c05100ce070c371400b8076139401d84ef000a0bb4015800b0076003415682eb0372118a005c02b04122c7c01d84ff053e09c402a80410016041c04d8b6d018d002e0158209163e00ec27f829f04e20154013800505da0bac005809b032e02da005c02b0182082458f827b00160db41af8027000a0bb401d84ff15aa05b4017400b8076001417582ed001500be3c587370f261d34372878908f2012a015c03b09ca00ac00a844b011500ae013800505d600ec11b802b0896041c58f82ad06fe06940268049075a1202015c00505da009c175803b008213bc2728237047e2c7c156802f08c62b54019802b00b900ce2b481ef161500be013800505d60bb401d84ef09ca08dc11f8b1f055a01240178033016202fc023802b15aa0172024c12f00920b02033c6bf00a21b6a02ec1e300ce1d7414789d9072a0ada024c0bd049e07f2020c4df0077032c0248211163e0ab400282ed004e00ec3a9879f0e7a0bac367879b00120b7c33186490c4a010406e80c48083198c32685f90c921894183879b0e0213e40898243063606f4181825304aa1bac0c388e480770124274804900ba072400282ed0f0e0014176805d01960b7c0248211163e0724156803b018a08ec1218215030e0bfc18285650c9218943c081890f0500ee013800505da0124108827b019201740e482b9163e04341a280cb00d60b7c01d808f04220ae413d8b1f021a0d1415685650c96161c324862504220bb4118813700821bfc1b0818903ee07aa01dc73901521bf4183803a80d70b7c14884c30a021e04047804080bb032400282eb05da017436886ed037a1e7439f804904222c7c08080cb05be1e640dd8703018a090c27c86270c5616fc30e85f909960c74166814a80bb012427480c90092084458f82ad004e001417582ed01960b7c037805d00d60d8c1b48b630132030406180a916fa02ea060c24d018902ee365873906f21b9a035c34f05fe0c0c18282430f0201ac324864d0c4a17e40c4873b0d9a0de4374406f800a0bb406582df0192012410882eb00de02ec10980c10187010418380c30dad010603580410c96161c09b86f507fe1bda060c6cb0dfa0304373406f800a0bb4064806f011f0c1c39a406f8092084458f800505d60dfc0d2802705da032c06482ad00de08ec0678291042a151429f8055069e023a067c2df025e0d3c02a878100d601043258587026e1bd41fb83ff04fe1bda064c027000a0bb402480c909d21d02064c027000a0bb43a880cb0e9e1d54398850b05d61afc0248211163e040415680c9060a0bf412182730c4e18942df861d0c66132413e829307260b340a640cb89b60122064c04107fe1d0c1098746818b082458f82ad004e03c418180ad052e166c134818702b5030e06186bb01821bc2061c3070cfa033c32581bd0b0e04dc35a40c1837a06ea037c0fb033a06d417f404980de00141768048816f078c03387b70e9a1cdc1838792809b030402680ee81170014176877c80df001404582ed00dd022e00282ed011613ca031c0630d65026613d836d06a5022e00282ed05d608dc19d8462804703241e9400580461154002821100dd00160028023011615b45aa81c509da1df2045c02308a629b4045802304221154279408b8046115426d806f88961df2011c0230009013606080b6807f0134071400b89de118a002c2ad04f6001412f800b15e60d4403780310672009c16d80bd0162111c236400b800a115c002845b00de09ec002825f004e030c19c831f007e002c2a681af0066022c01882ad087e026423680b08133009c13d800504be00cc037811d018605cc3bb80c50ee611e43c3406f807e09ec002825f00620ce41568027074e0b6c05e80b0801709ec0d7803301160ab42e1834b00de0a3416d80ad0abe026427e8a63001500fe06584ed019613bc13d800504be0ab4065831f023a29b411c803f08862bca01fcad5007d032e002845d000a0c7c065845b09e5032e0818004818b1ddc36f87470f0e012c39a4017802e0b2a061c20f023102a616f87990e9e198c39c40838ed60e6a032cac102b901460df81bd0e950016002805109d2020a031c6c903821afa028c44d000b0ab40d78a6d041e2cbc002812901ea29da002c44b04f6001402882ad048901460318027035e044415682db017a02c4536820f015a02640288a7702ca0404061843309da2b5405480d5018a1b0436186b30d921afc1fe8064818b09bc3af87410dba1ccc3b287610a1e0a12031c027055a29b40d782db04020844107811106da02b405e80c1013202c420c8433018a170c1d3850700c6157a062c3cf0a0e113c2f540c38a9e042a050c0a106ad023e0ce80bf011e082a058c1750339029e22784f2804f009c22d8002804f009c2298002809311343be4027804e08440018049010713c43be4049889a000a01cc153071a07e2013c003073a) (ReplayFast.packedGroup 6 0x6c02f4017801a078c272836f006e007c01883b50a0204cc177827907a6008c05883e9015a03ac03a8517002e00ac019835b003217f441487cb104616640214033936e273446c80f9018d005e4ea8017018d00c62098046805f01ec010836f0f41008603d84510042112c01780b3083a10d40198553009a152a017c07b00e6001402e80210896178404f8030804301cc010810f005e027c225807b00ba0014018405f89ca0102018c4e508260104023402f8042043c041807b00ba01cc28081e509b60e7c03d850100ce00c400280b103da01e423b802d81b21cba010c45100f600140938073083a00bc010802c80bb13a403d40598082104c47b400180020262016c54700590006000805914c2005202cc55f01760272028c0ab039e05ac5b24001800a0002024ca35003228f201ac8f7143a09644f2402f8aa600d2015c37b005500a61c7802a80330e4401540018e4a139439684db00021cbc28f80090162143428f871709d2112c00c400180ba1394396806700da1b54281872f0cf60324028802f0e2e11341138001009200ac15380c5016a17ac014862080a3019c0288716805318940144051889a0614015404780261ec200bc047002e23b412988f0802f005c02840498a0a11341d3827706be2c2c0488a6302d9011e4ef88e304aa278201dc451018900e62808361018100d6159854a80670d8c1b781d8805f001438c844f000a1c4a016c033095612b41b780ce8033104c00c87c28057032c27380c280330064064402989b6033403580b0803714040f94019832a066a00bc25504b2277a009c7110daa0214377400f85c6003a008c0190051002e2268073083a11440058013089610d40c880970056153c008816103461124074834700fd004600580130322025c039802d002e00b40058013031a0734226802b0a9e0644046809708a210740248435006a112c227807300fe006c02c8319027e0dcc56081cb0022031402082a8805b002c0098191011a06342288073096a0cc42af8261060100ae0058013089a0634227802d005e0cc4015835909e500be016800b0026064404b8073002e1134016844f01ad00b620e80130016064404b844d08a2112c227807301aa05840d180e900fe0c6442f82c50e49004e0918013089e0412009c4330896002c22680130a0a2bd4044803a8027112c087844f083a002c024844d0082004c0bb80dd060a1aa435783090d59004e227844d0896104c219845100161074024802f0246043c039802d0072011c016854f00260e24050403981a200e406a8062807305f405f80388077025c0118490805f055c03880db031d002e227802f00fa002c090810f002601cc140807d0242043c009854f08a203ec0b8816b02c60e242258433011d00be017807d089a00ec023c21f09e500ee219800a805f002c09181348017112c023803b083a10d4005834d068e007c01880470896114403980fb005e017c2a7837303660a0417b817105f6122c04a829d0462092202fc44d0016107421a8363014d00d6029807101b6064a017c41d086a002c1a6834706c61134227844b00e613cc22880fb0a9e0dcc0d9817100c90096017809a8017011c03e841d02de002c28280a5012e2ccc09c833301c5002e0b78047089601f4226841d0016024c03f80350a06028c1268025062a09aa005c047053a05bc03e800b03fe09c2005c44f0896011c01d81710a06002a023c41d086a113c225845100e601f422680d501da05c40b580e9008e0dd403f805f00de064c1348271015e01dc2cf82f909fe122c020851901ce071c36840478896114420e8505012e011c03780e281d3113c22580e908b103b6228844f083a10d406a836303ae1c92073c16100a60aa2071c26d04e1037601a81630315035e11184f280ff0b4c21a407380e601ee227809c80e7112c039844f08b20b8c07440738a06113c20e820d00f60dbc22584e508b210d402a80730ae501ee1598b690956140c106807b00fe112c09e82d7089e1164272830b0ae5018e137870a801b0034031408381060014219812a810700c422d808303cd00960128014816b100c1ae4059883e2c8402c8472812b02d4009809481ab001417a40c5800a0312054c4e501510006040800081a310e40cc40cf83e20c8409740cb800a1c1a064c71b09ce1c72063c6ff0a121c02062c6b709ce1ae2061c0050e15030625584c2817f092c18683008173015407a8187024d02de110888c8133001438b406d816e01b404c8b3315ea03d403e80b901460d8410e82fb0b8502e604c8b3315ea03d403e80c101720d1405f40c1813205c457a406d816e026457a807d166603d429f806d041a02fe1488361049a00d204cc9eb09ca0264273857305e502ee22580e8816f083419640b1800a1ca2054c4db0011019e00282f0803b007412e4027800a019a00bc4db019a01a414e820d004e005a051c217040a00d204ec0050e4901be0c9806f0321026e4928835028a258204cc29d041a028a04ac3f515c5002e0058322811f109c0fa844907e2122a045c179132605e44678918810712dc0d6406f834e039a035c2430311019e22a805d88961c5a028c2571411013625b80328047008c209404b8df61ad40df86d2809304840bd8434808f029407f404181061e341958762804b09340124039805a00e201dc56f0579)) (q (ReplayFast.packedGroup 4 0x11440038001076200341b4844f089a107425c8239046e0a1c06f80b100120b7c117801080030034280844f0001004602480b6801b113c0068007097a0002006c007001a015c228844f089a003c22584130082004c001801c801b0834003c4e5002a001c226844f0022084c2808369008a0bbc10d80390162151c29f81ed00ce0dcc23b800d0c8a0e7c016400d801e113c2268369089614040f6800d00c2298c07083d300d20c3c097400d81aa078c00689bd137e00a400c801301ca20aa008c44b089e00440078015089a104c0208451002703540f1800d1381004601d8027089a113c20e84130082006c00880df002d0046227844d003610cc00180150282004415a841d0a86151c043829100aa004c02c401b889e113402084130282000c00a843309b6006c05482df0a8e0aec14880550026240a00ec069008d006e227844d0282136c02084130006005400e80a905be006c05c890300d2004a00dc12f05fe140c192401785be04ea00ac00b0301001e0078017000e002c2288aaf00a20052003c00f08a203cc07d8ab7155e001c05e812706de0bfc2a3829102d1005e079844d001e020428080450896086c557834509ca01541748132801f01ec273801700e6003a00bc07b000a01cc010844b08a200bc027805b00aa048402e801707ee) (q (ReplayFast.packedGroup 3 0x139c38a4003800a1c5c000c44f013a113c22680010896178427280410826003c20e843508a212fc25b80c50006004c06a800b000e2dbc029823d006a270437d81c30de5000e227800108a2031420e8435097612dc1b7844d0896178427280410826003c001800b034200fc07d8007007a0092001c001083a10d425d8009007a11340008451089e003c004841d086a112c2f084e50826010425b823f0006031401280fb03be03f406980ab1602022c36a4009889e000422880c5083a10d425b84bf089a112c2f084e50082104c007800716de014c11e89c100d200d4025400792860aa444481df029203f40d4400189ca) (ReplayFast.packedGroup 0 0x18001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18729 : (runProg 6 (evenMask 217) (s18729,get4 s18729 0) p18729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 33] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h3 h28 h30 h46 h54 h58 h61 h64 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18729 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6753,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z7605,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2044,Z3644⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6839 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u7 Z1149 7),(R u107 Z2428 107),Z4358⟩,⟨⟨Z440,Z7017,Z440,Z440⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u126 Z2815 126),(R Z5310 u60 60)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7267,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1788 u3 3),Z3326,(R (R Z5781 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z6778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z938 u3 3) u20 20),Z7698,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u121 Z2117 121),Z3759⟩,⟨⟨(R u7 Z314 7),Z6860,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1223,(R u108 Z2498 108),(R Z4666 u60 60)⟩,⟨⟨Z484,(R Z7072 u28 28),Z484,Z484⟩,Z1637,Z2888,(R (R (R Z5404 u26 26) u50 50) u117 117)⟩,⟨⟨(R u7 Z722 7),Z7398,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1879,Z3384,(R u58 Z5957 58)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R Z7762 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u108 (R u107 Z2222 107) 108),Z3868⟩,⟨⟨(R u71 Z332 71),Z6895,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1328,Z2605,(R Z4847 u60 60)⟩,⟨⟨Z546,(R Z7130 u28 28),Z546,Z546⟩,(R u1 Z1663 1),(R u121 Z2956 121),(R Z5596 u60 60)⟩,⟨⟨Z774,(R Z7448 u28 28),Z774,Z774⟩,Z1957,Z3443,(R u58 Z6633 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6817,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1112,(R u108 Z2287 108),(R Z4010 u42 42)⟩,⟨⟨(R u71 Z364 71),Z6943,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1422 84),(R u116 (R u84 Z2701 84) 116),(R Z5036 u50 50)⟩,⟨⟨(R u108 Z591 108),Z7197,(R u108 Z591 108),(R u108 Z591 108)⟩,Z1744,Z3231,(R (R Z5703 u60 60) u117 117)⟩,⟨⟨Z806,Z7515,Z806,Z806⟩,(R u7 Z1992 7),Z3505,Z6731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z7636,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2054,Z3661⟩,⟨⟨Z269,(R Z6843 u28 28),Z269,Z269⟩,(R u71 Z1172 71),(R u107 Z2440 107),(R Z4490 u50 50)⟩,⟨⟨Z469,Z7040,Z469,Z469⟩,(R Z1574 u29 29),Z2826,(R Z5360 u26 26)⟩,⟨⟨Z689,Z7275,Z689,Z689⟩,(R u107 Z1805 107),Z3351,(R (R Z5826 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z7713,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3806⟩,⟨⟨(R u71 Z319 71),Z6866,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1232,(R u121 Z2535 121),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨Z488,Z7084,Z488,Z488⟩,Z1641,(R u116 Z2909 116),(R (R Z5410 u26 26) u60 60)⟩,⟨⟨(R u71 Z736 71),Z7403,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1908,Z3390,(R u58 Z5997 58)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),Z7798,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u107 Z2241 107),Z3882⟩,⟨⟨(R u7 Z336 7),Z6910,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1340 u94 94) u122 122),(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z4887 u60 60)⟩,⟨⟨Z557,Z7145,Z557,Z557⟩,(R u65 Z1692 65),(R u121 Z2963 121),(R Z5632 u50 50)⟩,⟨⟨Z783,Z7463,Z783,Z783⟩,Z1966,Z3452,Z6715⟩⟩,⟨⟨⟨Z156,Z6822,Z156,Z156⟩,(R Z1123 u94 94),(R (R (R Z2318 u41 41) u46 46) u61 61),Z4030⟩,⟨⟨(R u71 Z369 71),(R Z6961 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1433,(R u116 (R u84 Z2708 84) 116),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨Z621,Z7219,Z621,Z621⟩,Z1755,(R u126 Z3301 126),(R (R Z5715 u42 42) u60 60)⟩,⟨⟨Z810,Z7541,Z810,Z810⟩,(R u71 Z2007 71),Z3521,Z6735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),Z7660,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2076,Z3689⟩,⟨⟨Z289,Z6849,Z289,Z289⟩,(R Z1203 u20 20),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4562 u42 42)⟩,⟨⟨Z476,Z7046,Z476,Z476⟩,Z1584,Z2848,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7300,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1822,Z3357,(R (R Z5860 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u108 Z2166 108),Z3826⟩,⟨⟨(R u71 Z324 71),Z6875,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1271 121),(R u121 Z2548 121),(R Z4745 u50 50)⟩,⟨⟨Z492,(R Z7097 u28 28),Z492,Z492⟩,Z1651,(R u116 Z2917 116),(R Z5441 u60 60)⟩,⟨⟨(R u71 Z745 71),Z7416,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1922 u117 117),Z3418,(R u58 Z6081 58)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6807,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z7820,Z1076,Z1076⟩,(R u108 (R u107 Z2272 107) 108),Z3915⟩,⟨⟨(R u7 Z340 7),Z6932,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1370,(R u116 Z2644 116),(R (R Z4903 u60 60) u127 127)⟩,⟨⟨(R u108 Z576 108),Z7153,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u65 Z1700 65),(R u121 Z3059 121),(R (R Z5648 u60 60) u117 117)⟩,⟨⟨Z794,Z7469,Z794,Z794⟩,(R Z1974 u110 110),Z3472,Z6720⟩⟩,⟨⟨⟨Z189,(R Z6829 u28 28),Z189,Z189⟩,(R Z1128 u94 94),(R (R Z2345 u110 110) u125 125),Z4210⟩,⟨⟨(R u1 Z398 1),Z6985,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1437 84),(R u116 (R u84 Z2712 84) 116),(R Z5220 u60 60)⟩,⟨⟨(R u93 Z635 93),Z7240,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1759,(R u126 Z3306 126),(R (R Z5762 u42 42) u50 50)⟩,⟨⟨(R u65 Z843 65),Z7558,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2018 71),Z3550,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6772,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R Z7689 u28 28),Z910,Z910⟩,Z2081,Z3750⟩,⟨⟨Z294,Z6855,Z294,Z294⟩,(R u84 Z1213 84),(R u108 Z2486 108),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨Z480,Z7063,Z480,Z480⟩,Z1614,(R (R Z2875 u117 117) u127 127),(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R u7 Z713 7),(R Z7355 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u108 Z1859 108),Z3375,(R (R Z5868 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7749 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u108 (R u107 Z2217 107) 108),Z3832⟩,⟨⟨(R u71 Z328 71),Z6886,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u93 Z1279 93) 121),(R u116 Z2590 116),(R (R Z4797 u26 26) u60 60)⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z7118 u28 28),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,(R Z1655 u94 94),(R u116 Z2923 116),(R Z5501 u60 60)⟩,⟨⟨Z758,Z7437,Z758,Z758⟩,Z1937,Z3427,(R u58 Z6317 58)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z7834,Z1088,Z1088⟩,(R u108 (R u107 Z2276 107) 108),Z3955⟩,⟨⟨(R u7 Z344 7),Z6938,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1391,(R u116 Z2694 116),(R Z4985 u50 50)⟩,⟨⟨(R u108 Z585 108),Z7181,(R u108 Z585 108),(R u108 Z585 108)⟩,Z1712,(R u108 Z3116 108),(R (R Z5666 u42 42) u50 50)⟩,⟨⟨Z800,Z7480,Z800,Z800⟩,(R u7 Z1984 7),Z3498,Z6724⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1139 7),Z2404,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u65 Z422 65),Z7009,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u93 Z1487 93),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z5271 u42 42) u50 50)⟩,⟨⟨Z653,(R Z7250 u28 28),Z653,Z653⟩,Z1764,Z3319,(R (R (R Z5775 u42 42) u50 50) u117 117)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z7589 u28 28),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z2035,Z3619,Z6748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6754 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z7607,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2047,Z3645⟩,⟨⟨Z247,(R Z6840 u28 28),Z247,Z247⟩,(R u71 Z1163 71),(R u107 Z2432 107),Z4426⟩,⟨⟨(R Z461 u26 26),Z7030,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u126 Z2816 126),(R (R Z5312 u60 60) u127 127)⟩,⟨⟨Z679,Z7269,Z679,Z679⟩,(R (R Z1791 u3 3) u43 43),Z3327,(R (R (R Z5784 u42 42) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6779,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z940 u3 3) u20 20),Z7705,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u121 Z2119 121),Z3787⟩,⟨⟨(R u7 Z315 7),Z6862,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1225 84),(R u108 Z2499 108),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨Z485,Z7075,Z485,Z485⟩,Z1638,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5405 u26 26) u50 50)⟩,⟨⟨(R u7 Z723 7),Z7399,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1893,Z3385,(R u58 Z5961 58)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6798,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z7769,Z1023,Z1023⟩,(R u108 (R u107 Z2223 107) 108),Z3875⟩,⟨⟨(R u71 Z333 71),Z6896,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1336 u94 94) u122 122),(R Z2611 u122 122),(R Z4857 u60 60)⟩,⟨⟨Z547,(R Z7132 u28 28),Z547,Z547⟩,(R u1 Z1666 1),(R u121 Z2957 121),(R Z5606 u60 60)⟩,⟨⟨Z777,(R Z7450 u28 28),Z777,Z777⟩,Z1960,Z3445,(R u58 Z6685 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1114,(R u108 Z2294 108),Z4018⟩,⟨⟨(R u71 Z365 71),Z6952,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1425 84),(R u116 (R u84 Z2702 84) 116),(R Z5040 u60 60)⟩,⟨⟨Z593,Z7207,Z593,Z593⟩,Z1746,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z5705 u60 60)⟩,⟨⟨Z807,(R Z7524 u28 28),Z807,Z807⟩,(R u7 Z1993 7),Z3506,Z6732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z7640,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2058,Z3663⟩,⟨⟨Z270,(R Z6845 u28 28),Z270,Z270⟩,(R u71 Z1175 71),(R Z2451 u127 127),(R Z4506 u60 60)⟩,⟨⟨Z470,Z7042,Z470,Z470⟩,(R u93 Z1580 93),Z2827,(R (R Z5361 u26 26) u60 60)⟩,⟨⟨(R Z699 u94 94),Z7278,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1814,Z3352,(R (R Z5841 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6783 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z7734 u28 28),Z969,Z969⟩,(R u121 Z2126 121),Z3809⟩,⟨⟨(R u71 Z320 71),Z6869,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1265 121),(R u121 Z2541 121),(R Z4722 u60 60)⟩,⟨⟨Z489,Z7088,Z489,Z489⟩,Z1642,(R u116 Z2910 116),(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨⟨(R u71 Z739 71),Z7406,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1919,Z3412,(R u58 Z6001 58)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),Z7800,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u108 (R u107 Z2269 107) 108),Z3884⟩,⟨⟨(R u7 Z337 7),Z6912,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1341,(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4896 u60 60)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z7147,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u65 Z1694 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5636 u60 60)⟩,⟨⟨Z784,Z7465,Z784,Z784⟩,Z1969,Z3469,Z6716⟩⟩,⟨⟨⟨Z159,Z6823,Z159,Z159⟩,(R Z1124 u94 94),Z2336,Z4038⟩,⟨⟨(R u71 Z370 71),Z6964,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1434 84),(R u116 Z2709 116),(R Z5054 u60 60)⟩,⟨⟨(R u93 Z628 93),Z7220,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1756,(R u126 Z3303 126),(R Z5736 u60 60)⟩,⟨⟨(R u1 Z814 1),Z7543,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2010 71),Z3524,Z6737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6766,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z7662,Z907,Z907⟩,Z2077,Z3696⟩,⟨⟨Z290,Z6850,Z290,Z290⟩,(R Z1205 u20 20),(R (R Z2478 u46 46) u64 64),(R (R Z4566 u42 42) u50 50)⟩,⟨⟨Z477,Z7048,Z477,Z477⟩,Z1585,(R (R Z2872 u117 117) u127 127),(R (R Z5374 u26 26) u42 42)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7302,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1825,Z3359,(R (R (R Z5862 u50 50) u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),(R Z7745 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u108 Z2177 108),Z3827⟩,⟨⟨(R u71 Z325 71),Z6877,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2556 u117 117),(R Z4749 u60 60)⟩,⟨⟨Z499,Z7100,Z499,Z499⟩,Z1652,Z2920,(R Z5452 u60 60)⟩,⟨⟨(R u71 Z746 71),Z7418,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1923 u117 117),Z3422,(R u58 Z6141 58)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6808 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z7822,Z1077,Z1077⟩,(R u108 (R u107 Z2273 107) 108),Z3923⟩,⟨⟨(R u7 Z341 7),Z6933,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1388,(R u116 Z2649 116),(R Z4935 u60 60)⟩,⟨⟨(R u108 Z579 108),Z7155,(R u108 Z579 108),(R u108 Z579 108)⟩,(R u65 Z1701 65),(R u121 (R u107 Z3060 107) 121),(R Z5650 u60 60)⟩,⟨⟨Z796,Z7471,Z796,Z796⟩,(R Z1975 u110 110),Z3489,(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1132 7),(R (R Z2346 u110 110) u125 125),(R Z4214 u42 42)⟩,⟨⟨(R u65 Z415 65),(R Z6993 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1438 84),(R u116 Z2713 116),(R Z5245 u60 60)⟩,⟨⟨(R u93 Z641 93),Z7241,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1760,(R Z3315 u127 127),(R (R Z5766 u42 42) u60 60)⟩,⟨⟨(R u65 Z849 65),Z7577,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),Z3611,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R Z7690 u28 28),Z915,Z915⟩,Z2082,Z3756⟩,⟨⟨Z295,Z6856,Z295,Z295⟩,Z1217,(R u108 Z2487 108),(R Z4650 u50 50)⟩,⟨⟨Z481,Z7068,Z481,Z481⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2876 u127 127),(R (R Z5397 u26 26) u50 50)⟩,⟨⟨(R u7 Z714 7),Z7370,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u108 Z1862 108),Z3378,(R (R Z5869 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7751 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u108 (R u107 Z2219 107) 108),Z3854⟩,⟨⟨(R u71 Z329 71),Z6888,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 (R u93 Z1280 93) 121),(R u116 Z2598 116),(R Z4811 u60 60)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z7121,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R Z1656 u94 94),Z2924,(R (R Z5504 u60 60) u117 117)⟩,⟨⟨Z761,Z7439,Z761,Z761⟩,Z1951,Z3428,(R u58 Z6321 58)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6812,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1103,(R u108 (R u107 Z2277 107) 108),(R Z3967 u60 60)⟩,⟨⟨(R u71 Z361 71),Z6939,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1392,(R u116 (R u84 Z2696 84) 116),(R Z4989 u60 60)⟩,⟨⟨(R u108 Z587 108),(R Z7192 u28 28),(R u108 Z587 108),(R u108 Z587 108)⟩,(R (R Z1737 u42 42) u50 50),(R u116 (R u108 Z3117 108) 116),(R Z5691 u60 60)⟩,⟨⟨Z803,Z7494,Z803,Z803⟩,(R u7 Z1986 7),Z3500,Z6725⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6834,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u7 Z1141 7),Z2409,(R (R Z4308 u26 26) u60 60)⟩,⟨⟨(R u65 Z424 65),Z7011,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u93 Z1490 93),(R u126 Z2809 126),(R Z5296 u60 60)⟩,⟨⟨Z654,(R Z7252 u28 28),Z654,Z654⟩,Z1768,Z3321,(R (R Z5776 u42 42) u50 50)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z7590 u28 28),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z2036,Z3620,Z6749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z7612,Z897,Z897⟩,Z2048,Z3649⟩,⟨⟨Z267,(R Z6841 u28 28),Z267,Z267⟩,(R u71 Z1167 71),(R u107 Z2434 107),(R Z4462 u60 60)⟩,⟨⟨(R Z462 u42 42),Z7038,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1553,(R u126 Z2818 126),(R Z5352 u26 26)⟩,⟨⟨Z680,Z7272,Z680,Z680⟩,(R u107 Z1793 107),Z3328,(R (R Z5786 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z942 u3 3) u20 20),Z7707,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u121 (R u107 Z2121 107) 121),Z3803⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z6863,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,(R u84 Z1226 84),Z2500,Z4698⟩,⟨⟨Z486,Z7077,Z486,Z486⟩,Z1639,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨(R u7 Z725 7),Z7400,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1898,Z3386,(R u58 Z5969 58)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),Z7776,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u108 (R u107 Z2225 107) 108),Z3880⟩,⟨⟨Z334,(R Z6907 u28 28),Z334,Z334⟩,(R (R Z1337 u94 94) u122 122),Z2613,(R (R Z4862 u42 42) u50 50)⟩,⟨⟨Z548,Z7138,Z548,Z548⟩,(R u1 Z1672 1),(R u121 Z2961 121),(R (R Z5611 u42 42) u50 50)⟩,⟨⟨Z779,Z7454,Z779,Z779⟩,Z1962,Z3446,Z6713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6819 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1115,Z2295,Z4022⟩,⟨⟨(R u71 Z367 71),Z6958,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1431 84),(R u116 (R u84 Z2705 84) 116),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z599,Z7208,Z599,Z599⟩,Z1750,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5707 u60 60) u127 127)⟩,⟨⟨Z808,(R Z7526 u28 28),Z808,Z808⟩,(R u7 Z1995 7),Z3517,Z6733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6761,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R Z7644 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2070,Z3665⟩,⟨⟨Z287,(R Z6847 u28 28),Z287,Z287⟩,Z1197,Z2454,Z4526⟩,⟨⟨Z472,(R Z7043 u28 28),Z472,Z472⟩,(R u93 Z1581 93),Z2830,(R (R Z5367 u26 26) u50 50)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7284,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1818,Z3353,(R Z5850 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R Z7736 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2128 121),Z3823⟩,⟨⟨(R u71 Z321 71),Z6871,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u93 Z1268 93) 121),(R u121 Z2542 121),(R Z4724 u60 60)⟩,⟨⟨Z490,Z7090,Z490,Z490⟩,Z1649,(R u116 Z2911 116),(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R u71 Z740 71),Z7412,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1920 u117 117),Z3413,(R u58 Z6009 58)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),Z7809,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u108 (R u107 Z2270 107) 108),Z3886⟩,⟨⟨(R u7 Z338 7),Z6925,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1358,(R u116 Z2640 116),(R (R Z4899 u60 60) u117 117)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z7149,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u65 Z1695 65),(R u121 (R u107 Z3047 107) 121),(R (R Z5641 u50 50) u60 60)⟩,⟨⟨Z787,Z7467,Z787,Z787⟩,(R Z1971 u110 110),Z3470,Z6717⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6824,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1126 u94 94),(R (R Z2342 u110 110) u125 125),(R Z4042 u60 60)⟩,⟨⟨(R u1 Z389 1),Z6975,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1435 84),(R u116 (R u84 Z2710 84) 116),(R (R Z5056 u60 60) u127 127)⟩,⟨⟨Z629,Z7222,Z629,Z629⟩,Z1757,(R u126 Z3304 126),(R (R Z5741 u50 50) u60 60)⟩,⟨⟨(R u1 Z823 1),Z7547,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2012 71),Z3546,(R Z6738 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z6769 u28 28),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z908,Z7667,Z908,Z908⟩,Z2078,Z3735⟩,⟨⟨Z291,Z6851,Z291,Z291⟩,(R Z1207 u20 20),(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4570 u42 42)⟩,⟨⟨Z478,Z7050,Z478,Z478⟩,(R Z1604 u127 127),(R (R Z2873 u117 117) u127 127),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨(R u7 Z707 7),Z7325,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1831,Z3372,(R (R Z5864 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6788,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z7747 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R Z2187 u110 110) u122 122),Z3829⟩,⟨⟨(R u71 Z326 71),Z6882,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1276 121),(R u116 Z2587 116),(R Z4782 u60 60)⟩,⟨⟨(R Z514 u3 3),Z7102,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1653 u94 94),(R u116 Z2921 116),(R (R Z5471 u42 42) u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z7434 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,Z3424,(R u58 Z6149 58)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z7824,Z1079,Z1079⟩,(R u108 (R u107 Z2274 107) 108),Z3931⟩,⟨⟨(R u7 Z342 7),Z6935,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1389,Z2665,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R u108 Z582 108),Z7164,(R u108 Z582 108),(R u108 Z582 108)⟩,(R u65 Z1704 65),(R u116 (R u108 Z3114 108) 116),(R (R Z5652 u60 60) u127 127)⟩,⟨⟨Z798,Z7473,Z798,Z798⟩,(R Z1976 u110 110),Z3491,Z6722⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6831,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1135 7),(R Z2347 u125 125),Z4226⟩,⟨⟨(R u65 Z418 65),(R Z6994 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1443,Z2735,(R Z5256 u60 60)⟩,⟨⟨Z647,Z7243,Z647,Z647⟩,Z1761,Z3317,(R (R Z5768 u42 42) u50 50)⟩,⟨⟨(R u65 Z856 65),Z7581,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2023 71),Z3613,Z6743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z7692 u28 28),Z928,Z928⟩,(R u121 (R u107 Z2112 107) 121),Z3757⟩,⟨⟨Z296,Z6857,Z296,Z296⟩,(R u84 Z1219 84),Z2489,Z4654⟩,⟨⟨Z482,Z7069,Z482,Z482⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2877 u117 117) u127 127),(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R u7 Z716 7),Z7377,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u116 (R u108 Z1864 108) 116),Z3380,(R (R (R Z5871 u60 60) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z7753 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u108 (R u107 Z2220 107) 108),Z3861⟩,⟨⟨(R u71 Z330 71),Z6890,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1317,(R u116 Z2599 116),(R Z4832 u50 50)⟩,⟨⟨(R u107 Z535 107),Z7122,(R u107 Z535 107),(R u107 Z535 107)⟩,(R Z1658 u94 94),Z2928,(R Z5506 u60 60)⟩,⟨⟨Z770,(R Z7445 u28 28),Z770,Z770⟩,Z1953,Z3430,(R u58 Z6329 58)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6813,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1105,(R u108 (R u107 Z2278 107) 108),Z3982⟩,⟨⟨(R u71 Z362 71),Z6940,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1393,(R u116 Z2697 116),(R Z5000 u60 60)⟩,⟨⟨(R u108 Z588 108),Z7194,(R u108 Z588 108),(R u108 Z588 108)⟩,Z1740,(R u126 Z3201 126),(R (R Z5696 u50 50) u60 60)⟩,⟨⟨Z804,Z7504,Z804,Z804⟩,(R u7 Z1987 7),Z3501,Z6726⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6836,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u7 Z1146 7),(R Z2423 u43 43),Z4342⟩,⟨⟨(R u65 Z427 65),Z7013,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u126 Z2812 126),(R Z5305 u60 60)⟩,⟨⟨Z657,Z7258,Z657,Z657⟩,Z1771,Z3322,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z7592 u28 28),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,Z2041,Z3635,Z6750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z7613,Z899,Z899⟩,Z2049,Z3651⟩,⟨⟨Z268,(R Z6842 u28 28),Z268,Z268⟩,(R u71 Z1169 71),(R u107 Z2438 107),(R Z4474 u42 42)⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z7039,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,Z1560,(R Z2821 u117 117),(R (R Z5357 u26 26) u50 50)⟩,⟨⟨Z683,Z7273,Z683,Z683⟩,(R u107 Z1802 107),Z3335,(R (R (R Z5788 u42 42) u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6781,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z943 u3 3),Z7712,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u121 (R u107 Z2123 107) 121),Z3805⟩,⟨⟨(R u71 Z318 71),Z6864,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1228,(R Z2504 u110 110),(R Z4702 u60 60)⟩,⟨⟨Z487,Z7082,Z487,Z487⟩,Z1640,(R u116 Z2905 116),(R (R (R Z5407 u26 26) u50 50) u127 127)⟩,⟨⟨(R u71 Z733 71),Z7402,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1902,Z3388,(R u58 (R Z5989 u28 28) 58)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z7777,Z1046,Z1046⟩,(R u107 Z2232 107),Z3881⟩,⟨⟨(R u7 Z335 7),Z6909,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1339 u94 94) u122 122),Z2632,(R Z4883 u50 50)⟩,⟨⟨Z551,Z7140,Z551,Z551⟩,(R u65 Z1689 65),(R u121 Z2962 121),(R (R Z5615 u42 42) u60 60)⟩,⟨⟨Z780,Z7461,Z780,Z780⟩,Z1963,Z3447,Z6714⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1121,(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z4026 u50 50)⟩,⟨⟨(R u71 Z368 71),Z6960,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1432,(R u116 (R u84 Z2707 84) 116),(R Z5049 u60 60)⟩,⟨⟨(R Z620 u29 29),Z7210,(R Z620 u29 29),(R Z620 u29 29)⟩,Z1753,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5711 u42 42) u50 50)⟩,⟨⟨Z809,Z7539,Z809,Z809⟩,(R u7 Z1996 7),Z3519,Z6734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z7645 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2071,Z3670⟩,⟨⟨Z288,Z6848,Z288,Z288⟩,Z1198,Z2463,Z4542⟩,⟨⟨Z473,Z7045,Z473,Z473⟩,(R u93 Z1582 93),Z2836,(R Z5370 u26 26)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7293,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1819,Z3355,(R (R (R Z5858 u50 50) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6785,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z7741 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u108 Z2164 108),Z3825⟩,⟨⟨(R u71 Z322 71),Z6873,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1270 121),(R u121 Z2547 121),(R (R Z4732 u60 60) u127 127)⟩,⟨⟨Z491,Z7096,Z491,Z491⟩,Z1650,(R u116 Z2916 116),(R (R (R Z5417 u26 26) u60 60) u127 127)⟩,⟨⟨(R u71 Z742 71),Z7415,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1921 u117 117),Z3415,(R u58 Z6029 58)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z7818,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u108 (R u107 Z2271 107) 108),Z3895⟩,⟨⟨(R u7 Z339 7),Z6927,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1368,(R u116 Z2642 116),(R Z4901 u60 60)⟩,⟨⟨Z573,Z7152,Z573,Z573⟩,(R u65 Z1698 65),(R u121 (R u107 Z3058 107) 121),(R Z5645 u60 60)⟩,⟨⟨Z788,Z7468,Z788,Z788⟩,(R Z1972 u110 110),Z3471,Z6718⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6826,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1127 u94 94),(R (R Z2344 u110 110) u125 125),(R Z4046 u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z6982 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1436,(R u116 (R u84 Z2711 84) 116),(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R u93 Z631 93),Z7233,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1758,(R u126 Z3305 126),(R Z5750 u60 60)⟩,⟨⟨(R u65 Z840 65),Z7549,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2016 71),Z3547,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z7668,Z909,Z909⟩,Z2079,Z3738⟩,⟨⟨Z293,Z6853,Z293,Z293⟩,(R u84 Z1209 84),(R u108 Z2485 108),(R Z4578 u42 42)⟩,⟨⟨Z479,Z7061,Z479,Z479⟩,Z1606,(R Z2874 u117 117),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R u7 Z710 7),Z7346,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u116 (R u108 Z1858 108) 116),Z3373,(R Z5866 u60 60)⟩⟩,⟨⟨⟨Z35,Z6790,Z35,Z35⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z7748 u28 28),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u108 (R u107 Z2216 107) 108),Z3830⟩,⟨⟨(R u71 Z327 71),Z6884,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1277 121),(R u116 Z2589 116),(R (R Z4793 u26 26) u50 50)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z7111,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R Z1654 u94 94),(R u116 Z2922 116),(R (R Z5497 u50 50) u60 60)⟩,⟨⟨(R u71 Z751 71),Z7436,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1928,Z3425,(R u58 Z6313 58)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z7826,Z1082,Z1082⟩,(R u108 (R u107 Z2275 107) 108),Z3947⟩,⟨⟨(R u7 Z343 7),(R Z6936 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1390,(R u116 Z2693 116),(R Z4964 u60 60)⟩,⟨⟨Z583,Z7166,Z583,Z583⟩,Z1706,(R u116 Z3115 116),(R Z5661 u60 60)⟩,⟨⟨Z799,Z7474,Z799,Z799⟩,(R u7 Z1981 7),Z3495,Z6723⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6832,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1137 7),Z2401,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨(R u65 Z421 65),(R Z6996 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u93 Z1485 93),(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z5266 u60 60)⟩,⟨⟨Z652,(R Z7249 u28 28),Z652,Z652⟩,Z1762,Z3318,(R (R Z5772 u42 42) u60 60)⟩,⟨⟨Z859,Z7583,Z859,Z859⟩,Z2030,Z3617,Z6747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z7696 u28 28),Z935,Z935⟩,(R u121 Z2115 121),Z3758⟩,⟨⟨Z298,Z6858,Z298,Z298⟩,(R u84 Z1221 84),(R u108 Z2497 108),Z4662⟩,⟨⟨Z483,Z7071,Z483,Z483⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2878,(R (R Z5403 u26 26) u50 50)⟩,⟨⟨(R u7 Z719 7),Z7378,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1871,Z3382,(R (R Z5872 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6796 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z7760 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u108 (R u107 Z2221 107) 108),Z3866⟩,⟨⟨(R u71 Z331 71),Z6894,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1322,(R u116 Z2602 116),(R Z4836 u60 60)⟩,⟨⟨Z540,Z7123,Z540,Z540⟩,Z1659,(R u121 Z2955 121),(R (R Z5508 u60 60) u127 127)⟩,⟨⟨Z771,(R Z7446 u28 28),Z771,Z771⟩,Z1956,Z3434,(R u58 Z6609 58)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6815,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,(R u108 Z2281 108),Z4006⟩,⟨⟨(R u71 Z363 71),Z6941,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1421,(R u116 (R u84 Z2699 84) 116),(R (R Z5019 u42 42) u60 60)⟩,⟨⟨(R u108 Z590 108),Z7195,(R u108 Z590 108),(R u108 Z590 108)⟩,Z1743,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R Z5700 u60 60)⟩,⟨⟨Z805,Z7505,Z805,Z805⟩,(R u7 Z1990 7),Z3503,Z6728⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6838,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1148 7),(R Z2426 u43 43),Z4350⟩,⟨⟨Z436,Z7016,Z436,Z436⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u126 Z2813 126),(R (R Z5308 u60 60) u117 117)⟩,⟨⟨Z663,Z7265,Z663,Z663⟩,(R (R Z1787 u3 3) u43 43),Z3325,(R (R (R Z5778 u42 42) u50 50) u127 127)⟩,⟨⟨(R u84 Z891 84),Z7598,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2042,Z3642,Z6751⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18729 ok18729)
