import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25443 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 819754095341912116) (lf 286725) (lf 286725)) (node (lf 12416491657) (lf 8412724223781565628506) (lf 12416491657) (lf 12416491657)) (node (lf 1062963875027648652) (lf 6272631656766815633428) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17249018049)) (node (node (lf 9887797121271134789636) (lf 7822320307239519846454) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3959873587) (lf 1103490769484300296) (lf 3959873587) (lf 3959873587)) (node (lf 1745097) (lf 936849888703545382) (lf 1745097) (lf 1745097)) (lf 136350985707564)) (node (node (lf 117110136348821) (lf 1026943867054456890) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705591) (lf 1103489671985922086) (lf 69823216705591) (lf 69823216705591)) (lf 15369789605) (lf 8412526029114077249560)) (node (node (lf 15101075615) (lf 8412697192288196706376) (lf 15101075615) (lf 15101075615)) (node (lf 13893165251) (lf 828743704423596040) (lf 13893165251) (lf 13893165251)) (lf 62129789599792) (lf 136349911302172))) (node (node (node (lf 1597579) (lf 900818889976905780) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8486529217773582450784) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 936849887495585812) (lf 62128917192777) (lf 62128917192777)) (lf 3195149)) (node (node (lf 1302667) (lf 981884781439172662) (lf 1302667) (lf 1302667)) (node (lf 1098979476296319124) (lf 1103492968776024076) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 855785096081817648) (lf 50033349713947) (lf 50033349713947)) (lf 900825487650652224)) (node (node (lf 1253401) (lf 16644030522) (lf 1253401) (lf 1253401)) (node (lf 17248559295) (lf 1130534359763107882) (lf 17248559295) (lf 17248559295)) (lf 127008828350631) (lf 1116998270905221144)) (node (node (lf 1335331) (lf 1035937873914544200) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 7453232278088559411208) (lf 13490512009) (lf 13490512009)) (lf 811091) (lf 136349911695388))) (node (node (node (lf 9463472261) (lf 8486511179185817124916) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 1117019166726733924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609906933904) (lf 855785094336987158) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3350935)) (node (node (lf 1204243) (lf 900825483422728250) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1103489670912180246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 909834889216999492) (lf 1843297) (lf 1843297)) (lf 136353133158476)) (node (node (lf 1269787) (lf 8486484164185122619456) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 134703463465030) (lf 14161633475) (lf 14161633475)) (lf 2040049) (lf 8043735262827291246616)) (node (node (lf 10773132750418740527108) (lf 8486529206778466173004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1486246157188948034) (lf 7231979435594699227144) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 1859795) (lf 136350985044012))) (node (node (node (lf 145137145552900) (lf 918834384642457654) (lf 145137145552900) (lf 145137145552900)) (node (lf 4362477613) (lf 1130484879457419272) (lf 4362477613) (lf 4362477613)) (node (lf 5704810516) (lf 882806693040783396) (lf 5704810516) (lf 5704810516)) (lf 3318163)) (node (node (lf 46732801187861) (lf 954875276826345530) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 1103473179177041956) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 8781560010671462629438) (lf 6913040483) (lf 6913040483)) (lf 16644137086)) (node (node (lf 86322065875085) (lf 1117024661869035584) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 1103490773510832196) (lf 117111747289221) (lf 117111747289221)) (lf 1957999) (lf 8486529178191163850776)) (node (node (lf 8412526040113556504708) (lf 1117015867118059604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633099788) (lf 6051225687487578062860) (lf 43985633099788) (lf 43985633099788)) (lf 2105593) (lf 8855392013067104190508)))) (node (node (node (node (lf 1161964990027153412) (lf 7379562419573154644020) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1515697) (lf 8486529214475047567450) (lf 1515697) (lf 1515697)) (node (lf 16040730831) (lf 7305658332095684329492) (lf 16040730831) (lf 16040730831)) (lf 1157561459784024256)) (node (node (lf 112710479093893) (lf 8855337975369133785142) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 1130517864806744072) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 8781505954281794551846) (lf 2040033) (lf 2040033)) (lf 954863185889493046)) (node (node (lf 7822230220957885309074) (lf 136354475016250) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12886466718) (lf 1103496269055787046) (lf 12886466718) (lf 12886466718)) (lf 9003074083391570215076) (lf 810731504266543128)) (node (node (lf 12953297041) (lf 8412724213885960978504) (lf 12953297041) (lf 12953297041)) (node (lf 1646665) (lf 7674512142180183867400) (lf 1646665) (lf 1646665)) (lf 16175194321) (lf 900805695837372444))) (node (node (node (lf 7158066364012550996100) (lf 8043735278220454035508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1026943868799320160) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 7305793440084505690132) (lf 114912858317001) (lf 114912858317001)) (lf 3195157)) (node (node (lf 1695903) (lf 1008906379203444790) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 1130500273425743892) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 7231979457584931782704) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 954873081494143048)) (node (node (lf 10268893333) (lf 8855337980866691924032) (lf 10268893333) (lf 10268893333)) (node (lf 1153027620231119024) (lf 1130507971886301232) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16175128805) (lf 8265042148516679974936)) (node (node (lf 2886000675) (lf 1117024662405906504) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 828759097586614280) (lf 114912455598217) (lf 114912455598217)) (lf 2023669) (lf 8264952087519248678956))) (node (node (node (lf 10000375941) (lf 1008905281033994292) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 125352782151780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745107) (lf 7231979443291280621590) (lf 1745107) (lf 1745107)) (lf 3211591)) (node (node (lf 10134659219) (lf 1035933474257109050) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1130525562327777302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510329936) (lf 936857586492899398) (lf 6510329936) (lf 6510329936)) (lf 136353670029396)) (node (node (lf 120407060603027) (lf 8412724209487914467392) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 138002669437008) (lf 46734412161093) (lf 46734412161093)) (lf 61030076604459) (lf 1117009266021662744)) (node (node (lf 125905692565667) (lf 1117024662674341964) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 7305793433487435923464) (lf 120410416439491) (lf 120410416439491)) (lf 2040053) (lf 1116998272247398444))) (node (node (node (lf 145140366901257) (lf 1035927976698921014) (lf 145140366901257) (lf 145140366901257)) (node (lf 12953460909) (lf 1130493675550572552) (lf 12953460909) (lf 12953460909)) (node (lf 1827027) (lf 8781505953182282924068) (lf 1827027) (lf 1827027)) (lf 3219847)) (node (node (lf 86321931657363) (lf 136353132675130) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622809) (lf 1130500274499485732) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 8191291226307494019142) (lf 15369789635) (lf 15369789635)) (lf 8855139800492854706200)) (node (node (lf 1302679) (lf 8486421118188385828936) (lf 1302679) (lf 1302679)) (node (lf 7822338331541218279556) (lf 1103496271203270726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7584211047) (lf 1117019161626460184)) (node (node (lf 1035927981061849222) (lf 1117018066141347924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 828755799320117260) (lf 114912724082829) (lf 114912724082829)) (lf 2105595) (lf 8855419034664868462636)))) (node (node (node (node (lf 1335429) (lf 8855301945472603127860) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1026940570264436826) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 7453250299084138692628) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 8043699250522946633782) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557179428) (lf 1130493675819008012) (lf 3557179428) (lf 3557179428)) (node (lf 2039961) (lf 7674755353052736733222) (lf 2039961) (lf 2039961)) (lf 136351656763446)) (node (node (lf 1237015) (lf 126450951569466) (lf 1237015) (lf 1237015)) (node (lf 4362584112) (lf 1130534359494672422) (lf 4362584112) (lf 4362584112)) (lf 531485236082262086) (lf 900803493190123544)) (node (node (lf 15101075609) (lf 8486529204579442917448) (lf 15101075609) (lf 15101075609)) (node (lf 44535120437257) (lf 828744803935240200) (lf 44535120437257) (lf 44535120437257)) (lf 16175177905) (lf 8855392004271011168284))) (node (node (node (lf 2483101701) (lf 1117009267900710964) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1035951068054077536) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724066449) (lf 8191291198819703324692) (lf 114912724066449) (lf 114912724066449)) (lf 3277079)) (node (node (lf 11879456909) (lf 1117018064128081974) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1103490770289606676) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 7453376415266868084784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1026930675532202056)) (node (node (lf 10268893321) (lf 8855355995265201438784) (lf 10268893321) (lf 10268893321)) (node (lf 5033746499) (lf 1130514568956166192) (lf 5033746499) (lf 5033746499)) (lf 16175128777) (lf 8855337958876459368472)) (node (node (lf 11476983971) (lf 8855392030659290234956) (lf 11476983971) (lf 11476983971)) (node (lf 1712329) (lf 7674638242969750470664) (lf 1712329) (lf 1712329)) (lf 2007219) (lf 810742499382820908))) (node (node (node (lf 13221666949) (lf 8855473082258443518004) (lf 13221666949) (lf 13221666949)) (node (lf 909361) (lf 136354877751398) (lf 909361) (lf 909361)) (node (lf 1794259) (lf 828753601236353050) (lf 1794259) (lf 1794259)) (lf 3162443)) (node (node (lf 10403111059) (lf 981894675969933370) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 1130496975293464602) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843423) (lf 1071967774337515594) (lf 1843423) (lf 1843423)) (lf 136354475335776)) (node (node (lf 981870491076804746) (lf 8855464081656258527296) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926090784102505085681668) (lf 1130511271360757822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 58830449360938) (lf 8855419023669752184856)) (node (node (lf 15369347237) (lf 8486484175180238897236) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 8781532959386884407304) (lf 981896882577490058) (lf 981896882577490058)) (lf 8523800679) (lf 900814490588217388))) (node (node (node (lf 1269899) (lf 7379562420672666271798) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 1103478674856214536) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023647) (lf 828759099599880230) (lf 2023647) (lf 2023647)) (lf 136349643497496)) (node (node (lf 117108525670547) (lf 1080980466318344250) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293658) (lf 1103490771363348516) (lf 34088820293658) (lf 34088820293658)) (lf 1035953273856082082) (lf 8486276976612030644248)) (node (node (lf 12819095707) (lf 918844283602698312) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 6124949611188743929864) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131957436235982) (lf 136349643423768)) (node (node (lf 1368229) (lf 1117019165652992084) (lf 1368229) (lf 1368229)) (node (lf 130306155323589) (lf 882806691430170636) (lf 130306155323589) (lf 130306155323589)) (lf 2007277) (lf 1117015864433705004)))) (node (node (node (node (lf 1335431) (lf 8486403092794760036404) (lf 1335431) (lf 1335431)) (node (lf 7181131819) (lf 1035947769519194202) (lf 7181131819) (lf 7181131819)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 1187979) (lf 8265096208204882935862) (lf 1187979) (lf 1187979)) (node (lf 101716973740181) (lf 1130500272888872972) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101141145) (lf 1071957877793341482) (lf 15101141145) (lf 15101141145)) (lf 9060565050)) (node (node (lf 12282175639) (lf 131948912394298) (lf 12282175639) (lf 12282175639)) (node (lf 12953575609) (lf 1130512369530224682) (lf 12953575609) (lf 12953575609)) (lf 16040911047) (lf 7379562404179991855128)) (node (node (lf 1008911880251736216) (lf 1026930674659786824) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 13490512069) (lf 828752500516749320) (lf 13490512069) (lf 13490512069)) (lf 141303419117745) (lf 1117012564825030684))) (node (node (node (lf 4630618117) (lf 8855419039062914973748) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1117024664016519264) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906966728) (lf 7674593214670058078230) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3326235)) (node (node (lf 14026940553) (lf 136351656525878) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1130500273559961622) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 891817192172601406) (lf 123710025195727) (lf 123710025195727)) (lf 1080973870792310856)) (node (node (lf 10268876937) (lf 8855392024062220468288) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 1130534360165761072) (lf 15235326147) (lf 15235326147)) (lf 16712081637) (lf 8265060162915189489688)) (node (node (lf 15235113123) (lf 1117012568046256204) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 909828288926007304) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 819749698637578284))) (node (node (node (lf 1237127) (lf 136351522308148) (lf 1237127) (lf 1237127)) (node (lf 516135) (lf 16644030570) (lf 516135) (lf 516135)) (node (lf 14698569875) (lf 828753601907441700) (lf 14698569875) (lf 14698569875)) (lf 3178833)) (node (node (lf 1220629) (lf 109958276907066) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 1130512368456482842) (lf 12416639129) (lf 12416639129)) (node (lf 1843409) (lf 7674728344649111994430) (lf 1843409) (lf 1843409)) (lf 136354877988966)) (node (node (lf 1946370068) (lf 1117019164310814784) (lf 1946370068) (lf 1946370068)) (node (lf 125908377182403) (lf 1103496270666399806) (lf 125908377182403) (lf 125908377182403)) (lf 15906676941) (lf 1008889886529028120)) (node (node (lf 99517413499013) (lf 981901275455766612) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 6124985642184786214924) (lf 44535388921869) (lf 44535388921869)) (lf 2023655) (lf 1117004869317263404))) (node (node (node (lf 42334217805837) (lf 8412580088802280210486) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863632) (lf 1103486371437723656) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023575) (lf 855785095410728998) (lf 2023575) (lf 2023575)) (lf 136349911965724)) (node (node (lf 99516071190661) (lf 119853881704506) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356244535) (lf 1130500274633703462) (lf 35738356244535) (lf 35738356244535)) (lf 55531914428452) (lf 7379508360984463310872)) (node (node (lf 10671595673) (lf 954873079279550536) (lf 10671595673) (lf 10671595673)) (node (lf 179227241021511) (lf 7453115184498247565320) (lf 179227241021511) (lf 179227241021511)) (lf 1974385) (lf 8855247889082935050268)) (node (node (lf 12416508041) (lf 116556689129556) (lf 12416508041) (lf 12416508041)) (node (lf 1062963875027697860) (lf 1071957875780075532) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69826908110910) (lf 136350985437228))))) (node (node (node (node (node (lf 548869) (lf 1116992775226048564) (lf 548869) (lf 548869)) (node (lf 1515685) (lf 8486511200076538052698) (lf 1515685) (lf 1515685)) (node (lf 14027448523) (lf 6493992585651732906004) (lf 14027448523) (lf 14027448523)) (lf 17248952545)) (node (node (lf 95118293082253) (lf 8412616117599299239990) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 1130512367248523272) (lf 12282405043) (lf 12282405043)) (node (lf 2040021) (lf 999900283486847014) (lf 2040021) (lf 2040021)) (lf 136351522545716)) (node (node (lf 117110136283269) (lf 1035951066443415610) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691372703) (lf 1103490771497566246) (lf 106115691372703) (lf 106115691372703)) (lf 125909316706469) (lf 8486313005409049673752)) (node (node (lf 10537345169) (lf 8855419050058031251528) (lf 10537345169) (lf 10537345169)) (node (lf 15503777987) (lf 7010429355525432049672) (lf 15503777987) (lf 15503777987)) (lf 7583957040) (lf 8043645193033766928412))) (node (node (node (lf 1335443) (lf 8265060178308352278580) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1026943867457142880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791060552) (lf 1071957876316946452) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3244301)) (node (node (lf 1695883) (lf 1117012566569861174) (lf 1695883) (lf 1695883)) (node (lf 1098977826827436180) (lf 1130525561656688652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51683154083914) (lf 882806693846089776) (lf 51683154083914) (lf 51683154083914)) (lf 136352327852096)) (node (node (lf 13745439023113) (lf 7822320312737077985344) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526449) (lf 134702523875376) (lf 12953526449) (lf 12953526449)) (lf 131407143297191) (lf 7527172385566955733016)) (node (node (lf 2617548835) (lf 1080973869248757832) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 7674593206973476683784) (lf 13490512009) (lf 13490512009)) (lf 811059) (lf 1117024659453116444))) (node (node (node (lf 10000343173) (lf 1008905279691817012) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 1035953267077333092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8855446076609772716176) (lf 882806692101259286) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3195205)) (node (node (lf 1543675923) (lf 954868679756480570) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1130514567211335702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510329936) (lf 936856486981271620) (lf 6510329936) (lf 6510329936)) (lf 136353133191244)) (node (node (lf 50031738724379) (lf 8855419045659984740416) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 138001998348358) (lf 15235375299) (lf 15235375299)) (lf 1974473) (lf 8412670144302153367576)) (node (node (lf 11611185315) (lf 1117018065604477004) (lf 11611185315) (lf 11611185315)) (node (lf 113813212455107) (lf 7305766411889671651336) (lf 113813212455107) (lf 113813212455107)) (lf 1859763) (lf 7379562415175108132908))) (node (node (node (lf 1188989885655097348) (lf 954863182198292534) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 7583834161) (lf 1103464381204840456) (lf 7583834161) (lf 7583834161)) (node (lf 14295916693) (lf 891813892295540772) (lf 14295916693) (lf 14295916693)) (lf 3285391)) (node (node (lf 83417800140907063963435012) (lf 981896874993221690) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 1130494776941264932) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 8781587032269226901566) (lf 7181475939) (lf 7181475939)) (lf 8043483061248158040088)) (node (node (lf 10537312397) (lf 136352327778368) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311429) (lf 1103496271069052996) (lf 125907840311429) (lf 125907840311429)) (lf 62129856929895) (lf 8855464059666025971736)) (node (node (lf 6912663591) (lf 1008922873220038740) (lf 6912663591) (lf 6912663591)) (node (lf 42336164282380) (lf 6272586616372495335436) (lf 42336164282380) (lf 42336164282380)) (lf 17249018041) (lf 1117009267363840044)))) (node (node (node (node (lf 1106053) (lf 8043645206227906461748) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 1026940568922259546) (lf 1450121) (lf 1450121)) (node (lf 13893198023) (lf 7674593213570546450452) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 112711552835717) (lf 1117002670965063734) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 1130525561388253192) (lf 12282388627) (lf 12282388627)) (node (lf 1843353) (lf 7305793449980110340134) (lf 1843353) (lf 1843353)) (lf 981884783653765174)) (node (node (lf 7822230218758660702340) (lf 1080989262411497530) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565935550622) (lf 1130517866820010022) (lf 105565935550622) (lf 105565935550622)) (lf 1892455) (lf 7822239225953552613400)) (node (node (lf 15100780689) (lf 1008916274808094792) (lf 15100780689) (lf 15100780689)) (node (lf 44535120453701) (lf 8191020976244990836744) (lf 44535120453701) (lf 44535120453701)) (lf 16175194289) (lf 1117004868243521564))) (node (node (node (lf 1089541) (lf 8265096207105371308084) (lf 1089541) (lf 1089541)) (node (lf 26391299309604) (lf 1035951066711900256) (lf 26391299309604) (lf 26391299309604)) (node (lf 123709085573325) (lf 7674728321559367811092) (lf 123709085573325) (lf 123709085573325)) (lf 3162391)) (node (node (lf 927828394321723526) (lf 1117015865104793654) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957911) (lf 134702523645972) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868826) (lf 7674701315354766327856) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 981894678989979720)) (node (node (lf 10268893321) (lf 1117002671636152384) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 1103489672657010736) (lf 1597507) (lf 1597507)) (lf 16711999717) (lf 8412616101106624823320)) (node (node (lf 11476967587) (lf 1080973870188331080) (lf 11476967587) (lf 11476967587)) (node (lf 1646789) (lf 7231916385199915925512) (lf 1646789) (lf 1646789)) (lf 2056437) (lf 8486313016404165951532))) (node (node (node (lf 11074117765) (lf 8855464075059188760628) (lf 11074117765) (lf 11074117765)) (node (lf 401451) (lf 1117024664284954724) (lf 401451) (lf 401451)) (node (lf 14698586323) (lf 7674728322658879438870) (lf 14698586323) (lf 14698586323)) (lf 3227975)) (node (node (lf 10403094675) (lf 105560230330426) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1130534358420930582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794704) (lf 999907981276201030) (lf 794704) (lf 794704)) (lf 136353670062164)) (node (node (lf 711654513434574986) (lf 8486511185782886891584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 138003608961118) (lf 55530505183301) (lf 55530505183301)) (lf 60480320979018) (lf 954846692342661144)) (node (node (lf 125906229436579) (lf 1080976069211586636) (lf 125906229436579) (lf 125906229436579)) (node (lf 8043708269824413548682) (lf 7453367386077380771848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007269) (lf 7527172396562072010796))) (node (node (node (lf 9731907717) (lf 100062672142390) (lf 9731907717) (lf 9731907717)) (node (lf 11879686289) (lf 1103473177297993736) (lf 11879686289) (lf 11879686289)) (node (lf 1728711) (lf 6494019617145101828134) (lf 1728711) (lf 1728711)) (lf 900803497418096664)) (node (node (lf 99516071190675) (lf 112158642372666) (lf 99516071190675) (lf 99516071190675)) (node (lf 9150449853405433594008) (lf 134702523777060) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15369789603) (lf 1116978479695626264)) (node (node (lf 1564831) (lf 918844282260521032) (lf 1564831) (lf 1564831)) (node (lf 8412634141899923931268) (lf 1130525565549002822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324327) (lf 1080947480969691160)) (node (node (lf 11879637157) (lf 1026937271729553492) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871749) (lf 828759097855049740) (lf 130305886871749) (lf 130305886871749)) (lf 2056429) (lf 1117012565898772524)))) (node (node (node (node (lf 1597573) (lf 1116998272784269364) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 1035947768177016922) (lf 3959791659) (lf 3959791659)) (node (lf 16040714439) (lf 828759098391920660) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 1117004869988352054) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557179412) (lf 1130494775330652172) (lf 3557179412) (lf 3557179412)) (node (lf 15101239497) (lf 828759099868315690) (lf 15101239497) (lf 15101239497)) (lf 136351656796214)) (node (node (lf 152833727062034) (lf 1080990361923141690) (lf 152833727062034) (lf 152833727062034)) (node (lf 532542) (lf 1130500274902138922) (lf 532542) (lf 532542)) (lf 531485236082262054) (lf 954846689523875864)) (node (node (lf 15101075601) (lf 1026930673317609544) (lf 15101075601) (lf 15101075601)) (node (lf 43985364631620) (lf 7231799291609604079624) (lf 43985364631620) (lf 43985364631620)) (lf 132507057660081) (lf 1117009266290098204))) (node (node (node (lf 4630585349) (lf 954862085505450036) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1080987063388291168) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 828752501456273430) (lf 132506252353741) (lf 132506252353741)) (lf 3326231)) (node (node (lf 14026940557) (lf 1026920779055136822) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1130494776001740822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7674737344151785357360) (lf 1826911) (lf 1826911)) (lf 1035937874518523976)) (node (node (lf 12416393367) (lf 1117004870659440704) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 1103496269726875696) (lf 13356277955) (lf 13356277955)) (lf 1974503) (lf 1117002668951797784)) (node (node (lf 12013854883) (lf 1117009269511323724) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 855785093397463048) (lf 14027399305) (lf 14027399305)) (lf 2056439) (lf 7379517379178834346028))) (node (node (node (lf 13221798021) (lf 1117019163505508404) (lf 13221798021) (lf 13221798021)) (node (lf 352295) (lf 1117024664419172454) (lf 352295) (lf 352295)) (node (lf 1728707) (lf 6494019610548032061466) (lf 1728707) (lf 1728707)) (lf 3195211)) (node (node (lf 12013723795) (lf 1008916274136809530) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 1130500273828397082) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321425) (lf 999913478834339920) (lf 15101321425) (lf 15101321425)) (lf 1080989263955099748)) (node (node (lf 981871590588432522) (lf 1117018064799170624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342723) (lf 1103490773108179006) (lf 112713432342723) (lf 112713432342723)) (lf 16175177957) (lf 1117012564556595224)) (node (node (lf 12148056197) (lf 981901274113589332) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 8191246156226359771144) (lf 981897982089117834) (lf 981897982089117834)) (lf 8523800631) (lf 8855337969871575646252))) (node (node (node (lf 1400971) (lf 7527136373262611120182) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 1130500272620437512) (lf 12953460881) (lf 12953460881)) (node (lf 1826967) (lf 7231916401692590342182) (lf 1826967) (lf 1826967)) (lf 136349643530264)) (node (node (lf 117110136283283) (lf 136353669611578) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820228122) (lf 1130525563267301412) (lf 34088820228122) (lf 34088820228122)) (lf 1876069) (lf 8855211858086892765208)) (node (node (lf 14966579355) (lf 8043735289215570313288) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 6493884492663606050824) (lf 1630279) (lf 1630279)) (lf 16108085454) (lf 1116987276057215004)) (node (node (lf 12416589991) (lf 1035944470984310868) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 891813890684928012) (lf 114912724033677) (lf 114912724033677)) (lf 140754267570412) (lf 8855464070661142249516)))) (node (node (node (node (lf 1597575) (lf 900818888634728500) (lf 1597575) (lf 1597575)) (node (lf 11544125578) (lf 136354072445018) (lf 11544125578) (lf 11544125578)) (node (lf 53331750395977) (lf 855785094202769428) (lf 53331750395977) (lf 53331750395977)) (lf 3293449)) (node (node (lf 1187975) (lf 8486457137089800208438) (lf 1187975) (lf 1187975)) (node (lf 99517816152213) (lf 138001058463756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867118911640) (lf 7231979454286396899370) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9329000506)) (node (node (lf 12282159251) (lf 16643866682) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744825) (lf 1130514568553513002) (lf 141300197744825) (lf 141300197744825)) (lf 16040911015) (lf 8265006119719660945432)) (node (node (lf 1008911880251736208) (lf 1035937872572366920) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14027399367) (lf 828753600028393480) (lf 14027399367) (lf 14027399367)) (lf 9445818464107209818288) (lf 1117015863359963164))) (node (node (node (lf 2483200005) (lf 1117012566435643444) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1080987064327864416) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 828755799991205910) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3309861)) (node (node (lf 1450129) (lf 100064014712886) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 134702523662358) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070927) (lf 936853188446388286) (lf 14967070927) (lf 14967070927)) (lf 136352864723016)) (node (node (lf 12416393365) (lf 1117009268706017344) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 134702926594110) (lf 13624729795) (lf 13624729795)) (lf 1974501) (lf 8412634115505134338072)) (node (node (lf 1351717) (lf 981896877409255500) (lf 1351717) (lf 1351717)) (node (lf 1486237360156401730) (lf 936849886690279432) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 2056419) (lf 900814488306401324))) (node (node (node (lf 1368199) (lf 1117024661063729204) (lf 1368199) (lf 1368199)) (node (lf 909351) (lf 136355549003888) (lf 909351) (lf 909351)) (node (lf 1744981) (lf 828755800930730020) (lf 1744981) (lf 1744981)) (lf 3211601)) (node (node (lf 29139004497941) (lf 1080973869248479290) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 1130514567479771162) (lf 12953526453) (lf 12953526453)) (node (lf 2105569) (lf 8781532989073698357310) (lf 2105569) (lf 2105569)) (lf 16644137066)) (node (node (lf 15944663597068) (lf 1035933475868033088) (lf 15944663597068) (lf 15944663597068)) (node (lf 125907840344261) (lf 1130517868430622782) (lf 125907840344261) (lf 125907840344261)) (lf 15906676909) (lf 8855446045267516456984)) (node (node (lf 125906229502117) (lf 8412724220483030745172) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 6493920523659648335884) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943) (lf 8265096202707324796972))) (node (node (node (lf 1206988891270258692) (lf 8486367065097252634678) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466419) (lf 1130507969201946632) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 882806693175001126) (lf 14161600663) (lf 14161600663)) (lf 94567328596012)) (node (node (lf 117108257235077) (lf 1080983764853276730) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 134702523793446) (lf 69823350956091) (lf 69823350956091)) (lf 6778552356) (lf 7527082313574408159256)) (node (node (lf 12953313437) (lf 8855392028460266979400) (lf 12953313437) (lf 12953313437)) (node (lf 179227241013314) (lf 7674476113383164837896) (lf 179227241013314) (lf 179227241013314)) (lf 62129856716849) (lf 1116991674103791644)) (node (node (lf 1515687) (lf 1117024663211212884) (lf 1515687) (lf 1515687)) (node (lf 936861435992506508) (lf 7674701295563557027852) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826907979838) (lf 94566456573996))))) (node (node (node (node (node (lf 548883) (lf 981883680853540916) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 8855446081551400173658) (lf 1351817) (lf 1351817)) (node (lf 14027448519) (lf 7453223277486374420500) (lf 14027448519) (lf 14027448519)) (lf 17248952513)) (node (node (lf 112710479126669) (lf 8486403093894271664182) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 1130514566271811592) (lf 12148170915) (lf 12148170915)) (node (lf 1745049) (lf 1071957877524906022) (lf 1745049) (lf 1745049)) (lf 136351522578484)) (node (node (lf 6641530511650192507012) (lf 123152416636986) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565935550622) (lf 1130512369261789222) (lf 105565935550622) (lf 105565935550622)) (lf 15906676933) (lf 8855247886883911794712)) (node (node (lf 12953297049) (lf 1117012567777820744) (lf 12953297049) (lf 12953297049)) (node (lf 15503843527) (lf 7231790284410349322248) (lf 15503843527) (lf 15503843527)) (lf 16175194349) (lf 1116998271173656604))) (node (node (node (lf 1597587) (lf 8855355988668131672116) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8855464099248444571744) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271052884082760) (lf 7231979442191768993812) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 3260685)) (node (node (lf 1302663) (lf 981884782781349942) (lf 1302663) (lf 1302663)) (node (lf 1098979476296204436) (lf 1130496974890811412) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51683154083866) (lf 891813893100847152) (lf 51683154083866) (lf 51683154083866)) (lf 918844284475113544)) (node (node (lf 1677885448) (lf 8412616123096857378880) (lf 1677885448) (lf 1677885448)) (node (lf 17248559289) (lf 138001058758704) (lf 17248559289) (lf 17248559289)) (lf 135805189808295) (lf 7822320290746845429784)) (node (node (lf 2885984291) (lf 136352864485448) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 6494019600652427411464) (lf 14027399365) (lf 14027399365)) (lf 679987) (lf 136349911859228))) (node (node (node (lf 11074084997) (lf 8855446060660679245876) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 1080989262411546724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 891813891356016662) (lf 1728595) (lf 1728595)) (lf 3342661)) (node (node (lf 1812111379) (lf 981890277923356730) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1103496267982045206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794718) (lf 1071964475802632260) (lf 794718) (lf 794718)) (lf 1008922873824018516)) (node (node (lf 1270064574820999186) (lf 1117012567240949824) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8338874188302428700867) (lf 138002266783818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2040009) (lf 8486457120597125791768)) (node (node (lf 12148056227) (lf 1117019165116121164) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 7674701293364533772296) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 864785693569187884))) (node (node (node (lf 145140366778372) (lf 981884780365168694) (lf 145140366778372) (lf 145140366778372)) (node (lf 62126769446957) (lf 1130485978969063432) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295802005) (lf 936849888569327652) (lf 14295802005) (lf 14295802005)) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 1035940071326974010) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 1130496975964553252) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 8191246189211708604484) (lf 7181492323) (lf 7181492323)) (lf 8264843990133075312664)) (node (node (lf 86321998758028) (lf 8265060189303468556360) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182341) (lf 1103512763743715396) (lf 125908377182341) (lf 125908377182341)) (lf 69826572574827) (lf 1117018062114816024)) (node (node (lf 12282290339) (lf 8486529211176512684116) (lf 12282290339) (lf 12282290339)) (node (lf 43985633050636) (lf 828752500785184780) (lf 43985633050636) (lf 43985633050636)) (lf 2039993) (lf 954857687458938924)))) (node (node (node (node (lf 1138821) (lf 8265006135112823734324) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 8855464095949909688410) (lf 1515657) (lf 1515657)) (node (lf 14966972619) (lf 6494019607249497178132) (lf 14966972619) (lf 14966972619)) (lf 3195139)) (node (node (lf 112711552966797) (lf 900819989488533558) (lf 112711552966797) (lf 112711552966797)) (node (lf 819754100241744018) (lf 1130534357481406472) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040009) (lf 7674728331454972461094) (lf 2040009) (lf 2040009)) (lf 1008906381149601846)) (node (node (lf 7822230220957683957892) (lf 136354743484474) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819284126) (lf 1130525563401519142) (lf 12819284126) (lf 12819284126)) (lf 65428391780423) (lf 8412535036313332006936)) (node (node (lf 15101075613) (lf 1117015866312753224) (lf 15101075613) (lf 15101075613)) (node (lf 40136939708425) (lf 6124994647185017716744) (lf 40136939708425) (lf 40136939708425)) (lf 132507191877809) (lf 8043735265026314502172))) (node (node (node (lf 872488965) (lf 8486457135990288580660) (lf 872488965) (lf 872488965)) (node (lf 26391299309580) (lf 8855473106447699329120) (lf 26391299309580) (lf 26391299309580)) (node (lf 132505178595533) (lf 8191237155624174780436) (lf 132505178595533) (lf 132505178595533)) (lf 3211543)) (node (node (lf 9731940489) (lf 1026920777712959542) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 1130507970007253012) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331803290) (lf 7305793455477668479024) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1008916276754251848)) (node (node (lf 12416393367) (lf 900825487046672448) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1103490772168654896) (lf 4765294659) (lf 4765294659)) (lf 1892581) (lf 8486403077401597247512)) (node (node (lf 12013838499) (lf 136352864649288) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 7305703361494888349704) (lf 13490495625) (lf 13490495625)) (lf 2007267) (lf 8855247897879028072492))) (node (node (node (lf 13221601413) (lf 1117018063993864244) (lf 13221601413) (lf 13221601413)) (node (lf 401447) (lf 1080989263351119972) (lf 401447) (lf 401447)) (node (lf 14295916739) (lf 6272631660065350516762) (lf 14295916739) (lf 14295916739)) (lf 3260743)) (node (node (lf 12013707411) (lf 136352327270458) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 1130493676758532122) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321425) (lf 1071965575314260038) (lf 15101321425) (lf 15101321425)) (lf 136354072715354)) (node (node (lf 8043492070650799079562) (lf 1117015865775882304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 134706147819630) (lf 55531042054213) (lf 55531042054213)) (lf 60480320978986) (lf 8412697165899917639704)) (node (node (lf 12148121765) (lf 136353133084748) (lf 12148121765) (lf 12148121765)) (node (lf 927853687049044106) (lf 7674728314962298044424) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007253) (lf 7822320301741961707564))) (node (node (node (lf 7379382255801213173892) (lf 1080963973643714614) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174686381) (lf 1130494775062216712) (lf 16174686381) (lf 16174686381)) (node (lf 1728663) (lf 828755801064947750) (lf 1728663) (lf 1728663)) (lf 1008889888475185176)) (node (node (lf 117108257235091) (lf 1008922871206674490) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 138001058660388) (lf 34638576050203) (lf 34638576050203)) (lf 15504007363) (lf 702645113209454616)) (node (node (lf 1826975) (lf 8855355999663247949896) (lf 1826975) (lf 1826975)) (node (lf 8412670170696942895236) (lf 1130534361910591562) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449960551) (lf 136349643259928)) (node (node (lf 12416508069) (lf 1035944469642133588) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 8781442889593360089100) (lf 112713566560397) (lf 112713566560397)) (lf 2105589) (lf 8412724198492798189612)))) (node (node (node (node (lf 1138823) (lf 7527172400960118521908) (lf 1138823) (lf 1138823)) (node (lf 7181017131) (lf 8855473103149164445786) (lf 7181017131) (lf 7181017131)) (node (lf 16040845519) (lf 7305703368091958116372) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 7527046286980976582794) (lf 918834387998048310) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140413874196) (lf 1130496974353940492) (lf 29140413874196) (lf 29140413874196)) (node (lf 16711950549) (lf 855785095679164458) (lf 16711950549) (lf 16711950549)) (lf 109960491499578)) (node (node (lf 1252030384833749010) (lf 136354877718586) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 532528) (lf 138001058709546) (lf 532528) (lf 532528)) (lf 15504007367) (lf 1026904284635545624)) (node (node (lf 864778000343957648) (lf 8855464086054305038408) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 114912455614661) (lf 7674521149379438624776) (lf 114912455614661) (lf 114912455614661)) (lf 17248952529) (lf 954848891365916700))) (node (node (node (lf 1409392645) (lf 8412697181293080428596) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 136354475098208) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178579089) (lf 828753600967917590) (lf 132505178579089) (lf 132505178579089)) (lf 3195163)) (node (node (lf 1187977) (lf 1117019163639726134) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 1130496975025029142) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 7674755358550294872112) (lf 69825498701915) (lf 69825498701915)) (lf 1035937874786959432)) (node (node (lf 10268876937) (lf 8265096213702441074752) (lf 10268876937) (lf 10268876937)) (node (lf 13624713411) (lf 1130517867491098672) (lf 13624713411) (lf 13624713411)) (lf 2040039) (lf 900803496814116888)) (node (node (lf 15235080355) (lf 8265123241897275113548) (lf 15235080355) (lf 15235080355)) (node (lf 1646729) (lf 882806691161735176) (lf 1646729) (lf 1646729)) (lf 2023651) (lf 819749697295401004))) (node (node (node (lf 7231862348606289805445) (lf 1035926878798266420) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 516139) (lf 136354877915238) (lf 516139) (lf 516139)) (node (lf 1728659) (lf 891813891624452122) (lf 1728659) (lf 1728659)) (lf 3244363)) (node (node (lf 12013756563) (lf 1026930672914726970) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 138001058578458) (lf 12953526455) (lf 12953526455)) (node (lf 17248821471) (lf 1071971072872398928) (lf 17248821471) (lf 17248821471)) (lf 136354743771236)) (node (node (lf 1286173) (lf 1026926276613275712) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1130512370872401982) (lf 117111747289283) (lf 117111747289283)) (lf 16175177933) (lf 981868290106933272)) (node (node (lf 15369412773) (lf 8855419056655101018196) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 7674755336560062316552) (lf 1679437) (lf 1679437)) (lf 2040055) (lf 1117002670293975084))) (node (node (node (lf 1663115) (lf 7822284278442500816950) (lf 1663115) (lf 1663115)) (node (lf 16174817457) (lf 134702523547656) (lf 16174817457) (lf 16174817457)) (node (lf 2023623) (lf 7453277330577507614758) (lf 2023623) (lf 2023623)) (lf 819740903416971292)) (node (node (lf 99516339658901) (lf 116556688949306) (lf 99516339658901) (lf 99516339658901)) (node (lf 32438948806682) (lf 1130496976098770982) (lf 32438948806682) (lf 32438948806682)) (lf 6778798148) (lf 1116987275788779544)) (node (node (lf 12819095703) (lf 8412670170690432434248) (lf 12819095703) (lf 12819095703)) (node (lf 179225227747394) (lf 828739306377019400) (lf 179225227747394) (lf 179225227747394)) (lf 131957436235982) (lf 8043591149838238384156)) (node (node (lf 11879637129) (lf 1080980466318524500) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323533) (lf 909828289194442764) (lf 130306155323533) (lf 130306155323533)) (lf 69826438225983) (lf 1117018063456993324)))) (node (node (node (node (lf 1204363) (lf 8855337974269622157364) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 1117024663613866074) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843418185) (lf 882806691967041556) (lf 62127843418185) (lf 62127843418185)) (lf 3326217)) (node (node (lf 1302673) (lf 1117009268034928694) (lf 1302673) (lf 1302673)) (node (lf 101716973625493) (lf 1130507969470382092) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 7674701312056231444522) (lf 1794139) (lf 1794139)) (lf 131950724382778)) (node (node (lf 12282224791) (lf 8456585274) (lf 12282224791) (lf 12282224791)) (node (lf 12953575601) (lf 1130517867088445482) (lf 12953575601) (lf 12953575601)) (lf 16577781959) (lf 8486367048604578218008)) (node (node (lf 1008911880251703440) (lf 8855473093253559795784) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 114912455614601) (lf 7231871349203642138632) (lf 114912455614601) (lf 114912455614601)) (lf 974947) (lf 1117018062383251484))) (node (node (node (lf 4630683653) (lf 981883683269722164) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 136354475262048) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855378520966094717072) (lf 7305703369191469744150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3244337)) (node (node (lf 1712273) (lf 1117024661197946934) (lf 1712273) (lf 1712273)) (node (lf 135802505322647) (lf 138001058545686) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070879) (lf 1071961177267748926) (lf 14967070879) (lf 14967070879)) (lf 109960223506504)) (node (node (lf 1253513) (lf 954868682575216704) (lf 1253513) (lf 1253513)) (node (lf 14161600707) (lf 138001461477438) (lf 14161600707) (lf 14161600707)) (lf 2040037) (lf 8855355973274968883224)) (node (node (lf 29140078338083) (lf 1117015866581188684) (lf 29140078338083) (lf 29140078338083)) (node (lf 1486246156249423938) (lf 999900281473581064) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 2056403) (lf 981879282807029804))) (node (node (node (lf 1630343) (lf 136351522471988) (lf 1630343) (lf 1630343)) (node (lf 909375) (lf 1130480481410842632) (lf 909375) (lf 909375)) (node (lf 5704925252) (lf 828759099465662500) (lf 5704925252) (lf 5704925252)) (lf 3244369)) (node (node (lf 46731190542357) (lf 136352864206906) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 1130517866014703642) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248821457) (lf 7674737351848366751806) (lf 17248821457) (lf 17248821457)) (lf 136355549077616)) (node (node (lf 10537361557) (lf 136352327614528) (lf 10537361557) (lf 10537361557)) (node (lf 125908377215173) (lf 1130525565012131902) (lf 125908377215173) (lf 125908377215173)) (lf 15906480301) (lf 1117015863091527704)) (node (node (lf 125905692565637) (lf 8486511196778003169364) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 828743704692031500) (lf 44535388872717) (lf 44535388872717)) (lf 2023607) (lf 8412670155297269645356))) (node (node (node (lf 1207006483456303108) (lf 864791191127326774) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 3691421747) (lf 1103489669972656136) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568218308758) (lf 891813892429758502) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 94567328989228)) (node (node (lf 99516339626117) (lf 136354072313914) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956087) (lf 138001058676774) (lf 69823350956087) (lf 69823350956087)) (lf 15906676963) (lf 7822230218754297856024)) (node (node (lf 15100797085) (lf 1117009269242888264) (lf 15100797085) (lf 15100797085)) (node (lf 13490512067) (lf 6124985639985762959368) (lf 13490512067) (lf 13490512067)) (lf 7584202832) (lf 810733703289798684)) (node (node (lf 1368201) (lf 1080980467258097748) (lf 1368201) (lf 1368201)) (node (lf 1062963875027697804) (lf 8781505939988143390732) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 69826371108926) (lf 1117024660526858284))))) (node (node (node (node (node (lf 548899) (lf 136351521914932) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 1117015867520712794) (lf 12416589961) (lf 12416589961)) (node (lf 14966989007) (lf 828753600833699860) (lf 14966989007) (lf 14966989007)) (lf 17248821441)) (node (node (lf 95118293049477) (lf 900819988146356278) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 1103496267042521096) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 7231979452087373643814) (lf 1843401) (lf 1843401)) (lf 900819990092513334)) (node (node (lf 7822122132367603810436) (lf 1080987063388209210) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12886466742) (lf 1130514568285077542) (lf 12886466742) (lf 12886466742)) (lf 15369543845) (lf 1116991673835356184)) (node (node (lf 15100780697) (lf 981894678385999944) (lf 15100780697) (lf 15100780697)) (node (lf 8486430125394151096454) (lf 7305577260705321746440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248952559) (lf 1117002669220233244))) (node (node (node (lf 1597603) (lf 1117004869854134324) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1117018066946654304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890756680) (lf 7674701299961603538964) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3326221)) (node (node (lf 1695879) (lf 8412724203990356328502) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1103478675661520916) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 936849889374634032) (lf 122610245001371) (lf 122610245001371)) (lf 954873081225707592)) (node (node (lf 10268893333) (lf 900825485704495168) (lf 10268893333) (lf 10268893333)) (node (lf 17248559281) (lf 1103486374122078256) (lf 17248559281) (lf 17248559281)) (lf 9076870067985174806694) (lf 8043681219631762702360)) (node (node (lf 3422855203) (lf 109959619362888) (lf 3422855203) (lf 3422855203)) (node (lf 14027399365) (lf 828755799051681800) (lf 14027399365) (lf 14027399365)) (lf 64877763379250) (lf 7379508371979579588652))) (node (node (node (lf 13221568645) (lf 1117015864970575924) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 136354743533668) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 936849887629803542) (lf 6107603027) (lf 6107603027)) (lf 3162439)) (node (node (lf 1812127763) (lf 1026926274868150330) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1130517865746268182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510329936) (lf 909835988728627270) (lf 6510329936) (lf 6510329936)) (lf 1080980467862077524)) (node (node (lf 120407194837147) (lf 981890280339488832) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 134704134553680) (lf 1613893) (lf 1613893)) (lf 1117024664420122824) (lf 8855392002071987912728)) (node (node (lf 15369281699) (lf 136353132920908) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 8781505937789120135176) (lf 120410282221763) (lf 120410282221763)) (lf 9224480056518695862450) (lf 8855301941074556616748))) (node (node (node (lf 1188989885655097348) (lf 1026920777309962294) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1369155863667154988) (lf 1130488177992351752) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1098995421161226388) (lf 1071957877390688292) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 112157300195386) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711688377) (lf 1103478676735262756) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8191291225207982391364) (lf 15504023779) (lf 15504023779)) (lf 8486204919017992585240)) (node (node (lf 1302683) (lf 8412634141893413404744) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 1130514570432561222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 69826572574823) (lf 1026904286380720152)) (node (node (lf 15503646887) (lf 8855464092651374805076) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 828753600296828940) (lf 114912724082885) (lf 114912724082885)) (lf 2056411) (lf 8265123224305089069100)))) (node (node (node (node (lf 1204357) (lf 864790091615698996) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 1117018066544001114) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 828755799856988180) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 7822338321638029361206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 1130485979237498892) (lf 1482805) (lf 1482805)) (node (lf 1646745) (lf 7674737338654227218470) (lf 1646745) (lf 1646745)) (lf 1080963975187660854)) (node (node (lf 7822230220957885309060) (lf 125352782102586) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581121) (lf 1103512761730449446) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 1116992773347000344)) (node (node (lf 12953264273) (lf 1008916276150272072) (lf 12953264273) (lf 12953264273)) (node (lf 44535120453641) (lf 6493929528659879837704) (lf 44535120453641) (lf 44535120453641)) (lf 16175177937) (lf 8486457122796149047324))) (node (node (node (lf 1409359877) (lf 8855392017465150701620) (lf 1409359877) (lf 1409359877)) (node (lf 24741830492172) (lf 1117019166458298464) (lf 24741830492172) (lf 24741830492172)) (node (lf 132505178579145) (lf 7674737328758622568468) (lf 132505178579145) (lf 132505178579145)) (lf 3227927)) (node (node (lf 1187981) (lf 8855464076158700388406) (lf 1187981) (lf 1187981)) (node (lf 105015777091735) (lf 1103489670777962516) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 7674728336952530599984) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1026930675263766600)) (node (node (lf 1253527) (lf 7822338327135587500096) (lf 1253527) (lf 1253527)) (node (lf 5033730115) (lf 1130512369932877872) (lf 5033730115) (lf 5033730115)) (lf 16712081639) (lf 900803495471939608)) (node (node (lf 15235063971) (lf 8486457149184428113996) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 7453277314084833198088) (lf 13490495625) (lf 13490495625)) (lf 2007251) (lf 1116991675177533484))) (node (node (node (lf 11074183301) (lf 1026919679543509044) (lf 11074183301) (lf 11074183301)) (node (lf 516145) (lf 136354743697508) (lf 516145) (lf 516145)) (node (lf 14295916691) (lf 6493992588950267789338) (lf 14295916691) (lf 14295916691)) (lf 3342663)) (node (node (lf 14161191059) (lf 918844280247222330) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 1130494776270176282) (lf 12416639157) (lf 12416639157)) (node (lf 17248821471) (lf 936859785516154954) (lf 17248821471) (lf 17248821471)) (lf 1026943869403299936)) (node (node (lf 981871590655615114) (lf 1026926275271098432) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042086981) (lf 138004682702958) (lf 55531042086981) (lf 55531042086981)) (lf 60480320782378) (lf 8486484142194890063896)) (node (node (lf 11611185285) (lf 8412697198885266473044) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 8191237149027105013768) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007221) (lf 8486403088396713525292))) (node (node (node (lf 1155211) (lf 136351656132662) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 1130496974085505032) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827015) (lf 8781415882289246978086) (lf 1827015) (lf 1827015)) (lf 1080947482513244184)) (node (node (lf 99516339626131) (lf 1026937269984591930) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088820293674) (lf 1103489671851704356) (lf 34088820293674) (lf 34088820293674)) (lf 15504007331) (lf 8264916047727113371672)) (node (node (lf 10671579287) (lf 1117004871196311624) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1130525566220091472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16108085478) (lf 1117024659184680984)) (node (node (lf 11208532105) (lf 8855473099850629562452) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 855785093665898508) (lf 130305886871693) (lf 130305886871693)) (lf 2105581) (lf 8855446056262632734764)))) (node (node (node (node (lf 1204359) (lf 8412616116499787612212) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1117019166055645274) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 7453277320681902964756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 8043735279319965663286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557064724) (lf 1103478675124649996) (lf 3557064724) (lf 3557064724)) (node (lf 15101239449) (lf 936849888971980842) (lf 15101239449) (lf 15101239449)) (lf 123154631229498)) (node (node (lf 152835740327954) (lf 126452293746746) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691389105) (lf 1130507971483648042) (lf 106115691389105) (lf 106115691389105)) (lf 15504007335) (lf 136349642866712)) (node (node (lf 1008893188419813520) (lf 1117018065336041544) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13490512069) (lf 828747002958528520) (lf 13490512069) (lf 13490512069)) (lf 16174948529) (lf 8265123215508996046876))) (node (node (node (lf 2483134469) (lf 8486484157588052852788) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 123153758896224) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 7305658333195195957270) (lf 132506252353681) (lf 132506252353681)) (lf 3277083)) (node (node (lf 11879456905) (lf 1035927978309894198) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 1103478675795738646) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321435) (lf 882809992917844030) (lf 15101321435) (lf 15101321435)) (lf 109960223342664)) (node (node (lf 1253525) (lf 8486457142587358347328) (lf 1253525) (lf 1253525)) (node (lf 14161584323) (lf 1130525564072607792) (lf 14161584323) (lf 14161584323)) (lf 1892553) (lf 7822338305145354944536)) (node (node (lf 12013887651) (lf 8855419052257054507084) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 891813890416492552) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 1116992774689177644))) (node (node (node (lf 1122439) (lf 1080962874132480052) (lf 1122439) (lf 1122439)) (node (lf 909355) (lf 136355548889194) (lf 909355) (lf 909355)) (node (lf 14698569923) (lf 936849887898239002) (lf 14698569923) (lf 14698569923)) (lf 3342667)) (node (node (lf 14161240211) (lf 1035937872303685690) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 1130507970409906202) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821457) (lf 7305793463174249873470) (lf 17248821457) (lf 17248821457)) (lf 136354743804004)) (node (node (lf 15944730714125) (lf 8855473088855513284672) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 1130514569895690302) (lf 125907840311491) (lf 125907840311491)) (lf 16175177901) (lf 8486511163792654336024)) (node (node (lf 15369281669) (lf 1117012568583127124) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 8191291192222633558024) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743) (lf 900814491930394668))) (node (node (node (lf 1155085) (lf 8043645207327418089526) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 138001058430984) (lf 132504104607889) (lf 132504104607889)) (node (lf 1630359) (lf 8781442903887011250214) (lf 1630359) (lf 1630359)) (lf 136349911932956)) (node (node (lf 117108525703317) (lf 1026940568519524410) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564735) (lf 1103478676869480486) (lf 1564735) (lf 1564735)) (lf 6778798116) (lf 774702707247513624)) (node (node (lf 14966841503) (lf 8486457146985404858440) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558448218178) (lf 7231754255613330292744) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 16040902862) (lf 8486313007608072929308)) (node (node (lf 1450151) (lf 136353669791828) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 936849886958714892) (lf 130305886822541) (lf 130305886822541)) (lf 69826908110942) (lf 1117019162968637484)))) (node (node (node (node (lf 1335435) (lf 1117002670830846004) (lf 1335435) (lf 1335435)) (node (lf 11476942986) (lf 136354072608858) (lf 11476942986) (lf 11476942986)) (node (lf 62128917192781) (lf 891813891221798932) (lf 62128917192781) (lf 62128917192781)) (lf 3178765)) (node (node (lf 1695889) (lf 954863185017077814) (lf 1695889) (lf 1695889)) (node (lf 1098979476296319140) (lf 1103490769752735756) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909840411) (lf 8781505956480817807402) (lf 52232909840411) (lf 52232909840411)) (lf 16644137018)) (node (node (lf 6715326495144419672198) (lf 136355548889146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 141300197744817) (lf 1130525563669954602) (lf 141300197744817) (lf 141300197744817)) (lf 15503777959) (lf 8855301930079440338968)) (node (node (lf 1008911880117485712) (lf 1117019164847685704) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1646791) (lf 7305658325498614562824) (lf 1646791) (lf 1646791)) (lf 974899) (lf 1117019161894895644))) (node (node (node (lf 4630814725) (lf 8412724202890844700724) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1035953265735155812) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906966672) (lf 7674638250666331865110) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3309873)) (node (node (lf 14027202705) (lf 136351656689718) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 1130507970141470742) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 891820490707484740) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1080976069815566412)) (node (node (lf 1515673) (lf 8265123235300205346880) (lf 1515673) (lf 1515673)) (node (lf 15235342531) (lf 134703329247300) (lf 15235342531) (lf 15235342531)) (lf 1876169) (lf 1117004867975086104)) (node (node (lf 55528894341157) (lf 1008918475173527628) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246157188956235) (lf 1071957875511640072) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 2056371) (lf 94565114003500))) (node (node (node (lf 1122313) (lf 900819985864540214) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1103463281693196296) (lf 1450033) (lf 1450033)) (node (lf 5704925204) (lf 855785095276511268) (lf 5704925204) (lf 5704925204)) (lf 3342673)) (node (node (lf 46732801155093) (lf 109959619084346) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184565) (lf 1130534358689366042) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859683) (lf 8781541996272953114686) (lf 1859683) (lf 1859683)) (lf 136355549110384)) (node (node (lf 10537361549) (lf 105561572851776) (lf 10537361549) (lf 10537361549)) (node (lf 125908377247941) (lf 1130534361105285182) (lf 125908377247941) (lf 125908377247941)) (lf 1080994217999302828) (lf 1008889887871205400)) (node (node (lf 125906229436549) (lf 8855446078252865290324) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633099844) (lf 828744804203675660) (lf 43985633099844) (lf 43985633099844)) (lf 2040055) (lf 8486457131592242069548))) (node (node (node (lf 1207006484530044932) (lf 1116998272918487094) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3959857203) (lf 1130511267736879112) (lf 3959857203) (lf 3959857203)) (node (lf 1843413) (lf 909828290939273254) (lf 1843413) (lf 1843413)) (lf 136350985674796)) (node (node (lf 117108525670533) (lf 119855223881786) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523358271) (lf 1130507971215212582) (lf 8523358271) (lf 8523358271)) (lf 15369789637) (lf 8043591147639215128600)) (node (node (lf 12953313433) (lf 954873080621727816) (lf 12953313433) (lf 12953313433)) (node (lf 127007083520195) (lf 6493920521460625080328) (lf 127007083520195) (lf 127007083520195)) (lf 7584202800) (lf 1116992773615435804)) (node (node (lf 1450149) (lf 136353669955668) (lf 1450149) (lf 1450149)) (node (lf 1062962225558880396) (lf 7674521155976508391444) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249018097) (lf 136350985601068))))))
set_option maxRecDepth 524288 in
private def p25443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x203e34c88ca8d371a6c3df467d8bd601cc03782450cf918be1098ad30b56093c56b45ab8426053c2d58ad30c5e0934567462f9b8a36040378d8b0c5d1ed60f682428b5716fc2d980711ab216ac0b88d6d1ade008c163821f0c5e2c92130c31715a9084e0a78d79042616fc2d9826115ae1ed413486990412375a400c20905851ed61308ad7042616fc2d987fb05f60c043e287b505aa375a34dc7fb06021ed234cc69905f20c044af469991760bec43e42618412356410985bf0b660b1413082690ff61a643da42618b7e16cc162821304c221f44af869986022cf2130c5bf0b660b141098b3d05f60be445d42138b7e16cc48e87bf04d2232c6bc8a9b1ab208241628ddc829f053c6bc8260829f0984109814f15350bce17e886a829f24742df85b31ab20824162886b029e376c465414f8d321a6c2f388f9123a17ac13a827302ce24640a78d850156063448284b51696101c20683fd1692107c4734261842624742df85b3101e2b346ac8ddf04c22ca440082f31195200611088011626356455c8b291bbe0b54435816715220aa40f68af884c3377c13088cb05ce246a179c2fd05e621aa6efcd59123a16fc2d985e906520b144658ddd90d6376e17e8b3c959b2b545668ad29bab17a42f584330b352b36109869b0442086c568822304062b326e7c5790add203e4078d7115a922860ba82c6901f08846b281711b9a35bc592480180e2086a2d5c1710619084e2df85b304260bdc45082f5050209fc6ed8d591baa0bec40785ab03da373c165887c8b57356403885ab0bce16fc2d982c510020a840b380cb02a5203e2df85b3101e373c69982c51001203e2d585bf101e21f4167829e9bb708846b28ad09baf07dc16148a19142375c1018ad49baf2b341118ad31537082456a48a185ee228418082f912be375c54d8167152308441918d8515222a641138ae89537059c6c28a9b044e2bb26ebc5e91bae0b9c52c48a19ab20bdc6ea82fb1141375e0ff8328914335646ea80710bce16fc2d98dd7058a228443e8167029e06344548dd9896a13126ebcd591bae21f417388b89baf16fc2d982f29bab16fc2d988bb058a0bce0fd82ca8427084c1794d5982de35626e8c0710bce37426e9c0710bce00b40178a9d155a3746065816102a1373e16a82db100137360b88d590b7e16cc6b7830d058e36140f88a909b970a0418082f09b2702bc6c94dc9881216242b94dc795a2152456d4d0b9a16299a6e2cd650c5e36f26e1c4131b8314642bb4dbf881202aa6dec24b1b73093457a4d97882a12fa317c25f1b3236e4187816b061a0a9c0f382b90ade15e46dd82670c7a1994317824b1b2e045a6ddc24b156936e618381e7036936960568da49b6f032c6b64d57813a02846ab4db58aee14cc2b942af80b205d41574ae584be3662157c2af023d2a5613f829095232b945488a9495cb08a41128ae49b67199430b4db18bce2a1469a8a829b5f0cd42004dad81520c32548c223152104d602181349b5700bc0304da98b7e16cc0b58d71058e0c325b3cb070a1e2d9a310c6690c41369e025808e9b4b01bc020808e9223245c2b289109b47010402181649b4319943254d9f84b62be26cec023043d366e05e84d9033935660388d589b332d3c6b882511649365e06080c71ada2b426cac075080602aa31fc6650c5d1846308863e9b2701bc0b18d569b23199c3154d8f83f62c5231bc6630c6d36360b5830c9b1706c410f4d89862e361e15683069b0b057c6ba4d839af2360231ac6690c6936062f582451aff09246bec0730356087a6bdc6670c8d35e60b58d77863a0c225a7cd71169d35d62f38d7380e2053a6aac5bf0b66016402d82c71aa935c60b58d6f86320c226b6c1711a9d35ae064811e9ad318ac33386128c5319a43144d67808234726b2c0730435348603a8d209ac7138c2a54d619a6a11f26acc5e71ab1357e1578d5d86320c1a6adc0711ab303440a94d578092023a6aac0a50619354e2e885f89aa307546994d4f8bce35360388152836b15dc0548308836706cc0da85c69a9704641634d49810a10026a3c14302b1350e2e78d429a8b097c1884d4385060a826a0cd23005134fe2e985fa9a7b0364149427784ee02aa2c2c5850be534ee011802509e1110e2ac835f07f110e621c809f088534e6007802506d134de14d80cd02090f2e19d83ca9a6b01d4205833b07a534ce2e782db053d34c609380c9020934be04e809f097d34b604f80a9032d34ae02e85d9070d04d602b80b5026a01b2694c6630c61349e1c3851d8a2a14742e34d258146029c0144d23835a06bc2e34d21881a0f4a68fc5e5027e126a68ec057017a04f41d9806c9a3710540554d19896a131a68bc0b502d204ac0cb43ad816a015c09e83ad00d9345609b849a9a27049c688c0c9020d067e04d80a5033506660cf809d0331343e2698d0d880e110232cc6470cce19621e5c07508160f2a26ec4dd0be5342e542849f151534260ca81971a0f181c2f94d0180ea0cd46804cff880a33fa682c16d09a6101c25f4d0380ae10141ce83868753015c05c83a900d934061f38403079533fe1ce844099fb114c22a85c50b5e0a7c67dc1df039600a267cc5bd0b5e17ca67bc55d0be5035e06b814c99eb1134227802899e709942c14cf185020be41774cef836207a2676c265045533ae20e84211379) (q (ReplayFast.packedGroup 6 0x194565c6130cce191c1ba4ac99b722c4a54ec379153a2bfc1268b28953b0de45ae4a1986f2284e5888b1291ff179c17685f511fd0de66bc83788c9f104c5a143798c9e0de412a8b3c86f30de447c8b150c9f07cc1bccd7906f2193c5ad8a130b1a2aca509c3790c9e2d6c57f83170bce16ec2d9840508122d542938b5f0a1e284c50c85650b2e2852327c64f15660de4204825916152a4e32486538cd2194a475c07301550f3e03a83ce86f30de432748e7817602aa138c073043609c405547b58176065a1bcc3790f6a2d542098ab28f6b0de4559841304b22c121bcc3790c9f2474559437986f22bfc5598317081e2d5c198864f163e142c2c5856e8c9f1924334865307760f641298a9d12be2c5a1bcc3791565192e260819686f3103c051838f04aa09646f18af50662257c10d83751526088432783d90f6a378218bc64b062e146c4758d9911cd0c5e586894706f2239c6cc85bf0b660c24186831708e60b1a1bcc3790c9624742bb85191596244e1268b0491cf0de45868b6d1bad0de658685e7128e192c25f8b6d11d60de4473851b1b32244a473c37911d62db45868ac91b32179c4734ac986f223ac32585730b122c2c1268b34922713345ad48e79a0a2d6a1bcc8eb0bce2c344a3864b097e13045b6838f11ce23e41bc8b5f1b32095c58b48e791d6179c58689470c9612fc2608b6d11ce0e3c1bc48eb83ee23aa1bcc5730aee15e428583789223179c1e9c07507a519666aa80aa86f30de432c842691d72db4325891d16be096c6f5464b96da2c3420884150c962d546cc894716da2c342088df30c972db45868415080e192c5ad8d99128e2db458684070c962d6c18483171691192e5b68b0d082a2d7c12b8b0d082a2db432588eb11f2366458b48eb961a10543258b6d11cf2d7c472c2511b3d192e5b6864b11f22b2458b464b96da2c3420a8b5f081a104420380a3128e16ec2d985270c96239c47288eb12be35e458b48eb96da35e454e48e58bd601dc1ec83fd11c9239e58d8b6716ae086c488830904de244a472c8e711d615ac472464b96da251c0a18b370c9637944af8b1706120c5c58a4de596da2c3420a8b5f04b62a4a59bcb6d161a10545af840d166d192e016833107b201f431186650c9637925b6c25516d937be1c884229bd3105428d4b6d84ba2db26f2c38f06e92db65868b6d164201cc6c58de496db105428d8b4b16bb093c12c8af89697105448e4b0d96da37a45ae8b0d16da36644a38b4b06112db65868b6d1bde095c5af4df396aa0c2418b8b429bd7251c57f8deb061137be12a8b6d8bce2db469a89470b6616f46f48def11f22c5c6f8c30d057211f26f7cb0d1bd22d7c4a38ab304a2096c1848af91bd70c5c57e4b5f969e2d7a6f4cb0d1bd22ba647c8ae89bd32c346f2c2f715653786016807e96db127c5868b6d1bca01cc6f04de584ae2c6a6f0cd8b166f096c5834b0d961a36d258fc331071e0dda586cde1014637945ae8b0d163e251c1848de104962cdc5a5c31716952c364a383091b1637ac5864de59bc2028c6f48255163d37866f08db484ef09dc18b8d549bc3378424f85b30b7a104c2078de508f937866e48255093e179c6f18de100ea103c00d83d2802b006400a821e9bdb088c6e24deb9bd6094c58f4deb80e6086c1268269166d37a66c58259161937966f28b569bcf02bc0554de59abe2d126f0c49f128e179c2f58de300ea103c1e783d3004e0cd46f084009bc72c6c0398d8b1b11378612780ab043e02c45894d8984b22c1a564cd8916292b0e564849f1585183e332860e9b8f2ba458b825716bd2b360918112928f251c0fb8acc95bf053c6e38ade95d309545744ddf8b6616f423e4b259b661972566cacd128e07ec5924acd928e2b344a388f91b32376e6b68b11849e2c5a4a3c169128d2b2e28c8b2e95672acc12d8dda95672c4412c8b5e928f251c5598ddf04b62b2a6efc947014202a46ef8ab51566086c2b9824d04da2ae26efc94704a62aca6eec0a91239251e6ee89471bc202a4050824d04a6096c5948b1716be377c10d4de1822236a26efc26d0ae5377612c89478222059c2f385bf0b6616f45678da902da0b2c57f8b0d128e377c55fc5e7157e0be417e88fe928f05b458681111b522bfc2df85b30596059c56780a90142179c6ee8b110ae6378457a821f0436009c1e98b07093e21dc137824f15f121de2f38877128e0c044624de1822236a412a8afe9bbf127c6b08b069bbb04446d48ddb84ba2bfa6ebc46f16a9369e01880609adb09541258b288a47148c2bb4ae984ba2c82566c0a90a37146c2bb4abf8bce229417d886495372ba46be8b12846306ac1184a918c82193a4afc06f0466086a48ec58b0ae523e60398d8a846301cc118821c919701ec03188bb9b66188a407c2fb06211efe32f87b58c82189a317c06f016208ec6d345ab825e11f22c6c58d0ae50bce56b8d59157d084e13f8292829f053c10985ab05e618ba34dc4150d33104c23e467d841a29ea179c67d05e6179c0b381530046087c594824b162d0bce6ac85e90bd60bcc34c869b101e0ca40b38d850406092234cc67d0b7e16cc2f582cb058a362c0f682d504861efa179c67d0b7e16cc2f5830f0f7e0bcc16582c51b161ed2179c30f0d320bcc48e487d849e2b4a3fdc57b12311f1613f82f48f7f1efc3fd82fb0f89) (ReplayFast.packedGroup 6 0x18ee330863a801319a4004460d8cd2190a004c60d0011182e305800890d7013c69b4865817233fa430c0bd1a1d025e0378096812701bc04942a38b9e0a8a1e6c07507990f4603a83d083d3016c0f4421d80e60872255c5e7095512b62f384ac895f179c25744a98bce12a21c3c05d070d047e02c811e80db015c036409180de0242047c06f011d025603780948a13172c28444678b9a119a150c5cf05410a962e782a4853f173c14f40d780e2035a0a6c0710299052e038814a82a301c40a844b18bce12c20a9c3b702a5087e039821e8ff703046d843ad808e0eb23dec05b19dd1a6e0608a8a8d330304544467d81822a12332c0c11505198e0608a7e8cb303045394657818229ba327c0c114d9191e0608a688c630304532462b81822982307c0c114b916360608a668a5f030453d451b8ab217ca1bcc16900b2049c6b54317815e01bc048808f04ef065c13b819485db157412142778c0e33da130c55d07f1085626d85f283f305b4268819683db12fc22884ae8343190432b41539af2053e10a8b45029e085459e414f83da191c0d081410b7e16cc6ac8215058a053c2f481ed0652081c2f3807102ce054c0078d850bd607e41308d1d07f908560f6820d018229ec103c0c1049e29ca0f6c0c103da07cc0fa8a7683db06846ac80c10b7e16cc16582151ab205040a781671b0a01c42f381530046087c0f6820b04e107b6191820703d90986130837883f307e455e4271818229da0f6c379018217ac5368a8514ca29bc15483b90a9207b4546858d07f909861dc81ec83f30aa457e41ed84e221ca0d0c0c1034207b453381f915a907b60d080c10a3606840fe860f05da14bc0d088f9018209dc18b826103da29da130c0c114e6179c2f58a6904860982158c05b02d20ac408f4317818237a46854277818229cc54285e70bd217ac54682771a0a166c18b460f834223e46c7452f834207d4297453182d202aa297c0c103e629da28dca7b03f22cf21d4c047075106860d08b3d018219f20d0c1a116b909c613882fb1129128625085a6862f03045378a8905da15243fd42f38822149a13bc0c114de342c47f8a8a84c3088c3de4231825614dc03641a184c206840b685bf0b6608c416582f3041603042f38a6d14ca2a346858a8b055209da179cddd034109c62f3886b10ca0ee4430426181820852118c1690341086e05f840501550686559826100e6087c06085b30b7a086c20a8413034208c453341a184c2086c209841500e6087c06085b30b7a068453d8231862e11f210dc073043e0064138857283430984039821f05e60c5c6c48b4b0b6616fc165895f0b1a01cc10f81a104360884118851b018e14bc24f826906f114be5b78b6b15e62a8c198803707b201fc291c0090c1e188a28dc5eb07fa179c5618ac7151e0f6447189bb0602224218bc023003216fc2d98207058604c408f42f38182096453642778bea2292130c26104aa094c57f42618c9e2c5a10ac20b14f50306060821504c20bcc28d8d98842b03041308947061a0ae418488f904ee01c46ba8db702aa0bcc6cc8d85031236042918531042a37346e24215862e053c5548b13153214bc59a802f024608541c788ca8a6336ec55c42778182251c1848317029e18c4568824b0432085456985310ae609dc137867a8a6316cc2de869a85e735e4060426181820bcc060894706120c5c567824d04c22b4a179cd591b510306298831705e62b5c2f38071128e054c0658aad024636ac30986670c560304089464791f2191a31ec57b0849146e207851a8a6318f4574853116b918f631e8db48c8f35b4509463d8a62105431e8d590b6616f434c463d862e21f2318c31715bd14c60fb8ab3062e251c2f3858d0a622b5c5ad807102a6005c473831705e62b5c2f38071128e054c0658aad0246374c207841316ae2d54198863c8a6324742c683170b6616f420a84130a6218c43238adc8a63104c05182550a6118c618b84150826103c2d985bd0c622b6c323cd5908f918c632388f9014e028c4a385e70cb235640a980230182032c332850b163e193412a8663156a2a943188acc8ccb16fc2d981e903e60b1232cc64711f20c5c12a8ad08c8f028c4a385e70c8e054c011821f04aa193e12c8af48c8f0c5c12c8ace8c7b0e3c56580628c2f35ec309458d88121632298c317128e179c56c8b191b3a054a291c4091ae219621bccabf10ed0c5e1bc85311b32148c1258523062e372458e80731b16093458545318a460de430b8a9c8a470de429185311b31148e1bc8b290a4614c61bc83171b922cd218bc379062e366418b8531062e2aca291c25d16710c5e18b89470a460c3431e851b055a193a31ec3790a5e18f41268dc1160918f620989128a5f370c5974523862e0de4291852f0c2f23e46ed452f862e148c31e8317049e148e1bc8b29165e104c2918b5c862f0de418b8d99062e14bc298c8f91b8d14be55983178c2e0e3c18b85e70ae615dc298852f130918f61268afe8c2f0de430b88f90c7a36646e3463d882a185c1b989470b6616f46f883791ada185c47c8a188c2f0de430b8ab311ca2d3a30bc3790c2e08446de825315f1185e4a38a9d06120c3c20780a3071e0de4564821f043606ac1108a9b049a2c1c571803100ca184c30b86670cca191c31e8b1f04ce142c6e74a9b86f22cc454d83310062))) (q (ReplayFast.packedGroup 6 0x1a2a716c0570d3612342e485e519a638ae04d80a71c53299c2204e238922388a713c00b003215642ae81e0966f2cdc14f4e2580b6016414182c69c47130c3364e218a7a0db26dac0a7013636d270fc6190c9a0e3c1ba800300c53876211895f92be197270dc041015a01b270ccd25070d385e20983869c2b027c2bb4e1389a2066a708c0c502ae0512707c0af02be023a706c4530686171a705c3c515a93826046855d07f9381e2248e058bba171a701c34d1c03138c27a42d185a2350a6ffc45109522d2c23e4dfd894616842a54dfb89c213d26fcc07907c937de14380f30545128e25a84a29beb158c272854a9be7157404682449be30bf41894deb8652097c2bf4be9998a2efc1c68ccc97c32e6c63d838d18f929b66368c7f0a92321234ec69d0ce9076e03780730ab6076c123469d80de01cc1348697839a090234ac1cd054919ee2e2829e8ceb19d434f86750d0a12242a0867b0d3a1a5c05180990a8a1a54220842100de01cc5fb8c97044a089c65381ff18c919d65f084890ce919e603a806f0042003453683fa8ceb2f840c686750d0a028c05080730d0219e45f48c4d0dbe0c3437085731bae1b6a5f4c6c300f22fa410b86da97d301bc0398be897c32f8434086750db61b846f4c2811bcb0c040dc4de384522fa26eec447069211725f0cbe1014202646ee4be18c0217245f0806f00e205942f98de51bc5379e20e857c9bcb1a140508591061a0ca26f1c60117c217242f980a3013201d403785450a7a157c220868908ca0fea6edc4210af936d62c484408d27107c261468980ea01bc34483b107560fea344c0a3013201d40378021001a1a241b683fb07fe1a2e2c784408d13028c04c807500de156429c8db68ceb1a4c6ed86751b6a1a2a33ac4831bc619d4344806f00e2059406c8d9e9bc7028404c81551bbb12440cb4ddb89121a4a6ebc30116bd374e1a784f49b9f154c2f94dcd814202640cb468585ce1a12626c5551899371e037807304de370a69ec27d18a7036c1494c4f84fa0a4a626c07500de10cc1fe4be1814201d4186814e8d9b01d40388dcc8d0b1a7c5f086850cf2050c6da86cc8d0b1a4c140806f00e20b6c3428d3d02c92f8e22380df08bd2f866e78dc70d020c8c037807300e22f8436d821717c608a46294be180de01cc0388be1189a08946274dcf85b61a140dd8a949b9b112c2574dc780de01cc19182409b87155c1224dc1842e0bd26dec4e70b8d36ee10b854c9b73138c27b4db788820ff2252c4b5094936d603a80711b6311442574daf8b9e17ca6d5c06f00e205926cfc44708bd367602680929b1f15ac6a941b9842e0bba0dbc1b70372171a1e0c33106f62a4c1e0460b8346182a54ec3331539362e198850f06f5362658583d28383068c0e042dd85ba03e41524d85817605ac0554d7987d617ca6bac0bb02da02aa6b6c04500d935ae52d87ff1a4e258a6acc4e309f134de1a783490d5d349e13283109a3714d41c34d0f805a0f6403e4d0b893e0eea637c25118dd33fe027810a8c4b189403e48cb9196188a03dc8bb00f533be004861496df02d409e806c96db13b42ed85c69697102c5a54b6b88fe121c1b44b67847a02c40494b5f842e159464f4b5d89c213da5adc0f505412d5e0e6829e96ab18042f9410f8196052a084c10f001e04225a7c5650bf12d2e19d8386968b179c2f943718bfe17ca1b3c36700260dc25a1c04d07da0cd41b44b3984fa0a4259bc5c30a112cd6225846696630d7c2334b2f8bba11f2594c5dd05892c7e0ea82a4963b180c2f94b1b86be142258cc5cb0a352c5e30285f2962703fc2334b1189d613a40144b0d889612a2585c45109552c1e08082a2960b03840ad4aff8b9a17ca0d5c1ab04392be6134832895eb138c2a84af380de379a574c04d01212b8e1e78daf07a52b7e310864886ef0ddc56ec61700c92b666c8861e95af01040484ad589762b4e22884a895a305bc068814a959f15741ff4acd813e15ca06ac0d502952b2622884b709512b1e065816702ba052a561c03907ba01fa55fc169063a067211dcab51b26058c024823d0476066454185cd09b92af60188064957313c42e34ab58646364c0b18049047a08ec54185cd15592ace19f833d0b8d2ab619385f2955310141c3412782c6049a552c283053d2a8e1d0806c953b0e641c34a9b805a0e441ee8a9980c622ec03e4127824e06522ccc2691b4914c602c85308b2716642c985f2951f138427c4a8d805a0182545c13f09b22a262f2849a950b05dc68d4a83820e043c066829e94ff0cb41ba4a7b80a60da253bc87d06d90af615e82b50b8d29ce1da806c94df0f7403e4a6d86da15641fe4a69880a10ea533c59514cb163c2f9423f847e17ca18dc31b0be52986199836894bb009c1b54a1985020bc2509c02303c111ee23d865e9377348c0f0495f9b6601924a3c413123b0ccc1c3491382ea23fe064811e91cf031c08948e586660e641b648e38a0e0db2465cdb300c12296199836c912b02f40cb48919ad2018243ec339066e171a43bc04b047e0fdc04948739b22044a334c0bd0875199e1a5841d07bd0c5e0248163062d0b262ee82c285830b042dc82c88cc3031c08b465f80ba349a118c0590461086e02e821a8ca3030468542b1883e0f7a096c12d0561182e333860a8c8b199c32846418c82197a321c6410c89) (q (ReplayFast.packedGroup 6 0x302a5bec4890ce11a6e1c7838d0bc60e24053809b00ba2df434d813b091610ec6214b7d8182362c6b88c2a8d370e3c1c680c10bc60e2434d8b7c98170e3c1c68e3696ff0e3c1c685e316fb38dc661469b89fa029c04d869a8bc711a4259805d00b2377c1c485e308ca33922f1cce70bc62dfc10484d916fa30625bfc5e300ae18ac6738389094e38ac7108b7d80b6093460545e38bc60e3c5be8ce68bc7339c2f1805b00ba2dfa71dc21719e114462b385108d1b017402c85c10b6a11f22f1c38919ce017402b866508ca04ec34685e3068e11843644e398ace0bf46a94ce799ce37b602b82710712129c6b8c4d91c55339e02e805719ce1194674cb81183e0e3c6104ce780ae09c41c48ce719ca3082673cce70712015c138838f19ca2e02673c05704e20e2402e8c1f19cb04dc34684db0bc2126a618c5c50b7211f260ac0a7003624446b8814e97af2da41c88b6097ab06fc14b4bcf814e026c1f8866f08792f262ab85f2894f006c00585cd0b960db2234c4a709b211a234dca6708791a362328bd488d33054253868d0712015c2348c310d362f5c5de838b02762f3c2328bc909b638e2618c4d1094d2f565e48e3897a737b432b46d380ae1b4a5e4c4651c4913f600b800b0b9e13f25bdcdaf002e002c57f810a89fb1734085415382a619f2267cbd507b62dea234c057182a01745e98469182a015c02e8bb70bca129c5e984cf0d1a04ec54086650712005c005847f08e2042c36485f3053238942e38bc909fa0d3436a4c15894e30541c6839109b201742688ce8982b1a3425384d101820e2400d800b18620e3c26d8ce5026e11941b68c1506d1339626c8ce69863017400d800b19ca332c232836d06d204ec26d8c158ab238e25ffc01b00160db458c83688d1b1a3402e8c1f00b62dfe6048209049a3052253c4a703c61b4252fc44908cd1a3652f838d094e0e245bf868d1b16015c3158e2a8d1b0e3c052809b00b601645ff8c21181630c40ce831905aa309c154868c98630b943124b7f8712297c1c6838f16fd30b600d800b171714b41b64b7f9b16015c315847f171630c461684d716fd2e2e23f8d8b00ae18ac2668c2b1c4a133c2f94a5f94be12240f14a5f894e015c5c5805714be18ac1c486d108fe13342678b890d8a2dfe71285f296fb015c02d8b7d049a08245bf44a78982129a363c05b00ae2e6c3638b9c9c73005c0058daf021538de02d8e35991a08241268cae9c672c5c0ce4e2d962e1892253c4a709851896052809b0c4938861048c189b17006c00585cd0b960db45574c439992238e1c68cc28dbb006c00588e28aa7029c04d844100ba2d0453344a78712078c02e8057094e154c5db8e310dba307c2328d148dbb154c02e84a700ae2edc02c8c450246030c36e88730c2530a61268ca48dbb015c02e8bb7005e0164622812300c11afe01686a7919601f22a9cc290722129c20d84210712310c09086a703c6029404d805d00b6006c005819d064a0c642a9849b0b9a17cc36e836b1916096466b45538b9617cc2ac85530d7d355628285f28dbb155436e4c43827e078c3384b3188922cc2614c13f00ba129c02b805b173e029404d819d063209645e14bd18aba023420044a78842129c0f186dc8da708241268baa8d8f04ec232849a8c4b04fc0ce44a787120e3c1c584a70c0a029404d80570d8e2ed43128c288d8f029404d86d30c4b12140ce44a787160e3c20d80a7014a015c3638bb5179e30a425f805714fa2f3c353844b094e12bc2f980a700361892253c49d00ae29f402d8b9d094e2f2c19883bb0caa36846c5858517a130a61c48d1e970f0cc41dd4b85888e1172369c01b00161b4a363c01b00160e2436386d38a760db2363c3890cde17342f986a7814e029402b85e7097e1a6a347c67f0d0606fc36a466f8036002c2aa850506d518962aa83cc8b17096c1268bbf0b162ea20f1c6250bca078c241838900ba015c00d800b0cde2edc7108e308cdf0e2402b801b00160e3c1c586a68cd738c45db43778d1e1a320f1c1e30a8a19aa0f1c1e3000f029404d812103390006003800106ed19ae248866a83c718940f184910a8a1504337866a8d4f38845da41e38c0218942e4805d00b6016402b8017001604842f281e30d4e0b046aa84830216123471a85f31c4a1b1436386cf07162eda367c05717691b1e1c8812318851b1602e86c5071e0e4461446c580ba015c5c3838b1709078e24185e500ae006c0058e2d0a7a38cc2a2836d03c61ab43628e370d9d078e2a2801b0016189429e836d0bca14d4363868703c61aca363c4210a82015c3638e370da51a3e210868e9c6f0d345da4e338c4a14f42f2801b001612341b68e331c6b13143564e3380ba38c61c78391197d38b62f28625091a38b4718805b0036002c7108c7a9c630484052809b00ba016c02c8391006630d463e8123065a301c1ba819702c619240aa8be70c4229ba716c05b00ae2e6a56fcadf00f9389600d800b0a0a0db2711c55b0be534de06f84608cdf19b4210866e8d4f175c1698e248c4b388c2468e2d014e029425f85e7093a120c09085c90136017402c801b001606740cb860102aa17cc34582e71c6230840b1815d0a7a0db47198cc9188e2fdc62b8cc3005a031c1c681450d4e18dc69b86249c67015c5dd4e3180b2015c5dd8e2f8246311a345c0a70136) (ReplayFast.packedGroup 6 0x11fc1c78389094e029404d805b00ae006c0058c150c4a065c26b832302aa17cc337850506d60f5403e86231b4217942a3850b06f60cc45d0824d175d06a61c482370352006c0538911000e129c2f984d7864a189211bc0a700360fac1e641a9800e005c23f819f80ee0e24253801b00160da40cf81a90036029c48884db1af106a61c48a88833f0e24712801b00160da420c83fc81cf16bc2d4847c80ff016c02b8b891739005e09f80078276005c090805704e213f41c48059000e2e4455d838f035238ba003c13b002e048c003805714ea09c427e83890d9e0e2c6b88bba800f015c00b813b024629d409082710712016c0d48bbb033e01fc00384db0be61a2c107407f80b6015c00b813b02462e6c1c48271024229d40d48bbb033e2e640d180e70036002c26b823706d6141403f44d780ae005c09d8123071209c453a805b17360ddc556824d17510dde23f8e24846f005c09d812307aa030c09084fd014a026c02b819702aa01fc1fb83eb16ea2ee403e83310a4501fe00b813b00ae048c53a827100fd06a605380a50136306426c8e330881067e00b83890dba067c23f8006833f002c1c4801b002e04ec091850706d6015c02d8b9b0032067c2ae821d03fe154a0cfc057002e04ec0918a7504e2341c03fcb1700b6015c00b813b02462e6c53a827100b217cc190807e81cf016c02b80170276048c5cd8a75024209c41c480a50136016401a803d00762dd45da8b9901ce21dc2f98bbb09b60674190860500ff0b045d982a906ed005e09d8057002e178c5d48237033e0f5402b8017071204ec02c8b91018606a45dd84fd07162ed42f18ba909ae18b4314862100b62e6c53a82710136182c71286dd1732068c004833117720fb45568b7500fe08842c582788c17015c02c8b910186029404d845b01ca055423f8485032d067e02b8017071204ec02c8b91018606a45dd84fd07162ed42f18ba909ae18b43148a7504e2029404d801b00160da41b5845b0a0a141c5568b99007603940aa819f092e06522f1c05700b609345cd44d7802e015c09d805915162e4211bc03b03fe2e620d4c057002e29d413883891ae1039e5e780a701360fcc21d8b1d0879005e09d802f00c218543328b9301ce04ec27e838f00b2311c06183890c52188401780a50036005c005823706d2178c22d8bf701ca135c0aa81a8846f029400b83d507da2fdc03e815502ae06a60a58c5681cf04ec27e838f00b2311c061805b190218543148613005e0e2400d800b199e0cc430581a918ca325c36e850708b60dac07280e702aa0a3c11b8e2707f92e4e6f686649517030c089466589fa0e3c1c68cc309b213f41c6838f19860e24053809b00ba015c2208db50b2e2fa41288ca289fb0e24053809b00ba015c33284fd15162d045c98e31199213647144b93951601741c48b951726136c5a080570cca2e94652831d0d1617ca5d2c05d00b6093463e4b959516017402d8c7d18522a2c27e813b00b20174622812301862e4c052809b063a066c0aa811309fa2a2c02e8389027600bc02c8c450246030c3168d290c5218640728da708b61b746314b9380ba016c63e82591971178e04d801b001602441b481550bc52a2e09d84fd0412017402c8a8b024630f402c805d00b6093461b4a8b8bca04fc33846d384ca0c52363c0a70136306426c8e2d08811a362e68a8a8d17026c00d800b0cde09e42ae855b06d5178e22d80e489fb017402b84fd176d08de04d800b046e023a0d4c1a9001113f602b805d00b62e4c5cf44d7806a055c07244698b82119a09dc4690bc613f409d84d707121a343458bd68d37297c24d44d7814e13f404d83890276110426b805704e229d4533413b89ae178c02e805702762edc5da838b177504ee26b80570bc61a6c09d80a509fa026c0ce83230712016c2f286d3156209343638b8987162e8a558cbab07162ec2369c05d00b6015c5c48b9e89fb135c2f1805d00ae13f455886d3172708245c4c24d17591b4e36984d90716015c5bdc209049a2ec2558c4d70bc6017402b8bb7176a0e2c26c8bba8aa709342a946c580b2015c5c9838b17291a6e02b86c517111a36259805d00b2377a2a9c253174913f626b85e300ba016c02b8b9f173a0e2c26c8ba289af0e2402e805b01821a6c605839109ae31f46048c8f0276136427e44d78d36030402e8c430d1a154c26b8ab1168217ca558c4d7018201745bd8ab10be52dee060813b16f5154e3468c430182178c1c4855317af029c04d84410b2a04fc68f84fd19f2119a2a9c69b01820e242a9468d9886302c1c8869b0182178c23484b30712017402c8cc9185e2f5c09d85e5040632fc24d84630d1a11f428485d91c5a151a65fc0c10429310e65f8c0b0722178c1c4805d1832310a65fc20918160e4434d838900ba30641268cb2985708a403f4c1989b21a2a605c69b0bc6017402d8cbf191608245bfc24d19591a6e5bf84d90d3604841c7838d0182178c1c48c0b183238dc27ec0a7013613f42204c0b81820e2402e8c43167e38aa34dc38f071a178c1c480a70136017402d869b188631ec60584410b2e09346514c0b89162df234dc3890bc60e341c7869b0276122c60c469b8712178c1c6838f0d36302c615843316fd30ae02d8c191c6a030427ec4fd14cd30660608d8b1c5630aa605c5e3014e026c1c48b7d0882)))) (q (q (ReplayFast.packedGroup 6 0x747664ed3845201ea768c1e5058d3b3e75f829e9d8b0d3c7624ecd801a042c6d54ecb8ffa06fc42d4ec983e20b1a763c2fd1a4d3b161a6896e9d87158c51d4e9b89ca153261ece9b18793b062ec85c7077713b41dd4eb386aa119a716c6051c59168e0df8297052203642d18eb308cd3afe0e281d3005134ce0dd8d329d7b17747434ebb8aaa100275cc45316d93a4e2e98e548f7f1efc21146458c8a187a51dcdb90afe088c754496d869e0d344b64a2d945a3a4c51d4a13809e284a1f1c3b907c53ade20f84ca93a7037c2d2497393a615946ed854512e53ad62a289229d670d1c27c4eb18aca3aa2757c1bf1d5b0a442d184f69d5710842614ea989c61532218c0110046042a214c42908613a9e1a68b849d4b037c6274ea390fa0daa750c55f0be53a7e024810a9d3b02a421d4e9b881a0f3a74cc4530b8d3a5e20f841b12f53a0e7418e95809a0592749c56314613a4606f82929d1f037c14b4e8d84ca15942bf4e779aaa12ba455ca35147222ac73b8a3c9d1710341e64e89883e3992743c2d91a9516061ec85809d0b037c3994e8382ca02bc04949bf937e0d244c74b898ab202245c44e818ba617e273fc53b0c1136de03780750132028c6db4e7d89d6071c2844e7b883e108440a4e7989ca158c2a64e778aca174c2fb4e75813202840ce4e73883a0f9261ecd35079e30f423e4e7182ca02bc0ce4cbf997e0ffa737c335079939b61dc88769cd7107c2be4e69877237b2733c56f19a939962b2857c9cc70edc6fa4e618b460a4272fc5650a9616742fc43e1883e01e41f04e5d8ace15fa72dc2650afd396619a83d09caf047c23e4e55896a17ea729c1bf1c8539463f88dfd1155393e2ed84ef0b8d393662788aa9c970124058808e9c930d842004e43852a390c27c4e4781b60562722c5d90b8d390e1a380d908cd39060298e3f809e119a5c6c557171938f61a7834d12d538ce2018e329c6f014c1b64e358ad617442fb442f885e2f42719c433079d38be057808e8e1303743844e2d84ea0ca2715c83113ee1f8c70389e89c53176c1634e27837e2dea712c54110b1388602580969c0f06fc6dc4dfd837e2ce21f1c34f15ea0f8c113860a9b7b17646de4ded89ca15ac2a54687800e1a1a6efc04b012136d612f82429b4f138c6e94d8b868613c26bcc403081e166a6b8c41b0995355619d840b0799339e0e8824299cb100c2204cbf87a6100c200468b80ea00a4082868a98cb02a41854c4b837613ea589c3611625310e2e68b44987f001c35e46a1800e1a8261ec0a9023d30e60a087c4986f0094009810a941315ac5044431886202aa617c453005130b612f8314985709b41244c298ba60bf42fc4c198bb2149a60ac0e10425302e17b85f8981302f42204ad784d22b5a5ffc9f50ace27b24cec5650ad62672516c5650ad628b25f4c5650ad627ba376c0e101be1bb2428c5650ad621425ebc4550b8d128e22384a2979f115408d8b2e86e317241b844a5888e12925e4c60504de080c19443af885a103c1d74b558b922d525d7c56313e52eb617d890c975709a41244ba58b16268a5d0c0e1189d2e560ee850897271e8c07089fa971f159c6a94b8d84de0eba5c4c36308012df607082928dcb037c07086e496f7038414b4b7383a214225b8c34d1ab12c7e54a891a95af07441244ac381c2118255fc0070d752aee21084ca9563059c0cd46cd82ce02aa2d2c45f0b4a0a4a288c5d10a211a26366868895130d2c6fd49a181762afa01bc037185521de2b28dfc8dbb173470341c180620702118c0b504611b3e0bb830a82e30b6c58f40a78bce05440128d7301520f4c0b8814e8037016400d85e7014e0f4c02d8da9029d0b4607a82d08d8f012c0f046c5879e0f34225868b866a119a117c1bf045d19be2e282c68cdb1054332c177097d1896027810c8c170d3c6ac45e38b1626842b189a68b17159c2b2899a80f700b403d41318262154e1d98e1a815b02b456b4523889612aa27ec173021d129e2e3887d077713bc01443af8c0a166a1bbc32f07ae0eea15fc5191c2d06c60d8821c80f701ec0304237836e087a093c169015e049a0d4c6031791067e03a8059057e0adc0d985c7068600a209dc04d011d01fe1968ac30c4636841ba400b808e0ebc036400780b2015c005800709fa016c03f813b171a1894191824d171d04ee1c4838d0276016402b8631014e026c714838f00b2016c61c8209049a30fa09dc059094e2b0203fc4d9001613f41c4807f06ee01640058057071218c427e807f094e085203fc0590d8a0e341c78c4a802f17342e4849a8017005c09d800b000e03641c481a9027601fc091819e80ff002c00b813b000e08dc26c84fd000e002c03f80570412093455844d782be024211bc0d9071206a62f2869a833f005c5be400b8352002c1c48017027608dc0918c2d08fe067a11bc389000e305400584a70d8e015c02d8b7b174506a60038c150bca0e2425381a909ae17cc33785050a8d06a623f84db07122ffa0cfc4cb0cd9002e27e838f0712001c0cf81a9094e006c0058c150c4a135c11b8d5506d508de1918c15094e016c02b85f307ee148a0d4c19f09fa0e3c1c4800709b606a4253805b00ae08dc1fb82090a472dc41268b72846f30542f941a989b60e2400d800b06d6001c60a84a71aa9067e27e80170276001c01a819f0352) (q (ReplayFast.packedGroup 6 0x311e6238c2102462eea798cf31165d3fb60b38f9494df09bc194429582ce065a117c27f037e29bc10b822f02ae0a527f5c5630af93fa62ad85089fcf18146d74fe5868e0edc7a44c4b868e312a0ecc1d902060a8a5eec3ed1cb12a8e0218aa297b7013478b4917922e2f74126820917b53f8e2058a9c9fc300cc1c880648b0b161c2c2477780660e443bb4fdf871e019231dc63b0c353eee02e80ab00420e1a2b8c5190ae10e6619983989b7f02fc6df4fab8982108a182c31d06093e8e6d08f568a4b12ac1e945218a4214942e34f0f825e366a5ecc38b14fd2eb605d853092ab0afc20980210155245e5ec81fb17b9243e268847c87330e6415f48c788923e8a45bc55704da3eea459cbad12a521ee43d891705f222da43cc8b312aa0be4487486790ce21e418088c690cf0bf417d886690d321ec17e82fb10d13b8623a846b0b8d2ca67708f0e92bf24ec3c280e110251e3e376874a8efb3bcc594477792be1dda32dc3d70eee152432d865307790436028810c8eef0f5c2124709809a3eaa373c6e70f1e037c3bb46ed8dda1c243be4fdd897e3a740554fdb81723d0a42fc2fd10bd23d644f88f505f224f27ecc0111faf009c1b64e45889239127eac1011b553f4e07a8daa9fa315641af8f3895af156c56b468581420c343424e9d8bce028c050807500e23a72601c227044a300a7e7c02d15b9370e03780731b85306e0918c1a9f9315646db835b1e711a163428fc89f9b085c62d4fcb88ca0db27e4c06f00e619d41348af90bde0912342c2d50d093f1e5a58aa907f93f16013802505193f0e0e688c286e3155c1b8446986be11a458d48eb848e005600a88ea9f83009422b8f7f895e3dfc25444b9878a12e42544b958ab60d945ca4fbf848e02c40484fbd89d6072458d4fbb839a090a7dcc75d083e1cfa7dbc8bb1bc12b7e56f88309f6b02d46b64115822a01826b4c5270a8d04560618d6902292b7e1a788268c2f055456f406780ce185c7ab4fb387d202cc201843c9f6306fc5ae4adf9eae0f6456f4faf83d2083a7d6c79b01c227827d5c5cb0b9a22927d4c2d505853e9e38381bf0ec91e4e3c980df0ef53e963b480df10a53e8e23e84811c2d3e862e983010bf13e7e16d8e2c9f3b0b9c57c4f9b85f233c418882111b693e6612f8f5089fb12bc27e84a894bb004452e4f978092025a7cac0b5032d3bf677e80289f27244419a814e9f2315942a64f8f882a15ca79fc0cb019e12aa4adc2cf154923460398f3e91930f1c1a2487b92b62324180887a919f085c46783b911a13e362e68d069f17008c0824f89818e05127c3c1b704393e1601680629f0701e437a4f8182963df60078f7c9eff05cc0a54f7d804a0daa7bdc027004a0a3443e4f7998fa0aa465c4f77816a05a40ce4f7582d239c27b9c0b503393a2e19a8e8a9ee317bc1214f6f9c36083a7b6c55704853dae02981e09ed33be401480eb0541350e0808d429ecf170425584af06863a2a7b2c53d0abd3d365a782f71e993d8e0ea8f5e9bd70bdc6f54f61859a350a7afc2cd15493d462718f5109ed3d762f38dae9eb7014c78b4f5982ce052a7abc33106e90c8619085f28da309fc17846ad8d5a1b427aac5c30b6a0b1a7a9cb9b0a1e2eda677ccef00c91ab6003848d0d593d4675481bb0422090a7a7c09104913d3612f83289e97156c23485089c670f3c2aa8e3315c53d260468ace9637156458d4f47872200cc0314f4580a234e40834f43808601b27a0c28705413cfe05e8dbe9e7b111c06e845e9e7702a42b94f3980de01d41ff4f3796962aa41fc4f3582360b1a799c49f170d3bf67798efc9e63171459441f383e60b2a162c5c30b6a0b12797c17706113cb625484af15aa05cc0554eeb86ca3baa07bcdab01ee39d2795c1671a990526028810a81d3052407481649e1f3c3c4b14f2988a60d12793c07b17653a662ee8e989e4b087c1234cfb83be33ea537c2170f8908ae10b822a896f12dc585460f8cb229bc3074f2386be1002790c2230621378e1ac844d08cd2f5e2ec8bd6992705ac781819c98b7324c6f18c5a9e2f01d478b4f1f8cb2053c5e986469e3b12cc5854f1b81ea067222cc14908b13a760f684ac9b8b027474e4a6f9aca37141128656807300e45374f1982de034408f4f17866a00a278ac3d109d20cd42844ddd9bba27fa789c26f049137764d689cd1bba287a788cf010f5d2f4e6b28bd2922324440a7441188220e1a77fceff0ffd3c3e49082f9117d3c3617d83129c0b0a0c7024bb1976232bc1c68cb29e173a2c2574147828e12aa784cd79079d33ee67d8ef91e113bb62ed8ef30b8d3b867708eec9e1303bc150485f85f6217a783c02f00c53c161998ef89e0702741844f01900e085c42c4eff94b2085c4904efd8bba2f5a77dc0ef00513be6142828700513bae1ac8eea9de70a247794ef78952353277ac47908da171a779c28b00513bc6203843a836b06d40a74eeb82023baa777c16d1ce13bb6466830110fd3bae6fb82a3050a00a2774c91b0ad62452773c10105493b962ee84550516171a771c5fd1aa6285c25a8a2e9a9717746a548c381ea0a9243ac8c3060221d2770c2fd05f621ba1e0c49f07813b7e08e8b2e9dbb0bec17749cb9356106c4e54edb819a033c2e34ed9813e02a40ce4ed785f62e3a22cc45909552096412841b10393b560ff829e9d9b) (ReplayFast.packedGroup 6 0x1b260038a848d7b001c67e40ab800e02aa014c00700511ab60038cf48d5714d43964691869e1c8a347cc2d0d5d19fe2ae8b548cef09a435746718b9e33da154c55d011a091a0f1cf990afd029629a899a81371244395405d92fa3b144cb405b800e3b3a02cc00701fa3bea02bc0231e5500665e58b76800f006424480070032078c25986ad00ae017402c85d508fa114435584b50d79015e246801880370e34646401980320eac55f40198cee082433b801903fe1b6200cc68f0b9e026c0dd82a5014a006433b8269043a006c3648317063a016c02b8abf07623d7c1c4805d0d2219fc7bc8c3305522e6c640867118f519fe33b809b04d2016461d8bdf044e19fa619cbb3196e19c465d468f957e14fc33b81ff013609a434786d980b2016c04d8677063a0b0461986908dab0cb41a846c9891e2afa360c4d9032d19de33b83b1157d1a0e2ac90188cef2afc04d8f210d063f9c16a869120be1b5482e868f0a6e1b64270906109021b246e986c117a22e8433b50618daa14dc36c83471bf5417e29f8abea0bb2afc790809b1fce0b543488b390d053f9e02d8057041e14fc29b81bb0daa2d7436c4f218a7e14dc36a86d901360b6c02d8057041e06ec5ae4d458c0a2bfa678c55515fd1e463c882a2987f04043c88b068f2b15547f346b3842e3aa2343c10108cd19c60198794813719c434380a50d66026c260819c8f23171423346bb8ab62bfa338c0070d76179433846b9876e2b2235bc2f91e4233c2359c671000e123c17486ba8d5f02343c84687890e1ab2338c6b30d5e1a1c24786708d67029404d8121033a121c357c687157d1a8608084670b8a0a82343c6a10d0e016402d800705820bdc02b853d0a8a14d435786b316ba06ec6a2820e8d0f150434385450d4230fc00386b91852159435b4c3f8a8a30fa343c5450d0d1a8e2ab8dae8d431a8424686a29d2b014474a40d78896035a6b4c1f11ad1412e825857ca0b70f646f046cd80e21b3282cca0f096a289a82bc079122d41561118be4a0a733d42334efd869e0f9274cce991df921de5138a4f1496291c43b8a0ea0a302ec18e82788c4b18940868508a09f10dc2cd4c1b98362eca4e0ca2d146526be4b489af069a2702826c09d01521102825c3d70a9541260df8a948e0b1ff43ff8b8f0fed1ba63bc86e901c21c12601cc03122d411e0b4811e91ff02fc22042b991fe0ae2549cb8715263d5a227c5c5089a113c75f8b0682770ff409d83f8a08b02342ae8cbea08707447f450418ba2395281fcd470ea5280629e8a009fd710847f5503d869a37ea46fc85f11bd102620484408f2b0cb4565478f8286372a376c6ed0f1e1e5406d8832a077007408250398286286281bc0530a0e23923bac1c3039e00a237fc7750e82038437f4e478286391a81ad0350f271e4c06e80db106140d63a486eb01c21c1a7f8cff10edd3a4613f8e9090db084c627886ca06728bc51a8e35147940c60fb88f9048140be41380db0f152b4612c825518d909ae1358fdc90f311cc5688b0a90cf219c43c46d185f61b42816c5b90b6216fc2e282369c8b17347224fc1878e3f02712c39b1c4940063029000954704e45514f0f82d23c3a307cd810c1d3f0e1708fc29edb09bc7b6502b805a01927bbc12b1eed3c4e2ab8f129fff058c7ff4fdb87663f6a03fc38b00fd3cb62288f2ca053155c7924e058b9e3812727c2891c9d0ebe2aa83aea0470ccc19e84669c4b10147e54ae9815e2ba21cac39514d1135e05784d69a8311ac32f4859809e3502337c04d066a0fb41b5431f863e17ca2dbc5b70cdd19ae3358cc884c7098c2b4857e90af355458648438aae2bfa22ec34d08ba168427a481b90b2151440d90231086389455d88569b9f172c6e750278aba2bfa812c4e71635408e24488589c47172c71150218aae341a80fc141096d40762e68b1ca037156c1348ce694df18145374fd780a63f5c0f048ff91fe294c2b58a5691ff15942b38a508573295452d856314b105d60ba82b911fd051e25e8146a033181c6d750178ace15f2804c46520113f2e26c86689cbb01447e54d39817606723e6cfc515651ece6d08a7e85bf01442328d3902150b4e16984830f4e03642d287cc85a715043e982d30f860b7c7af829f050a14d472e825f026a3eba169c2d30f661eec552c2f906250b4e1698aa4a02b17842f950138ace17f2808c4e11ba539762a285350f9e39743eb500f86021f02806c56b1d3530ce62c8c5f055230ca4b6c96d12f60d2c4d8500b876210e2782c4150aed2f363c684f11a760044082415180ba3c120a5c14b02a205cc2544bcb979a0f645e5500980a230dc1b6500780ee089462d482d8022008c0834703853a33fa373c6e7105a03740708702905b1d1406d882ca00b02bc04a4fdf85f20c044964add871a2b72565cacb1fbd2b7656e8f5683370264050819a9a9707946a55003842e39e2617c0cf185d40062ab8c429fff02bc02480909ffb173c77c89110b8d3fee013821c9ff32ea4653839119453f6e09c8fda9fef0b844614ff586860f42505c555163928265088a09141530ae2ab81cf18550d861b0846690533d7c0278f608f231574124478d804a004c08247798f1a037406f87788f1b1e4406d882e8eeb1dd43c680db10511dd606e80df0ee93fce3fe87f1083e1f627f8c7a301b6216a7f7c5ef0651))) (q (q (ReplayFast.packedGroup 6 0x424e26789c6974b19ac22340af815e2e9239ec41b08421cf2848cc71211f092c636463b8a6a3eba0e0c63b0381423663e838f1901422e09a82a4a1130144836508780a20db244ac58f09ba2252842c3670cd5420e14f82851f5d40e66528ca3071a2ea2129c25304b6096464f499d93ee0d244e3401b8036267206ec0dd1171322e3d0891b2072286a5d1c401079d2e7e54182a4966f15641ab8b3691ff101447f4b9d8fc6380c3fa499d97462e741c58b9e8037006c1c8838f1915006e00d8c8e819f00bc0168916815f178c4ce408f815e173c047810715060a1c0678d3b03fe171c307c60f065138c66c6832891c710842c1466b8cd638c44718bba9a6711941aac3551a65152666a8ccf0a92325a83ac35f087141962ac8afe9eeb170c1a248ef8b8613b42778f7505411f7647782170fb926764ce89aaa0c7085c3f14fbd88362722718ce3107162ed2444c9ab1112236c6f487d29e2f1f6c4ed86b311d910fe05e843e9a230a7c150804f1a21397615c8fa09bc7141c83a829e946f133c4b5468380a23974012810681bb29643d089f70eda037448d84610f1e0d2450d89c70bce1a0a515cd2d18111a5e34b82a4920b2aec4548a2b120a419451b40af84d23c5c0e680af15052e965d289a688d32c445bb86dc80973f441af9062800f11a47e8835f0ab2378c65f804b000e3ef4047809f01660f4c2214f0b88963c2c19a84ae99fb2db41dd8cfca0ff08dc15440fb8aca152a076cfd108d22c6c07680fb162141961808b8e848f01cc037824699cf097c673504f9622410a820c34716693fa604c82789edf0d7c59a4d339a660a82785c44b1e16148a7b4c3071679312e6258ee69e97139c7224e738d423f541ac8c2c9c1311a458d8a4981fe03c45884a3f97a230cc704489b8a5a07442ad853f1edd225e44c889b113e410444b4779948a28fc71c8a488e8f0cb4565407980f239ca374c6e90ef21d1a3dec26d0aae3dba343c7bd041d113e22786869cfb156c0e88fe91e9639f427480ff1ed1072e0ea81ca9edf090c12487bd1edd3f7e58d8fd120ca11a2699c5c51a653e762dc8fde9797180c82741cb97963f540e54ebb88663aea759c6011f3911362268eb2808301046d1501d8bd63c92020c00f014e179c02080431dd915c6209857095970e3c5654add80662b72803c25f200d30b6616907a99e71074679469780a22a0a048c26905b61a540e68537015e2a0c16d82690d2e02425e5cfd517950f362ab901c815f01240219031041d02461348f1705b607347738103079a40c405780909d7317642e18eb917bd3ff610f82a88d2f073417688f9079913f62e2829920fd0f365ab81cd041e386c8168696821f13f41e680a9021e3ff21b7c05106dd3e061a6834b0e6d3a8e0548f8083b3173c0ec8ea291c30d341a588e080ab022402a4c4b98961a8275cc3830a4d176e14185db059e079c16385cf02363ae4579508183a60144152507f9d6634ca7a6cf7515e60a92699c2851eea0d845ef48c98aca3d342bf445789be170c69984f680b70b845ef805a86ff3cec7c78e5683bf13b41bf835308ae232202dccf50046016a0e5c101187e119c0ef81ca9e9f13b479442dd83a60b7243dc5651485070e00881c31e9d21a6434887aa0c717048318b10a0f341ec0e981c520f141f60a3845108b2395a83dc29f054a03f45ef507980b22f7c150482d850a20b26efcddf04851ab605782448397072c3564fdd89663f7283bc14305e93fde0ea8ff6a0eb0d641428f749de7173477950739e760c32838c109122d41be6f4890aa0db3b6c083506b83aa256a834c55b1a0d419e0eb81c70051419627484eb1ee910265668408a0c703c42334ddf9bbe0912830c435085a02aa554caa907f5417e69d8edaa0bb34ec7725053836e090a80cc44908f93ff6291840d09f9051e22881469f032cd47c0852289fb112c27e4fe78086119a7efc5c5056e11f27bac1031ee93f761db8b0c9f3305dc0554f7b859a350a7bccb771e6a04127bac0f300513da607880289eb703c40034f2d860602aa790c4531d7d3c76043836a9a7f0c04749444f9faa113a223c447111626b446e8f21130a28661808d3f09663c7450c4f2191ba0c042e9847f1caa263278ec1410a453c5e16d8694888f111c4d6888b11ba0c042e98dcb11bf050478e85fa8b4f15940f14447935a25f44cb888b11ba26142e98281088e169c27189a491830824357487190be21c442f8fdf1181217e46f82f910be223232fcab30cbd3bee54a88dc9df30b9457c4ef388923afa660c09f015206525fac2b3041d2de624f8a92899f3bcc26783d907ae2fc2267ccc107ba2fd200cc019099e0f5c1ee8b789de72fdc66783db19853bb679581649dd73dec1b54ecf9e323dd2416c82d05453b0613980aa800f001c82946cd800e1b3274cc0071d3121660038858889f001c2274775800e1dd2135c00704d530be0038c2e8777001c1dd4ebf800e3b026dfc0071ff9255600389549b2b001c6ca4bdb800e2f6a6c2c0071eb535d60038dbe8efb001c3be4cfd800e3bb2588c007162133ee0038fdc91a3001c4684cf5800e3da261dc0071e5930ce0038f16985b001c67d4bdf800e3be25e5c0071dd52dde0038ef28853001c2144af3800e3afa345c0070d15129e00384a6957f001c6ba4a85800e361236cc00715e5) (ReplayFast.packedGroup 6 0x23e262808e81bb29348378a44811f28944e089070fde1acc519401985b6023c2df829f039a0062048c379121d006616d80190c0e023c2df82a11b26183c04782db0b7e3b52047c08f1ebe177416d828300323b240c8828308fe3442047c2db0032105c0c881810e52037404885cf14160b740ea81c503a614541508c2f04a6225400c82db0322181c19484891b5a111c7a2801905b60644303819308fe041c04780251a5619aa28ac2db0032105c16e81d303aa173c06e8a0b0322060439480910af212242e285b917be425c48784470666355444a8ff8882f09d406ec0dd039a037400c82db0cea06440c08729082e0a842e285b9050e243c24481d515e60e0c2a344178032105c33a80dd009e0b6c0c881810e5212240ea81c5185e151c129c5d904a5105e0ff80dd80320b6c16e826901b90b7634e829f0b721714152908306f2094e16e890e81bb0c7416d82a51c960a7c142821d0032064c34e82870b721714244819106f2060448780ab070a086c5a583810036385c0f48f4d0a8e03741298a6c81bb0fec16d80190912037451b401985b609c400c405b8bce17ac0a78f931745006616d805b0922175424180191ebe0a0c32d401980b6150416d805b0baa180400c84170a2a1a2470588791bfe2afc718451585b6016c30084830922006433f85150eee1a5a28ac2db00b6006434e85d50c0212446968c091b1a0ca413981ff157e2eb40cb82a5053e355c2e28d6107f5105e29a805b80b60a0c4148f611ebe006416d84170c0a33c46898f40882f105c02d906b0a8d105e299805b00323d8c7af81bb0bb601bc03a8099014611041fd834709f61b5a02dc05b0f2a00621bfca411b1e293a0bac79d141e24343c788b08277322c45c40919b8619d202dc091176200640ba805b05b60e0c09d82a505420a1c579413b80b604ec16d82dd8b9e076c027829b038a145485341db8a3e083a09dc05b0122006416d88ff03b604ec15282a10c5e0a1c00d83fb06762bca09dc0190122016c47f81db02760b720edc00d00de01d433a83fb03b6229216ecb4b04d2392c16e81d503a622941fd904d04350b765a582db053e0dfc00d8aa882770b6c76a805b070602445ef82dd0935016e00c809100b618142aa8f5d05b63e7c0b5849b0b5636b425f405b81221a7409d801909360b7402d8b7f06fd102620b80aa86ff0b6c59b8546827714cc048801905b62fb40e281d306fe0a842e18bdf039a06ec29685d903fe35a4416840920e62b347f7813a905b3f0429683b710ee36e4351d09b11710dfe2e7829b0d4505d61bf86748123024400c87950892121416d85cf0d3a34cc23a869b01e620b40ba885905362aca416c38311dd0dfe2ae8db6812300643ca809116fe05d67ef85468123121400c82db0d3a34cc34d80f302061e54048837f03ee1764515857102ea40640bb830c8ae33fbc6c9840086ff176434e8449090a0dfc22b401985b615c47af82830bba006424884830cb7344476440198ae20064835854720d63d7c0dd85db0db636e436b45718cb60b6c2b886010eef07fc718465b85b615c400c8483092220b429e863b04d2157c5aa45718cb609cc5d2857103fe1a7416d82a5053e0a1424d80f919ea0e040bf80aa8ae3196c0ff84490eee2e945a5865b04d209cc04a869d003210e416d85cf053e16e400d85711f0e424c15c854918ce32645fc82271fe52e965d2865b03fe2fb616d8d15054904a6094847c974b1ddc32d801905b6112424282730d3a07fc2a382a5053e378c08185b90b862f7c7948c3d079221e405584bd20311dde32d801905b61ddc34e838311de07fc0fb8571054a0a7c75c80f9093523be4778e45050e0a147a6477780321ddc21c82db0a5a0d9c5d247778cb607fc16d801908720a94232852d1749196e00c865b0eee2ec668a81710a8d2dfe0ea85468eef1a7432d801908720b6c68a82a5054205c40e98367088e2f7c1c1866a8d4730bc75f80eb0935196e00c82db090a196c0b88d2d0a8e0a940e9869d03e20a842b98eb88cb7006416d865b050a0a6c10781e90032196c16d81030d3a2f7c21c852d0706111c232866a8cb703cc081869d1aa23bcc2a340198a8209d400c45ab9a2a0a842e285b90b55115e2ec83bb0a4d006e840815080330b6c00c90951ebe0a0c08c8f408033181416d832902d615e42e78d2d032e1b6433480990936112484a8f5f1ec220a414185dd0dba348c2328ac701e623bc5888f671fea13c419f86a30aee359419581f10032006c22b877718de31dc63a8c6b0cb631ca3bbcc8d19222b74647445788ae09345bf8cad0eee32c25bfc25b159600b45f64457849a32d46578add1965006e00d8457071e0e445bf4457849a2ec200cc01908ae270a84ac60505b638c27fccff9212a31fa7fcc24d1ff131be1258c6e9e831774764472986f23d0408f47278e4e1cd425a872890af11bc42b4c3d987a00941e84f4588ca3d1266ec5151dc11cf6854873d071a0e4466e50a999b22f041c78cd6a14f2f5c7908028a14b00941b643559faa04041aa50a38ab236ba850c3ff010a110284fc4050881427621c83c318112f0e4d4896f083e2632391c7310e46107c394473d97860e2c5e247398e7a1d6c20e8738a13729643d0891b0f1e286a846d08d173542660918c44a12f071429981e8a12b31ec64087771735)) (q (ReplayFast.packedGroup 6 0x10243ee866586920d344e1440986960d344d941db8d02085c34f40f985b6123c07c41299bd2291a07cc29f050a09ec16d82a501f203ac02c8487025214ec2238b290c1e076a1e9c90d03721fd2178c3d30fc5076e16d848700b20a9414f85c50b7e04a429d8447165204e413d80d9060e173c1b381db05e2050473b840885e30bc40ac87808813299c39e41db80b20a942438129165203646ee813b0a663b8c2b5868882530b6c1528139053e0a142dc85c501f203ac02c83071652076c2d58665085214b459b84091c3204a2332c4391976196e6758bc283b70b6c24382a501d603e414f828500b22ca413d8307088e076c307c4290d4605d45ce8e0307a5076e1528139053e0a1407c805906ce10e439e85470706076c7f48cf4890f121416dc2db090e183a2d0c5a109c2117c317c6b513e5102669784a285b70b6c047806b0c5e08145cf43e3815e32f216dc2db00b2028404c819487a727dc0dc88f285b718bc02c860f07c62d5c0e686950b8a16fc541869701b2004c0248cc109b2134426d8ac70ce212ac1e9848905b610221f1c62f00b2183c1f182a5054207540e984890cca38bc26885c5050e3d6425585cf09b616fc2f985b909b23304223890f02a2196a332c1690e51196e183865b1652199232dce210abe38cc16d87490eca3a9c3a943e38cb60164660862f0c1e0f8c0ea86bd053e2a0c2dc80130a5a0e1c04843e38c1e2b1c31784b71b26136402c8307088e0f8c59486830ccb0fec69a873c87c7183c563862f096e136402c8cc11b260d9c1e782db21261d2437a87650e7e0f8c3a9465f88d611d432f465b8912183a17cc4e109ea2a241a688e1111e0be4497463b96520ae465e462f88fe183e02c81988bb7173c0478e1b016e006a2b8c09d04f1128e13c8fae88533f0474e802880b3016424780188607287c18189fe88131bac81f871685b7133c3c589b31e7a26e202cc2db00b10c0e79e87a485b7121c00c40598032150c16d80190bb607340ea81d300b23d84150867517be0a1c18185b90b8617141be83ab02f6062479483c901550c0e2e185c50a8a0df429b82b907563d6479483b70c1e12ac25984c52065016625180190bb6071402c862f0c7614dc0e683030bba04042a2829b03aa0b6c32d8ec905ee00642e7847308ee3bd46c584f10ade00842b88189085210222b8c78f057215c4382465b8ade07fc6cc463b80b217742ed829b05b607c4161462f80b2176c14d82db0bba1a9432d405980b2128e2a1801888e3058c1ff40598bb61ac425181cd0cea071402c829b0b9e11c45638db08ae315c451d837e88e3179c7068471158e2c2a2b8c62f138d13262b1887a8947176c0e981cd0cea071461786b100b200641be81010f2a1a7414d81d503760b6c2e784a3122636b4264866508fa16d43f744c9891a0edc43b8db916ba2942251c48d185e0df419485e902f60de426485b50b5615c47948353094618ec4e687d91126271c6f488e88ae30edc19a84a3076215c2251c7f31d6e27344dc84a313651fce4f089bd144e404451744c990fa383423e8d970572081426447ef87563ca23f6c9131b5a199423e47958a6e00623c7c9c91496294c80889fa8eef0d3c4fd46b5912e277474989d08d631a7416d8e310bb6075435281d3020e17a42e786b11e7e11c483685db03aa006429b8d3a8d6338c430081bb0d461aa66dc81748d4b120400c469d83fe176a344ca171b3e27c20bac175149d176e00c83b50bb518ee31783b90fd6283c7618a168c5f27dc5289011148d183e3518d6310ed176e00c854300320b6c14f8f5f050a176c107853703d1176e7af801904d214dc12f85450bb50f261e183c91879176e15c857f0b571ff452b891f117a37a452d4171873e11f2047cd6d00da010c152401985b6006200dc2370481006600c82052116006600c818d0036006416d8f611ebe023c0b8447b8a82126a0b8c1710a82006400d82d105b6350c24d417180363d8c00d85dd00320b6c6a182d1050620a47af85cf14ee05c4010806f00ea0264051844107f6126c29a847b0cd61a9435a86b120221aa223dc5dd03e211ec1634171803620a414185dd00320b6c6a185cf14ee3d7c83c85db156638342b781ff03e205c405784c9999a2efc6628add19a1105e4cd89a3171e269a0b8d039049a2f8200dc019031a0b6c00c801b0b7e0a8414f808f8bd2058c0ff860e80371a7400d80191f86006c00c82db20f2073413480271dce105a00dc01b0a7a006c0b8801905b6006c73980f50935006e00d854105b6006400d8185011e126c150827b0c0a1a846788e830282312c52387f51b822432047c019030a040424d401b80320b6c00d82a101fa03bc0478675099214562e785471e4241e200dc019030a006c047801905b6126c264c601065205ec18644178c76126a00dc5b90cea006416d81010d420d5400d8e831e3240642598483088e006424182db0d420d544558d71099233ac4e4408f83fe023a16ecc1b1881037606e87f284a7229c4808a230fda375c51440dd81ba22ba047c27505b6006433a8ee7118641ec24d853504e6023c1c0817b1f75023e16d8019053e16e477388c3054a126c29a85c504be0de423e84b3011e02bc2bf88891345023e04788e304a60b744808a2114520c0480942dd920a28b47018f1684a722644538e031151) (ReplayFast.packedGroup 6 0x37429d8541088e14cc18385cf0d4203d412982f9069a2d4453383f90676335c39e81c50a1e07f464342f993ee27c42b589fe84a7336c64f834d04a5072e075808f0252016403d854301ba14ec2a084470a660c1c2e781cb066a0ccc1b3814f1dce299c10281df1896293c520856b148d0b4e774892083bf337c671838f178d072e35080f5081237ec0e2ce0114a104a629981de81bb01642a08b28811f023c075802700f60be47fd812900b20c1c0e5835306ae037403d808f01d6072c094835306aa071402c8307197a02bc22e83408397071404780eb004e01ec17c812900b20c1c0e583890a8a0df415c8cdf1ff6327c77f83d505a63384549849d1dc50b4e1e38ee284a727dc83188f2839703ac047802700f60be47fd812900b20c1c0e5853d05a6037606e82530cea10842be84c9129e1de445642d3838a01641838cb7038a01ec04780eb004e0be409481cb0d423fec1a182d30376105a169c059060e03ac17c82a502c60b4a1a1c6a100b20c1c1a68cbd06831a1c5f48bfe867b41346cd41c582520164594853d067a0d1c0e2433d80b203ac594854510e214f443381290d420dfc1a681c485f307347fe41c590ce37ec434412987060164075807b011e14d4594852d0a6e111c183812906aa14dc29a8013004a008422b849b03e2230a094c4ed1e5214dc00980250042427439e81fd08ad023e047837d01d601ec04783330d420e0c02c8307067a072c29e834105f20714094814f1f8607345ab85b90bb61a5429e86a1087211bc2548343133226244c98967132a39b44c0434381b218bc5048d9f13ca27ac2b389e6838b0164075808f067a0ccc350807b02520e0c0e5853d06823f0c34a80d9060e053c0e68b570b72176c17c830708de12a41f18439060e18bc22e85a1038a1a1a1a0c0eb011e04a41c18059039614f42af8307029e173c80a426b984e2e0c1c88c24811f016403d8307011e151429b863a811f0164183826b029e01ec07585cf0686072c29e808f06ce04042f086951d41023e135834116ae023a1a0c5c51ee9023e075807b0686072c2f085df0d4214f421c8059004a009c18385cf043a157c5a282f906821cf4102867b011d0d061838439015e0d046718cdb193e199433a8e3d07ae233c3e541cb8a8e072c7fb849a868714d427683ef0a5a0d9c20981f11dcd09ae1a1854504d50d0643884a284d703ac1a083d316ae073434a8fc30b7e16e42ed8341187a0f240a3907d04d6083c0b1903089470c1c05786650cea358c66d834f12d50f4e1a1853d0abe009c21c853501d60cd4350834100b2009418385cf0bbe17845a283cf05f2023c04f873d094606ec20b867486870cd41a180eb00f6161429f805916521a8419583070a6e0ae466f8cdb07a60734634803f076a402c5e38acb19c50f4e59483d301f1161602c8b29060e10e41f782b919be338c66d838b1785104e00980250042115a047c0eb040a230c047809d1a5e395a1f7c6a10a5a17646b488c3093501ee075805900f60d1683c8fd31ce901ee03d8413070615da0efc1cd1f86150c3de412980ea0cec83c407b80b20c1c34b83ef029e01ec2aa858681eb243452788b102521fd203dc68900b20c1c1f7814f01d61a5c0aa86090ce236bc8518d650ade2b345948279068a0fdc1f885ab0b0a04845ad80f5118617141438dab1dda41e425481df0966111c10288ab084232746558bfb178a089403d458581d61a5c1aa80591cea41e41a9849a868b03ac2c28b5b01ea17142e18dab068a41e22c2c0eb00b239d47a7907887df1a5c1f7854101d61a5c1f785cf0d3a2d6c2df85848d3b03ac34b807520f20cd435083ef0a86126a2c3c5871b5d0fbe075805900ea41e41e380250ade2b3479d83ef0a6a01641838b290c121a746d743ef87de3c6c776469d8b7e14bc102829e8d2f1a5c2a086890d2d15d604f85748d2f016434b869d060e053c2e785848d3b1a9424780eb0d4a230c7fb869d090a0d9a352c0590d2e03ac73a90790d4a2d5c0e685c50b863b9c1a283ab09351a9602c83070d2e053c2e785850ade14dc02c8609060e1a5c0a780eb0b9e126c0e58ea08d2f1a5c2a086888d2f016407586971fee01d483c8335081e0c1c2478447165204f4334873c8d3b10e422382050cd51a5e34b85430a6e15ba34bc0eb00ea41e419a86a1093611ec344c5350add1a1e4fe8baf13f119d64c889951332220c71c89248ccb25dc4bd897f124638e4440462f978e336c1c88ce28c1f27ec2b289fe85b73efc12140eb85b603ac09b869489ef102433289e8890f02b43434429965203e220bcdb909f613dc20b834d09c227b21e9c2b9165204ec6a98a5913fe369c4e6437f91ea21d417d82fd10c503ae16d848b01d50b4e2b780af05a631a464f822717f90be6438886705f221a20e2c4f512da2e3c3178dd3135d03ae075849105b504ee15c8a5512b230a445a40f9921a22c4523828107a503ae16d848f01f2074c0ea81c50376016424382db088e2ca4075813b08523f0400e8cf4827704ec0ba8b7113c227fc44e89d71a7e23ca075c059090e03e40dd81d5088e2ca4075860f06fe291a307c40916ba356452840eb8a66016407c81d5088e121c0e981c503760c1c16d8b290b56087433a860f054203ac21486a90275183e594827b050e183a33ac367087233ac66c8c9d133a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef44d4444f8842405a214c1e71c51105e02781e088270a246a5440990a2206a1f7c07300de09121f1c20b040a1aba1e9c1f111f23db21b6c00d00420db479c43c9815215da1e3cdb910350f0e12188f9041d0dfe45d902a817302e4036437d97a619621aacc37029232fa1a9c3ab07622f4205cc0b91a910d2652e8f7d17b50d160a184a4868729747b54215842a3c92181c1e709e10be639d874306921caa0efcf8103bd07d618480a9060e079c2bb8d9903ea361c13842f180aa26ea150c1f12061043e0aa86fe8123112c249810f01220a82177c56520950b8e2b38de685c30d3c1a5897e85b7147c7ce421580920852169c5bb0a110b3e2e08a4908cd0b0e1b2835908d10a9600780ff1dd90a8e1928319029e1aea150c10f16690a7e20a859a853309a40c2889a850f09a46cc40b7816e0922142c55b0491043e3c6810e84d73edc5464253997232ec1c78bb2842b087c16d41ef90fa07320eac75307721cfa0e6cd231571072e06c80079ede001a03dceed00f63a0a02cc04d1e49015602a895b03e201542ee8283059e016416182c7023a0c22079c1ef01e601b20e0c09900d902460488f7d1efd017627b805c835322cc52741758eee27220a8c7f91c021fd209dca5d10fa13c207cc7390e4503d66018c0081e73c0c16140ef8902151a047c4e10a2501ee02680f480ab015429d805900f6023c1718b28811f0c4c02a807b05c6016443f88cd050203bc04788b681df016403d82e312a61f24466896300aa257427182170a9a15ac299895881ab38545e5405581aa01ec171805900aa258452d88bd057230a202ac05900f60b8c02a81d501aa03cc2ad80ef00b201ec1718b2901f103ce59480f3039504a61088e78820726944b783b9130903f61088e9a81f30354079cb8f027503562968054811f08441774055811e016403d82e305720c1c594856f00aa03540e68c6904420e2414781fb041a32245e3803103820192077c92112c63e6c45f40d5965235ac59480f301aa2e3c3fe8961117a247c35b8b5c81ab256452988b51d8e1fda047c53700ab01ec171854700f6083404780d501de073403d805504121abc23f836681df015404780d500f60b84104820303f603bc151847f06ce0a1c2e185b90b8a36ac07c81510a4e3cec08f890e81f336ac0268eed02fa062c25c80aa81df173c14c810101fa03bc8438021066a3c7c790405581aa016403d8055039a113c171820903f61abc1838447165213dc643824d1951015606a808f01f2016403d82e3040607ec26c85cf054616fc5948447060e36ac39e85190206015475c41038abe085207cc07b00b20b8c04784d90532173c1838447165214bc0d440f38fea03cc4a988b105fa293a079ca4b1a4e254a06ac0d508fe023a06ac08f09b2016403d82e305c2023c10181fb02520a8c2e1844701f230642b080f3096e3cec06a40f3965205d408180f282eb1d944f48a0f1e7a1e7207cc07b00b20b8c170820302520a8c143828504f6111c594851908ee0e0c0ba836711ca013407c855d1e4905d62238b29060e18bc13580dd01f205d427b8bc1024631220bac55d0cf21004045802881f30bc422e80f88207040c181412980f6023c02c82e305c211fc14c85cf0d060c1c2238b290a5e337426c873c820717e422e85d3113903ce3b88e810e1d03763b6876f0aca1dc2047c07b05c6151c03d820d00f60b8c02c82e10406023c24d8609060e0374094867081bb037427e82a308920c1c2e7829901e6040c06e8b290a5e3afa047c07b05c60b8424d807b03f6080c02c82e11bee023c0ba8101187e3f5458385b90b86094c0a88857010e3bb2129c52703b32b3479d819c82eb023c03d820305c601641838447165237dc21c844903b21e441a3809102e907662ec852f0b9e0a640ec81a999ba1cf2047c07b04060164171808f160e16fc2e786091d41023e304855f1886111c35181a91c020d2c04741df8e4a1a4439541d38eda38043b241cb8ffe296449089631c7622fa06ec0a301b905d67bf86a31c0205d20d4c9c314961fd4679895281d733941ff40919cb23a2c75186c4811f023c474407b8122150c02c80eb00f6173c048848916520c1c0c38603035215545058c4d08662d140a7852f20f20f0c70d8ae28353016403d8489035207542238b2908fe0c1c1b384f7196d03d607a8eec835303ac03d80910c060a7c2df8dcf1dce150402c85cf1652282c58e81a904f60c1c21482f10a860a7c2e285cf0b7e16e47c385411dce0d9c7628c9b0b22092c654409180f61224048856f00b20c1c31d40f5812602746a640dd8ae60372048c0eb01ea0a84077829f03a614b45ab85d900f6122402c8537040a072c05180910a320372048c489012217042b98d6883970c1c28a8129965214ba07ac07b091214b429b844701d611fc07a90790db61b2c70186d681eb03d403d84890a5a14dc2e185c50bb20e0c6b48091054903d603d8519091617142ec890f050e3cec08f407b81d6016403d834481bb01cc18386db0d021a7c37086df16522d7a047c93311261f6471d89c680f7023c03d8059060e03ac2e785430a8214cc29d844701ba04a40e5855504a60d1c19a833301ea053c53383fd010a0be40ef82d31bf61fdc5288a551bd222d217cc2051186002a129c08f0396155407580270252016403d8543043a) (q (ReplayFast.packedGroup 6 0x35921e2cd7705810ce61e2835302d2048408f802308560ce463c442b82d2047c00e831d18ca2a121e2cbe7006e31ec1a984190242089457d8afd00162e6c23b846d075642341e2842515a231e2212c16913420af423f84ff084a0f541b343c58bba2bec57e82368673095410f8c6c866f2e6c016805108322bf419b8339066a0ccc7028c7f18fa423430b8d3086a700dc63d8121044a002c01b8c7b041e141c0298b9b06a601545f38121044a0eac8048c07024630d40b4842507aa0f641e2836a884b00b403286150c4201f470e81550c950d4e20c8121044a002c5cd908d041e40dc23282bf980e086e091842a806f0484112803707120e2c1c88c7d173601b4105801318e20afc1288c84806f2f9c26e803704be2e6c1ee8fe10c2a187431086411bc21094110857920a231e412e857e806f13745cd8c7117ce0d4c1ee86231bc200dc110821a89bb2f9c26e8013008a31641ee83b5041631c401b86230c4e3684320863d190a0afc5ec8c7c89bb04841128a7280ff08940058c7b08ee0ed4102820b18fa386c62c8c7117ce08a403f44d580aa0422197c32f18fd131e1968fcf06e90d562e185b908ca4222112c355044910ae23b8c3487c70f743df8038878b0cd463f437f849e31c2164cda117b1089604f8afb15fa089463e839f0cbd089604e809f0db22f9c1f18c7f078a027404f86d917ce02ec6388225013a027c36c8be7016a2e6c164837f1bc10f8e05e8c81017631c404e809f0db22f9c05a8b9b0592089482d8fa30c45089611082290437089410d8c58878b02f4640809f07aa0f747378c7a86a736cc81542c98592027c57d8afd06a631ec54e8cdd06ab0d5405d8c7086ab40b48474353817a32041c880b517350b2605e80b52119086e0d58c6c83eb138c2a541c98a6a27720c5c18500d9061e29a85411d6615bc143418382ca084461c417d85f61a5a0bccb77059103a62ad85bd0b6616ec2df85e70a5a14ec0e8856f0d96015c0a78bdd00b70924105820904e1015e2df85b3050e3664184830703ea082445040158ab6016c0bc818301d205f40e8808d02ca0ff41548015078a015c792417d826e016a074c53d02fa0f8c074417d83a22302074c05b030e14ec7e4818b02f2048404683d5044203a415486af043607dc29680d511a205f45df826b17f105f67a9826b02f903a60468507039203a4822418b86ae13a4821417d97e6143c5f3405b80b605f401380250026136451f417d80aa016c046855b0b9605f421584dd1b0624420bec1d102fa008c046805b0b96407426d851a82fb02342ad83fd00b62e24350817d078a2f441af8d2506aa015c0b2417d831605f42ad85cb15c62d1426a8459039223aa02dc53b0cea3b6404685cb0a7a182467b8c9300b60d4c19e43c98bea131a06ac3c901aa256448a82fb14a90f2606a831312b1035606a8914838b0d3469b40d5838a294c29d80d4838b15e40e240d5838a294406a89f10a862904701899e81ab03540e2c1c5116a397452a40d5838a161c302826f0aae400406a8f0907921b6c51743c98b9a341c0a78dad0aee366206ac5870aae09bc30281c5116a409c2de8a5506021b6c5178543092e03546ea8453079209c46b7852e8db7071445a858714aa0c042e990011caa285a2c3c7f7038a22d45288915050206e41808a54838b161c0c286db038a084c48a41c594aa1b7c51781c51bb2285a0e2c6df038a271406c8f611f4a27c451784811ae2267a0e2c0d91ec23e944f88b35068e0d7c0e28a408dbf03647b08fa508fe27c22c3c05510a6245413f879f0526161c06d86de8e0b15bc64c46ff8db23c4a370cd7d1ebd1b7e24287688db7015442946cb8b9614242f585c68d8b14b42b746c38a0e0d9a322c05510350cbe19783db1a16191403e46bd880e3e622afc465029103d62af80f48d6b00447c546b199aa2efc1c78ccc8c0700a45bb8ed0890f133c36142998a5a406c56b826903a20a6424341dd9352180c46d84910e62006440e81dd0425180e494860306251ab617b8eb28c07236c29e899513560bec4948019103a1244398848312f6037c5f18bd508c2260c3e9860312d9077606f848312f5070600681c0839307740e48028858b033c03141f38b6a170c0f982c48d53403c3db4061819e0182352c77106021c5a351c99f135a15ac4d2405980a60162350c06f00ea0ff234ecbb9177a127c5cb46978aca397c2fe849f0da1158e2b181e28d2b30e46d84689837e1a22348c1bf151d1a2602a88028d0f1bd410b87168d070f5c6f745db8bb60592340c00f214919fe5cb8c57071e315233dcbf316ea0e3c5fb46798f1a3de233ac26903a21aba332cfa70de9196e10d852685e71054179445380da002c7f341db83b61b6a0f5c1eb048910362298f2908fa103425f463b9f721dba317c6ad1bbd180e2f3867e8bb7059c69c45c58eea090227ec5dd09f9025637a873f021240d404a90570dd5170652c8eff1d3629522d5c4ff059d16860f08f6b1c7d0df61be864686c70d5c1b18b768b231e8407089f68b0f27c4070879e8b0b1ed419445758aca379a2a5ce011fca152a075c0eb08710ebe83083af07f5157e48b8c030452303228ac77301b61bd2289ce85103d13f61458f3489db04740b68f3089931e3422644b981fe3a5423344a58516032421442798aea09e2251c65b1472) (ReplayFast.packedGroup 6 0x320419b80cd15320f545b540cd88ee4232064c0010192134c64188e70c5a18d47c4849d093e340463f40c9818e00044398c81173600b430f8d0f00fa31fc1ea833516d5007e01b8c7b044a007a049c25118e100de0aa80030982089401b8fdb019a32041c483e2806f05540008b9b1536024a001c0370762000a050cad911cd00de001848f1902000c01b83ab18f500de0018037076a2e6a01bc001044a0282001c001044a000c63d80cd173604dc01b8c8101433d1c3098d7b1b222f6463e8477186a239c628815d052900de0508037026e000c63d8225019a2e6c01980c918fa0344083c6131af629fa068c00100c50326202847b0881028611280cd0192000c63d8afb15fa03440508c810bfe2992066c1391e85032e11283d507b637146ca8c7e819300dc68a40a1800631ec11280d117c2427c6404003826e00dc112801f00060d9c000849b0a7210e4038c0f91901007e09c800a800701c401b8afd1736000c64083f11a2a12442f08daf0291000e000801f18fa387c694838f00e2014401b81370006041c54881630c3a3e145f3400387aa01c400f8c7d00a200dc00082251eae0dd463f832b00062d0c1f58c33210e018c5f384eb0c2a02843108c5100fa239c0aa8d13186901c601b86811a2a2bec57e85d509fe3b6a00fc051006e2bec57e88a506660da41ea807118a2007c0658023019a032461a810b09ce2f5a085c33300022d2c208894718fe320c473849f0c5a194c1df821f14d9032e02a810c803f00dc028833306d22294065801f003a3f242948e188197032c01b8051114a13fc57d8afd08ea3b6a065c03700a222941998c2d026e042a038c03700a2229403880cb16220ccc1b48559046a05842968fc6846b0144452833306d2156402a86248143032c0ae8ab10032189201bc481006e320411a8483090a028211ac485006e32042328c7b01a2116c00082251e862e6c0198f470c2618546c8860d0daa0d4463e800508ee044c61a40d1844a0e2c1c88c7d15462e6a050c46518f600041ee8be71c362e6c1c88732806f00041128037014203442408a691de2320c5868fdb17c2121439340d1806e08942018481087502861d3803715f62bf411c4037806e0f5422d800115fa3f6c2328b9b18f600cc0508c7d17c21b54321861d00c502861cd840519e2302201bc137090211942f78afb15fa00dc5338c08806f100c2388d2c800300dc5f380a11736000464080d107120e6c1d28c7d098e31ea068c2250242000464084d901a2065c0b58c7915f6066457e904d1b8a1554556837e81a305540008c8109b2048457d8afd01a20574628823518f6299c1d8803717ce02845cd802d000232041128d0d0882320c201832e846b015426c83a508ca402416f8d1508f615645aa833c81a3000464084d901422e6c57d8afd180e048c61a8f0f01a20e9411a86691812155458b423581422e6c6038123186a05a401b80011902101c2018ad31ab60592068c0a11736301c0918c350002320401b8121044a0ec4062c4d90d3603140688164814300dc0008c81024208941d483b31fb6136468e800f01421a6c062c4d90a823434220904d080605945698d4c814313640cb904d0113150434d40378002320401b80a10112031468e8b9a818b000464080a107ea00dc0b18c0715f62bf40918c35018a3c3a050c0a10002320457d8afd046a08e65338438846b00041d88c8081430004049c4d9190100de0008c8102420894360803717360004640812115fa05ac0b48c79186a048c603823b06fd00de0008c810242154a000c0010242089404980370142065201bc001006e048411a8e1b0a8a120402a90350212301a11ac169186a000401b812115fa2e6c09184db180e3ffc6c98671033b11fc08440a18126130400080a118fa00dc20c8121044a2bec57e8181033a423411a90051c5e0f54026842318f61ecc32e423595fa2bec1128121006e000404981811a1208e411e9090833b02b413b8da48127000401b8121044a065c0cc816b18f2024c2cc837e812708940908001032e05a461a816b18f2066401b8afd1736048c6038ab506fd00060508c7d006e04841128163180e08d45cd8123186a05a4000819d012631ec196802f15950afe2398c8281272bec57e8093018b0c84556837f18f1024e02682250125000601b822515f62bf426d85f3000231ec026809387ee2d9c0498c710472423a000c03702be31440b18c07046a2e6c2608123186a05a401780a1083242340628c7d065a019470e8cef0c3a0f5c00086410db231fc213840f0ad2321211ac121006e086e1da8e1a814300dc09080a10746386a050c037083204841128afb15fa2e6c050821b180e3ffc0b18d930aba07e411a833b081634240b38d88824f01240b18127003234c211acd9304c23ffa10dc21b1735028601b822515f62bf415f833302423ffc0b183f71a1202a41cb83551a8100de0908afb15fa00dc63d8339186a08d405080a902d60d4c5cd8123180e0144232830506660e5c8438d2b070e11ac2738dbf1db6157a182c03718f60d4c11a816718a205b464180a917ce106463e908d060a31fc1e2c3351b110d4e01b8c7b02420894005430587b22de211ac35306720f140908afb15fa0c1463c842b1a72136c11a442b86a60c9c19c8afb078a0c1463c8afd046b17cc12a8c6d046a))) (q (q (ReplayFast.packedGroup 6 0x4c609888d4827b0b5457c413183ba265c4cc82fb1326159429a8d53132104ae42381138262206c089812b107e138c424856503c638042ae82ef104504e642381390a6a210209cc847109220342a088451dae0392098c5411089044e0898131108a206c420812b107e3b0c3d441318a6a211a095c53d108d044e2a08846821b358c2be83d709e9042e16a852d0872128c733410789b20cf2072c9090a8a242429e89091202234c29a8903090640f4002407f80fe1eda071c0db0f35035e38384830e0e151437c80e301ae1c02071c53d0e0d035e22e86fc81a326940818ded135903360ea876c8197206c2b5885c818b13a428440a18cf619fc0ab8ce881271cfc7c186ea81131f043ff82fb0f9102062e58dbc80ff1a244584071890a1322033c56503e9018e81a907080a3172c834403d811a060c1544037804e004c0f040359ea62efa002c9e1006a24d42a085350a7a00144ed403593c207241878037006a277a01dc16b1f2900de2a089e0806b24d44768ed713c500164ee89e313be00d43ed800513c100d602a8fb1105500164ee85670ba2302c75940039d5a0f1a000c003180e00145cd802f006a00044488050800b00dc01a80050006301c0008225074204f41d68e1b17ce133c1fd8055019a1bec0aa815701c2314439b816701ae114a01bc03500060e7426c813d075a022443240358006089401a8037007600f409583a9076604c4062403d807600d40b48afb15fa2e6c01e8be1025e366c6e48c8500c60fc4190810a80c72bf457d803700762e6c01e8be109b2018c5f3838902aa402c2c785970b2a2bfc361809280c713641f98a67201500f60018c07005e001463f8c7d0002019a01dc03b006e05540668be702be0e248468da316dd00ee0028c7f18fa3d5c548861d190200d40018c07000208947838b9b025600ec1eb800b18f500ee01a800518fe31f47ab803702aa03345f386490ca6057c6288f33057d00de01a8c7d000a31fc0018c07000200ec01b8d17173642340178066806f00ec6408035098200dc095807e806f00ec6408b9b211a00da01dc4d9006a05a4112812f032d00de0028c7f0006301c000802f006e018c63d861d0c82108c1ea83d915d22f9a01ac0a100e2000c6038c35000a31fc63e80cb1eae00f431686530c422e1c24e803b1906127c628808102aa00d2040c167071205340078b6e807731f40028c7f066230d4065837b0a163c1401d403582be2f9c01a807c807731f40028c7f066230d403880cb06f600f43168653077a13945c38f570142000c60380c3190a14341028c59007600240d3808109423142040c00518fe000c60380c3066200ec004816d0ca62e1c24e8389044a03447098003180e00ec3148621000205540af80e317ce06f404040d19e5635cc007818a807b00f461a40cb8006301c00080ca814330d463e800518fe000c60380010142032c7ab40a18006301c0388c350186001463f8c7d066200048468dc9190a044c31686330ca62a441de856d06f501c60018c07186a001463f8c7d000201c464080a118f60f6c5f38d6717c229fc065c64d1a522a2a064c4d31de1028661a807119020f5457d8afd074a136411c407187aa001463f822507b20f5c5f38c7b009a2ba46ce84d702aa31440018c070186001463f803d0c5a18d40a2849f190605b436c8415190a094412b8c71046631b201ec003180e00045454005807a2f9c002840307d20ec47e540059902001463d80010142184c7a38b9b027a01c2050c00518f635ec6c88bd900a231f2038c03d04362f9a01ec00518f6000c603803d027a01c463e80a1190203341ee8bd9071605540ab8da118a219747d58fec814304f420184d90766022460440718816000c603807102ae0324628403d80ee000c6038225007a055c62880a108161b32050cb9b000a31ec001800118fa2f8408382c4807b2e6c0018c07000a31ec01e8001019a13640388be115320ec40654071819a000c603800518f600f471283d5014201f2002c071000a2f9a066cc810006301c01a800101a22e6c0668c7f1196343a066c005019903461d680cd990231ec0008a9b173603440668c7c81a300e41648622819b000c603803500020e8423b8c3500a2030c31686210c5200e403e80e518f60f5422d804714c10286311863f00a3000c603800108ee0142049cb9b18b200047698c7080e30fb4026833500022dac1d58b430692121429d8fb300e100161d58003180e000400280a108ee30d45458d290c323e140494005800a320420183e71f9500160028093875a2e6a002c0cd18fa000c60380350002387c03186370c2a18840028c5102ae384403e849d07aa3962002cc7d019a00040018c07006a018c3098d7b06ea00140688c3502de11b403a8225025e3c64049840f0155024e64280930217097463c4093844a2bec57e8425012503460008e1f1a52044a066c419075a4232050c38916960cd411280cd0142011c03684851715033620580c9844a1b32050cb9b08de0e240018c07005e000462880c907aa0f9c1f680cd17ce30d40ab80a100f903265a58225079612dc291839506ce32042958529094501465458c34806f3d1c5928682803f015408240038006007c245847f09a9007e00f816317cd007e00f8b9b005a00dc63d805102aa000c000815d18a2032461a837909b2) (ReplayFast.packedGroup 6 0x11242e686dd03de2f3452f4021803e073c00f802103ce016a010c02100e6157400d85cd1de61a841f7859308fe36da039c449003617340108b6d0bba007c69184850052120c23f836b08ce01cc42c8d25013210ec0a68e7480e7006c23f81e7090609742ee811b05960bdc077405b840613f2010c01f040a080c138401f890a1204039801f0052112401085eb08ce016c063866f029e0c2402b85331e75031e2f582690492386c33782710632053a010c0c70aba007c2248467003600a41a386dd09be11fc24184f50041031e039801b0dba145c00f84830bba091c063824304d203fc07b82f71001049e78e846681ff006c36e85170bba11242e68a5f06c2129c10484fc81ef11fc077c313129a24ac6b88932818f01cc22485cd1c9e087a039c01b003e00a424184490a8e155c13682430492386c039827108ce0b54337814f036a015a039c5dd0892173436e81b709e221f423340598bba173409d86dc803f007c2ae847f0906155c038404d956606cc29084f0803f007c00880491e49007e014801b0bba11242e6804d0dba016400f81b30605007e02c804d00e6007c00d86dd005213c422485cd0a39007e039801f0bba006c165804d0dba016422485cd09de06dc1c38243015207cc1844073803e177400d82cb009a1b747aa85cd00e6406202cc01b009a1b7400f85dd0b9a0cfc80c80591eaa0b2c039c31b1e5d016602a878d02c607dc124404d803e02dc232847f054e191c3318631007e0134013832b1e4a37442c68661018e18b400481a3034a193c47c8656809b09c42f38449009a0164690814f02ee35ba02cc5e70bba112423e88c71a6a053c57281530cb1013613885e70bba013423e8d35029e0ab43278153049a1962026c5e70b7617742378d21029e0ab43368526803f007c07f80b7009a08240938248809b046c12380290906006c22485cd04e233f42a3826d0785007e23f811d003e01243da8248803f046c00f402981d211fc01484831c460b5473f402981d2156c241844903a200a41b2847f0a76388c233804917561822014c01b01d21b74274855b03a2091c23484fd1c4607dc0e884eb043e3dc2010c09b144e35c44e1401b80360a240108483090a120423f855700b230ac024869a80370a2401080290036120c2e18b9501dd00a6224855d01160d840278f248037120401084490036011c09a846680370084242847f0b8600a4026801b054a215c150807303b23062039c013001a0a2c134902d0b8901c625184cb146a28f44de8a390aea263200dc289004200a402c85ef009a014c232847f0872120c24285bf0bba11242e68199052a006c251825f0646311c26585830eb500a623f8483050609ec224846701b2128c2658293108d008623f848300e601c42ab8021090a120476c855b01ee15cc2a38289051600a41c182db08ad03de038855b051240b40398021090a3b640b686d9157e090424184810aae0a2c01485c30bba12fc7c780f7158e36c419d8d6881ef0a2414580290b8617748118d6880e316fc0388afe80e716fc0388aff00420b54144828b005201c414185bf08921214039868b029604146968295204604c40f68c3080e709a40108289031212042ab85bf00e205ec16a807309060a2c01485c30bba11242e68329057a0acc05583811862072c2a340738b86156c010828b0b7e0b0c5b9402180e611fc07b901b0b7e01c4813847f014603dc6e3843f09060084240836b029b01d403782d5090d01c623f85ef00e22ddc1f7832701ed01c62f782830b7e17340a68aad033601c4816862e833716fc2f785cd029a0c845568483033612040f5844d048a0b0447c81f11ee109163028439056e0004251823784b232ea0f5c5cd0bde16fc0a68aad0bba11240b1823704890536242819b0bde06640a682a902c6094c08e816b205a07ac16042a9890a06640cd85ef0892113481182a90262135c129cd3904a505361448485033217bc2df85dd089217340a6419b8bde0a2c14485bf0bba11242e6832501ee00a4242820303320536792907f1ffe053481182a881ef03dc0cd42a99dde3b7c73840b79c3602dc0364295823a0ad41558584846708cc3c54277930a058440f88dd1c8e1e1a0f9c31f03e5097616a84a484af172c1b185031d31094e8168244847b40d4149423b952a06f211cc21120ed08d66f585f884671cfc41389b91c8e23a2112c135016a0d84036421b9652094a0fac05510b507562258b350cde12ba0e5c0a307760bca0e4cdfb1386283c5238e69149d05360a6815f198106f60de87150e2e1234241816108ba1c4a0dec53d0e2d069e02a82ea83173ec40c1c53d0135058639787330e6a058430082e70a6a150439681dd0ba223220b0c7350e6605842e886aa82c31cd438c816103ba15942fc82fb0e2105be2a081dc82c31504399415781d241920a6c1670db104c60b584ec819302f406440f385b2104a022c04501e5042e098809b0a7a042c29d847f11ba26b44be827f03ba0a3c14985130a5a035476b81911255042e29d81dd135a23744d2827f0aca05343c38b7d028a0a4c4be81cb0215053629d81dd134a26b42b288dd0afa128c00a852d0faa052680180d4828b3c344954131813614f4445409b932e150409889250032205c46a827f052604c44928019102e265c0a2897501be026a0a2c483132d)) (q (ReplayFast.packedGroup 6 0x3c920a9c55b0926014478a85bb0cfa2e5405b40918296015403cc0d7206a084c38b406b8296034402c872100aa179c035876f0a7601e433290012042150c81a810906ce0174557407980d61dbc29d876500aa052c068873f0eda182c048874880d71dc42f3876d00b21c84303856500f2388c035876480f3407c0a580d101261bd439f86eb00aa035c582815b0e920364225846709260d1c03c8160829701640c6872081a304ec02c872100aa035c06886770dea054c0a5876482a70164390813b0c0e172c58c8559168a16ec3a98b1b0a121d241a38b84829b0edc1a38260829741240de413b837604d602a823b01ad049e13f823c81ff398427c40f78a761d9439f853301aa150c544816081a30154068805508fe40d202cc0590ee103d606c803c816b15742d340a19ac63f742fb406b8d72358a02ccf0d0e2d013629680d4808f08b42c0854e8047389c04d400f81be0012005c1210a8214ec2a185330016003c0118047031a126c716827104ea18140398cf114be0d0c5fa8058808f008c09085410016013405a8dcd0892003c233853b0a8614cc007804704e241747ac801b1aca11242ee8d2d04ea2a7409881970db202f4035855506c211341fe832102f2067c301406b86863c2c13b80a100d502d623f804d824215042a1800b001e011c13a804d1826048424d82712042092c6b28c0e809b15043c940478b9a2aac023818d2069003e0078022808f173424d40239b1a38b2007c5430046003c716400d801a40ea011c5cd008d003e138853b001e0c842ab8417004606bc0d686dd19fd003e0b58271062e09d410782b3057609c429985430a760c845338555001e011e084818d0935003e0f2827108ca118c2e38d8b009a133c335896e8017150c0908e1b0a8202d409a800b001e3aec34d400f840a150c0908e1b1e2602d40368011043a002c09a85410a76003c2238275008e01ac07a87af0fb21fd428a834b183903d662d80f501b63c02035c7a10ee63f343c04047826a04ea007c5431c3607040fe85330a7609d407b8011001e004c023804300d613c407f80a9075e049c2c4840f00d6070461d8e1b008e133c02182330277063434d41279c5a070413a8d990152386c1d78001024e0ad477a824d1645049e2ee8e1b038216dc093813b1696133c56a8eed046504ee487869a824f340c35e847c81ff150c07b806b038207f47968531058103de05a806c81df159c11a40d181ae084c0de40998216207a041c02100e311fc02dc48503310096726812a8043120400d8449090a0094241802108fe119c0b283ad011a016c2ec8071034e3b3c777827108fa0344199812680e300940108165011a006c038829900e20094010817b0902016c2ec816501060234242844908ce0eb423f84830036049c7be81d52046047c80c8d971de22e3404c81610946311a04cc6b10946311c06e40718902006402d85d9004a00840b2808d0892119c25c801b0b9a3574296866f029e3baa02dc0250042059404684810892119c241801b1e16396402d80711aba0c94151814f1086151a038c05b004a00840b2808d00360a6401084490902016c23383ad090609c404c405b88920084233802502ca02347858485075a0d1c241801b034e09c406a80d10391008623f8481004a112425c8071020203c406c84830036016c183807301ee15742ad86850a8e3bcc13d84a300420a4c40d8e6510b9016e2328481004a112425c8071020203c4241801b01de01cc13481630d0a016c00d84490b9a1764779828d1f8a06dc2e240f780e2009422484b9020203c400d80ff027609a407b413b8d0a0eea07fc48100e201cc232848300361a1402d40f7803611242e685d91c8a0a340d6905281df119423f8481090a0094224813500e20404241801b0b9a069c5948cb7176603bc1c8838d197632e405e8a69080a11d423787cd0a4a3d22077c92b135a37c444540718906009424284810036112423f846500e2069c5948f6880e3179c2dd85b3031204d403887ed029e30f4822817b06f21032038c6630b1a179c0aa837308ee11bc69a87fb0c6219447a48f8914d218e434c81a106ed016e73e8546804b057402d8071004a03bc8008f2a81df1124233807106660d642268013004a120402d80190906006c2a384851e3217342ec901902e6353c77540718902016c224846701de09a4038836b03a2057c142407181de1204224848308fe00440438e41205201c2077c05b018f09a4046855d01dd016e242801b1e32120402d801b090612140d3847f060e2ca459e80d1018e157404685db01df35fc6f940d1890611fc73f86ba818f006c1838483090a069c224846702aa1204110836b024e011c5f782dd1e4d016e2418485034e11fc2248467002611341ac83331db219a40b38b6f0616086c22340298aae09bc317402190da216a00fc8b1144e283c5278d3f1219006e2408485003e00a424180210036016c04cc54700e71814421405b85aa3ed4138401b803e080c2e684490bba006c014801f0042121402281ef00761b746918d8b1e92120c0e6833f040a07c42a38a67058e19ac2398b0d01a2035201dc021090a007c014801b0bba11242e6803b00b61b740f78055179a119a02dc5dd04060116022827080770084242801908fe016c2f482d5027a00ec138405b890a007c014801b0bba) (ReplayFast.packedGroup 6 0x1e0478023000e01040c28161030e008c2e480a50c022d14049801910422bfc04d4041808212440114041925a023c0778007014a0584056830710be2cf42978201008202da056c08f01de223402a882104fa24b44d380a5004602b42ff81dd1cf20a4410881bb1b6a0c52056c023014a17245a28aff0126026e5f1897e800f001c056809a800f001c02a8820800f269c011853903ba142c057856f01de22343c484e504fa313c2a68b7d01b2036c108897f02c237d40038495076e25c421c898f05d2107c2a440ef854e0154410810b015b269c04780a5004615042b181dc811f023c011854104c60772047c023015a180400c808f10421744173854101de0772070c4830045023e0118491015a008c00c81610272060c0ee80e10fae159c2e885f904b2023a070c18b004502b63e18165013601547d88808814b008c0b7805501c2043405280ad1012157436987a6821b02b440a810d0ab6206c07e809a821b15e47b2802281c32084056c16d01c202b407080a5021a1f0c7038926821b008c0b780e10da6008c29a87cf1dae1eea070c5eb00460dc42ae81dd02e603844b5898b0a6a178c73540e1821a15744b88023090612440708160821b138c0b980230bd60dc40ee855d0aca04344b28d630a6a25a471a8511096a2a4a086c0230bd60dc40ee80fd8aca138c08640e192fe0b8469b40a58bd6008c07e80e106e2156c2ae809b014a25ac0ee80231bf638f44bc8eb7092a262a070c0fd0032038440d41738912008a070c1650136038407e88871bfa1f420b6c1650135040e29a802281fb040c07e41458a82008a081c103004600640b2809b1042381c3eb855d0289059629e80228207008c0c180e1020600640118535110a20642e98e07169e1ab43e741038bde008c2e882e71191038607080230bd60dc40ee855d020605164b88eb70912263a081c1030bde038409e82f7004617ac1b8855b0a6a02bc04d81dd0aba0b5c72f82351cca38042e883d712d1040e01185eb01c20dc429a80af03ba0b5c2f789a71336174411a40e1804614f404d80fd01c214d42c582d70bde08d42e8899b0f9e1acc46b40fd82de008a070c0230306006441080ad934e381c3eb4099815a04aa01ecb1b06be075c0e38f5b20cd008e46e89ad028a006440f803d0f0e05943ea80fd12fa008c27980e1189e026444540fd81fa07740b287d50032207c01e878702da026c04c888b189e34f459c80d900b206ec076849712de128c4c683e11bf24104081409980320a9c04c416d8032207c0b28eaf0fa905960b289a482cf313c06d815a82cb00f43c380fd03ba006440f88dd182a25f44d685651f42006c445415b890a016201ec8dd01fa077400c881f007a1f540ad89a502bb400c026415b82b61f5201ec9a50032207c13f80fd03ba06341498a9501b206ec01e8157088e0b5401080cc82af14b480d81298252035207ec1570faa015407e881e82af01540ab881e82b7412404d41578a76026c0df8efa81fb269446e8557152a06ec13685330486035435180fc82a703943cd80e31a8e281a071c0e3025505365258ecb16b9052e48681bf100d024662d809120aa2faa0a1c6c7082e245a09dc3c90af904e6173800a826b24ec09a8535126d04d649e893b1d6a04d449c85670272122449d4139826a034449c41358a8224ea07bc0051a6e04e2028c0e900a101162df804515d903762ac8f2281a3376c00240cd88720d9c251805d198502c64e387d9042e23a2056ce7b1049029e29e874c813f14f450640978a6a20da04acb7d13ad024e50f80930a8a261a049ca1f0922287c3aa84830a7a284402a883d038a2762048cc5b200e089c62e40798e060a74509406b989e22f2031c7a30f4215943d24059804e018c3b780590c761db4732877080c703dc02cc0630eda0164390877100d6181403c87650a520354272856b02ae1a1c2a6407980aa035c03180590e4201ac0de827f0aaa18143b684e300f233e47298e430dea06ec13786ae80f31db402a80d700c60164390806b037a09fc375822f0dea2a54800826f03761d4c11c82ec80d71db402a80d70ede037403587651c0e15f47008d630dea10640a6406b81ba1dbc031876d00b21c8402a80d70ce60d7c0358015059e1bd458d81bd0d0e06ac13f81b90d4a1c3c29682d50e0901ae3b680270eba018c02a80d7000e03642408161052e3fac0dd902501a9018e02a807900aa035c013876d00d606f4343875d0f8a018c1db81411b621d4c24f84c480d70164390806300d60054066901b04220242035c06b011a018c1db8acf068e074a035c0630eda033403580918e2e018c1db80550d2a035a035c2190379018e03582110eda02443b7853b00c5024603582110eda2bd473c804d0ec901ae02c872100d61d24013809103763db4049876504d20bb4120873f0c7601dc77e409380b21c8480d806a812301ac048805920361c82048c0590e4201ac3b282690eda1d2402a80d70c161cfc14b8df3206901ae3b686870eda015409a86650aa21394026406395ea1d92013c055027603440a5806b019a009c37a809308fe40d4084809500c6027c04b80b1079e004460b8c05043a088c608402781a201ac06687530e7e052c375813b00b21c8404881530eca009c2ab876f0902199c0b040279f1a029c0de81430b1a2b6c05683d1004e)))) (q (q (ReplayFast.packedGroup 6 0x286c2b287eb0af223f410b809b0a5a15bc6b28b208137001c00b85650136341c4a282fb037202b62cf85f8814f024c50d8565004e01a450780150fd6029c26f8dbb11f9029e47e8069141e156428481bb014d026e55d8a0680d3024c01380690135029e02a8a95107501a60338a1a80bb10740034027804e122c02e4061869a01a2013c06100ba009c053806100ba009c24a80610e82017401386e300aa035c5618545014b0d340034061815a018402a883b0242029402a810f00c216944eb40ad88fe0172052c79900c3122402ec05d0a82018202ec05d012b02b44a2406180c223ec02e809512850186030805d128a017402a8061118a1e0c405827f16fa120c09a4061814a02b4049831300c2108409d40ad81263c3447e40a580ba039449f80959e1a024a030c545000d017602e809f00c2015441d879911fa09fc00d8094813f027c50e88fd014a02ae29d8a0e814b1fac02a90491075027e3f580551076027c5078a1b0a5a035480188fc813f06fc54a88fc80c3017403088a30f3201540b3883a8137015441d8eaf0fd5018602e805500c220ea047c44f012501f629f800705c6013203cc53f000d01863cc88a31742275a02ec489092215140038055090601740898797000a2b0c1a68a0080bb120c2a2800700aa01740308abb027220e2030c0550a8a001c03081391576027a030c0550a8a001c55d8139038a275202ec09309061514003853508f61d3c227875080670014372812a802f005c1068032802f00cc00b8b2303fa03ba009c01316dd00ce02e85430065017602e801700fa29c202ec05d08de001c2e585c90b9a018427b80070b9617341b3805d019201e2030c00700c2023c1c8838d16d21a345a0408f800e00cc00b8079165616241288b6480c30f5402e80170b9617242e685cf00c22cb404784cd07e6126c54f812104d608841148fd715e1023e04d85cd16d2347c047409b89a20172030c05d09a217342e4849b00c2001c1c78017006617b42f8859b0b9617341b6805d0b6202f45848ebd04b22d64367818f0d91018602e8d0507e60f9c2e485cd093604842e5868107aa16bc24e8f7f02aa018435f8aa080c304845c386551b6604dc030405d814a026c346805c814b0ec402e409b80ba00cc00b8b230b1209445a6405d813629d404d805d14c611dc5408a870066029453e838b00d1029604d805d14c604cc2e585cd07561a04157812d14f20964535409b80ba00cc00b85ed0be2166c2e585cd014a02b4057806907120e3c1c880ab0d020e6404d8b2d055e093c5a940af88ee2da40348b470b9617341c4838d16c61a0409682af161209645ac40ad802e00cc2f685f10b360174052848f08ee04cc05640ab88ee01e2052c5a90b5e2b140b880e7000e0e641c88ac080f32d845b1838f14f901762e685f1002e00cc2a185330222039c5a585ed0b360e641fc85cb0b92017403c407d849a02ac5354079802e00cc2f685f10b36044407383991656093458081fb167d01a62a18006806701a405280af006601f2032c537000d00ce03c80070a6e01a4019857b015e15bc1268b0e806702fc03c800700d202bc08180bb0066019430d824f0c220c4c1334033875600ca05dc24d0b92173c42d85cb01762b82081c20300d202bc077c24d00010386247800680f301e405fc069015e0934535407d849a2c2203cc07d014a02bc03c8b0880fb01a40578391071e01e45808b03073209445874079849a01a600b80a5166629c40578af700d2005c09f8b2280d301a42e4805880d301a430a8621002e2c8c03c8aa702462adc6af8259164d01e609080170b9617342e78c370212055403c8a97005a00e403e8b2b07aa0dba03cc1210b9a173c05f4069802e172c2e685cf1fc22cac0708abd205601940348ae7152e00bc0908aa7164601e461b8109011a0dba070c0171fc22cac2e585cd07120e3c59683330e12421c553806108ee048c55b40bf82c6042205ec1fb168d02be0fd8017015e2c8c128856f169902be05580a50a3e02ba05dc1bf149502be29b81fb015b026c00340a58b9217341d884d9014a04bc24d40ab83f629d2052c0bd10c21364220840501cd028e30789f6806700cc0188aee8047248448f85651235005e01185a90b62005c0518fa9063a008a051c01703ce02b200bc1f7041602b429b8007002e028c054838501c2082405240178046005c3428ec0802f02b429b8007041602ec011801705ca122c82680ab168d005e05685370046060400b40ab94ea00041c78b410a32096c5a64023804602ac0b5830a8047082405585c9004502ae055811d015a16c405740ab815602ee29980ac815702b42d885cd0b9e02ec0f385371d7a001c05f81951d9a02ac1c282090416029205fc5cb0b9a17c405f80e101460db421e40e18b5a16a46ba865a815f082421440ad8b92172c056820b041207fc2a38aeb14ea00c41d883ab073e2d045a38747167d02b610582090b9617342f88a750b2e150c5a3800707220e3c59f8b4106ce3f8c38483fc811f023c00340a594ea026e5a3808f871e2d02011cb291675001e0708023011e001c081897713a612440b0408f8046015400385351031001e047809b000e174428580230a823acc0578c0a8137001c0a281dd0136249c76b88d88137142c0a280af000e1744272854d04aa17e2020c43919a9) (q (ReplayFast.packedGroup 6 0x2b7a032c14f00c9054e2ae81e2829f21742bc80af00a2007c03c8d63076e379c7008e65104e0d1c20c8260816b01e442e8051004e007c2b28d63077202d441340518a76216c296805110ba01e406a8827029e054c0958e631591054e20f9016829f39a4013414d9686413a074c6090155014642e80e900a2204c786880681d314ec42d807901d2055c40940e98a7603a4187860916310516755800682733c4403c814500f23c442968138828f14b400f4145815e3a6c06a413f8b46007a09dc34b000d04e6754801e823309fc13e886e82271ebc62787b681e7209c0df87d8817f00a4041408b8836001a034c53b003d015e700807880774214003402984de150c0148057017e00ec6c0808b06322dbc138403b8052015c05f818d0076150c00c8a6f032240d4084811280af00a40c9826f0c0a155c02b859b0ac214ec014818d003e377c108813a80af00a40c6826f0aae10dc6ef81c3043d00a62a180290076126a014c6051df205ac1868605031e3be46e3826f0aae3cb40148407053d00a62ab86050a86371c08c85dd1df2063c796816b04de00a4216859b12aa0f4c6188e868053061407980288077150c034803b00d240042a1801904de18142ab8057079a064402c800b0632053c7848d790992244202bc1390c0a155c02b853b003e09bc2ab85611ea201e209dcea900f1015e02b80aa827301a409c8a6f05ca2f2469686fe8273150c0bf805900d2400401380190272054c09d88031c8e1dfa09dcd3f10ba391c3d241398032201c4378d3d0f0101e652c807912ba3c3448d41379d5e007a03cc079026e28d203cc07914b23764013407980f204ec02a8139103504ee0c2807913ee246c02c8e910c8901e603c891b14b2006c50c88b880f3015440d87f900f2007c0df8b1e80f301e409bc18d026d01e629d8a3514b2295c29680d5089e01e209bc055103604dc09cc5910426246a09bc4850f42246c02a881b04fe314c02c41338ffa1fe42b287fe81c3016422e80e0815f2174057885a8083128c020412f8ab20d5c062412d88fe0d7c2ac8b4b07024284221412388b2009a039c4ad004d01a6034807281e703cc10f4113841a18aa087c10f004d0446254802681b7117400340b790361ebc403815d10b501a60c280db0bd609a412188f90492021c35785e900d202dc08883290a8636a414382310add04462f385b30b7a0b5418c8c3d029d036e102806984e20c642978269040d007e00f8133003e04bc06d895300d2009c088848b17c6016206dc79d022204b423f801f82220a3c0898059144e04bc4a98a4f0246036c03490590902001c00f84c305aa10840058a4a81b7044408980db00b104b64868c1513d1044e486811104fe044c2428a4f004e289c486812f12a627a41a281850f39044e096879d090a04da06dc79d01b6044a09bcb7d13d104be4868f0d149d04b6034895303520c4a034c055025a06340c28068825b01540c28059109a00844f480df022501a64868059144e048c22587f50bce1b5c0348481162604b416a85dd1c16023c081812f028e3b02097c0911b26383c0ea412d9162213413f87f5149e379452340939aca2c52034c069026e1d9409189c31ae21204003406980d2293c45885d3060213046e588df003d01a64e18a4f01261d940918f7b025a0b5422484810016119c034812f149504de3fa81370126293a09bc9531162015442686b71529024e3fa82d1109a09fc54a818512a606a40498310826711fc4f4412f88961a4c2598b0d076e0ac41a38467025b036408082131099048e4f4805513a62132089c2131219044602a884c817f157405f40f5952a084c0dd80f4802f005c82f410f802e2d12086c0171de9042e00b8ee08207005c7c340e7802e33da06bc0170641034600b8ee48193005c76d40bf802e341a05ec017047d02ee00b8d228157005c2f940a7802e171a04fc85d149e1ffc7038a588137206c4268f1115e9025602a857d0299024e1118edc811f005c72082f080f719ac003406986ce3df4232807a804f01a429a80a7004e150450a800701362aec5014027802e024c034808f0a8214f430080a700aa001c0138095141a20e404f818719ee06344db8d711409027e7d887e8812b029c02a80690a7a120c2488489000e027c41a88f7139e3a443a6408f812a01a42a089430156250405380070912023c49f409786b20d945bb409580aa02540348097012a01a42a0883901262e3c04a82fb100902be2b2881a813f159c6fd834d01a102560348491012a3abc04f4095815e026c05d80270042027c04a800501be34dc14b834f03761a3c4da40958176009c010809300d2025405e897313a902f64e980ae8177026c3f38069091a001c55d85410fd102be0498f0d0379027e04f80931e1a23da055c53500d1029e2a28068813f14f4034409b891201a204ac54100d3027c03489b9012a283c01380a7069e026a053c095141e380450d409b8042275a04ac53b143a024c034807d137101a60348a1d015623f404a88a301362a944a2409b812623f404a88a300d228740138a1b013637a43f5409b802e18142aa80a70be5025600b8069143a155401380950c0a17cc04d87eb014f02341378d808137005c04a8069143a286c30285550be623f410b8e0710761b841668b1480d3009c0348a0f002a029c049855906b6) (ReplayFast.packedGroup 6 0x44241809100421204006847f14be413406c80f101360214220818301aa0ae404a409b803e0ffc1db8079013e138c07d8192812300442408483001a0fc423f8a5f209a03c460481830a8d020623f833c80db155421a806d010235140d38b29060e165c650820f0362092c64a40818c8e165c021837d0a5d00f62418011017e007c240803d027605c2012c485004901c608981bf00dd012e08c8050808701fc00f8181037e052c180885c804b010c06c848300aa012c09e800d004901be265812a80af0d1c02b404b801a120c0d3809a800f11fc00380d900850126728812a80870044241844908ce0d1c020c057003d001e0088483090a010400f8481001a010c0db80491c0206840a9850b10061ebc403828107ca130c27d8227000e0f7c1e082f48093224c4138dfd0fb1010e0088483003e12040da404189060164008801f09020034010847f004a40bc09d8056804b132c012403d8a660682008c4830902004423f8b310a76128c21c800d0892119c24284ff00b201040d3803c8083004422484670a0a120c240847f166214ec25184390082083434c8325015501062418011090a0164224846709fe120423f8b310a76128c21c800d007b0eb45a48c47021a034c82340118a761214008803d10d6010c1af8483090211242808205040609c4085808101aa15bc15c81f1009100f6021835f0ab23f4424184850022013c240804b0172080c138804101aa00f40f8812d0ade0ae4024c1970069010e2418481009211fc2518439008603c40808011001a01c40378b490a02081483381b91f8a042a038c203002101262838010808700440218e21090a120c06c8481001a11fc0cc801900e1010e0e880118a7601240218481090602447ef855906be03b423f9025163604bc06a84df0b6a3cdc03c90190966004422183b702b100460068483090211fc0cc80d501b234340598ad70021024623f80910092016a04dc307165232ea048c4830122056a04bc2110339024624081210906003400c80490d6a03640388f970ab60852038cad7023202da024c10101b2120c010800d00f214b406a84e5002304640084043801a0de2020c00d089217647a580c901760a6c146401b82e6204a008c0790f5e201c0658dba801b026c29e8485013600341af835d00b201c400d813d05aa04fc6b2817b0946325c5a481db058613fc068400d802201c402a85dd0892010c16a804108ce00340f886788083026c008805900e204fc2968041018a012416a804300aa11242338105001a046c06b877c808301c416a847f0136156424086c505720102024c5eb05a5010e00d8d6500e20b54240809b0a7611fc00d80110d8a14b415c8c99198a01040ed8559009602e401e812d032a2efa008c09b0a7e006c053807908fe026c1b2801100e2087404b804f0092010c2ac8e49204a0ffc07582d501aa0edc13980911bda1ffa021c47f0036026c0248043002208741b280710872128c16a81b9192e355426780b0812f025c04d40a78a76026a038c09b003601c423f80a7009206cc074841901ba0702074c53b02a1029e04d8071012f0d9452f40718136177422481b3090a03a423f8b3100e214ec2338e750872128c04b8b6f0d3216ac05340e981d203c403841c388fe06620e0c53b094505666f684c5147903a624281b301360154082853b02b23f442ac8e0908fe06ec101804501d106e66618bbb02da33220acc09b0a76036423f801b00aa05640dc812b1d6e216a0dcc2130f822334369891e836714fc04dc055013503fe0d980fe8137120c04d415397aa054a0dbc7f117aa04aa0dac13b02b3056441341a18342035209fc2d50015026e09f847f0036112404d80d90f5e054e10987c082a3132c0a987f0827f006c224847f0906054404dc1b5027e21742628dd9096604441db809a836b007c095904901c90546241801b0892119c1a381508367120409d41ab82c6132a0d4d049003d06760ce80d4834337ec00f419f9a6e01620cec07905723a6a0a9c94d0da628e203ec055102501d603e801e80df01bc03a8486804f053c0a9802682af0154028415382a6055c67d4187830e333a0cdc48b0279064e3fe8bd510b5056610988e8827b12240c6819300aa0564244819b0912063402a80ad00b2063c16a800b027a0ae42b7819d184504f602a818f052e084c3e0852d029502b62448607033e04f417b805500a200a40c782130526248401180ac833f122402a80510337063c08c4193831a064c0fc418b814a007a057c0af026606fc0c5411982320a4a0cbccc5032b05b4666406580ca0be20c8cb8102da307a0c7c48900aa11fc0c681912069062e03c81330456008a0c4c00b00b1061e669849f18ad060e2ec8449080e10142428e5683031aa43ff41138f5e1454089417f896604420bdc35d20e905c64138eaf0fb10566245847f0ef620c481a845f1b3e05642228170827302bc09c417382e6201a0bcc14f022105ce786885c82e3050401340078726001a0b7c38b000d05b61c6800682cf0e3c00341658722001a0b1c421000d009e255802682c312c401341578976009a0a9c4bd004d053e2288026808b16cc02240b58a7a055a050c4810449002e02a800a80cb13cc0ef4051900e2174028885b00523c34409405180a2007c42e8579016a01e4057806501aa17446fd81530142))) (q (q (ReplayFast.packedGroup 6 0x1042aa882f0ab2212c0528e01103501060038055091215140148541013100f6003854500aa1224095802902c6000c29e8541109620bc05280070c022e1408740379702059c60f4029800e0154244806e804b12d40a7401f800e175425984b508fa2d2c088400f801e04aa00ac0df0249003629a800680171504003c00300aa001c00585790272055c003c007005200543e08037001623cc03c8269016a007c490800d1d6206ec108824105da01dc47480251df900a6014800d802a23cc0068b7b0f0100a600a803701ca002c147814b044214fc01440378336001a00ac27f002a0a4c0068007031e3eb200ac00d051e049c01e800b002a00dc3f1403d802a002c0068c150ee600de54a81bf091e007c014c16300790056014848f003e002c2bc816301b6028c2be400d8016001c006818d006e039434f89210082005456b8025010e3464261814f09660444091853f0299010601b88f31242001c0c680e50016007c02088e9004a130c2598043096a0edc0bc4043869e0ac2020c00d006e23cc00382690d5e06ec0c28e8f00b100de00680f5000e06340c2800b0af201647488005014639ac4d94029800e002c05a8078801b001c0cd800d007a01e401b8029001615e4006815d00ad00f6296800b0af2035415c90170b8100de014800b03560392014c53f00190096072841f11d10036006801f037e1f043f18e9101c1002e005853b004a002c003802900aa38aa012c00b0a8614ec012400b83ea247c4fd8043123e002c01b80f503e900de01b801f123e015442d8ecb152900de0058a5b002a14b406a803700f1002e4e489fb00f200f400f860b00160154765400b80aa002c4fd803d003e05d4003885b1a6e02b402c853705ca0332005c9c900f227ec01e801f0c1606ec52d8175000e035415c800b1d36015413482f70422216c7b88ef9033d00f603c8007007a406c2968096807b296c02680378ffa403410b891e8017035415c8d52800f00f4005800703ea2e4c109891e804b036c00f40078016001c02a8068800f00f40058025000e01540b9400780f2001c0208565006d010660a8920806f0bfc2fc859f16f9001e03c87a50f02018c17d86d102fa397c2fe8141076e001a012c9ff11e63c3409a400b807a0104005802513fe2734490896300961ffc03c82650092011c02a80af006d012e490805510ba2a540dd804b04be01e46d3801f0ab614b4094824280970c544b1402580aa01e4028800b004a3c344744025804a007c07e8040804b01042b280510096002c012882711d21f6413f855b1dba0844673857e804b1594012857c80a3002c02081351266233402a88131d22016403c85650afa3a2402e84991299012e025800b1266010403e88cd152a06fc03a404b80f23a340204023814a13d2005c0550046002c07a8050801701e402a8023008200f402582170272016c0308963001633b2030c06109c6051a030c023008215946dd405b829201e2025c079007a04cc02080230ffe1f2402a87af02fa02240a78e5f076e05fc2fe404980f2085c77f880f0f91008e01e804100921f040118e5b1199012600a801f124201040338078808300f452d803d12c23c3448f403d807a14ec020403d80aa012440988cd007a012403087c9026a012c02d893280c3012402a881300c22332034c813026a1e1460a88cc80c314ec0d4405b869e01a2025c347002a10bc0c54049809227fc78688f2809314ec030801e808730543d1403d92be084a01bc15d003d009629f805c8043059c84c8c1e8037061c34e81671996315424f8cc6803305bc0b28bb68023064460e400b837e051a003c4b300e5000e24180070016120400c8051000606ec008800d9d5a007a005c48508fe001c0108198800f11fc24280070406000a003c0030892004402a8483040a09c400385330036023c2aa8059001600dc240800d16520c1c5d9802508ca11e416e40259e6e32dc0b68cb88037120c00380590016004400180550906007c0dd801b01fe05c2003c055090a120c0018011003e120422480070b4206bc0d68025068e297c35a803d00ae01247038078807b0d1c0018085040600442408483169239142a340258006004424181bb0049001e00884830006007c240843909460d0c003813b0406330a003c483002205c400f400380aa00f402184830096008402a8051000e000c240800d090a016402d8ff100d5016e0b180e31c99012e24184810006001c02a803d0086012c02bc7fd02c61fc2025c01100aa120c2408003000e00f40218137009304ac0b1885a8087125c09e403d8106120c00880070006007c240800d08fe01240b18ecb10b62a5448f402589f6007a003c485090601540088007001a1124012803d0c0a00a418c8cf10142012c021852e809733c40508646804b120c0c48007801a120c0d3801100aa000c00f848108922ca41838c5f0386008403f853308fe069c00380f31db202845d9816502ce32dc54e8cb8800f022c0958dfd0fe1000e02a84850006001c01284810101001e02b8003000e0094219805a8007121402b80070096157423f80028097120c02b800d00da11fc52f80d90096000e0088483001a007c038800280db04f40128057000e0fcc1a38011090600345d5801f00e213ea02bc007004a120c008801f090200342248021090a2c4c0368057010b) (ReplayFast.packedGroup 6 0xf402a801500c2003a00ac01100022e0402d8b9904e200240058049007a000c02a80430076039c00a801903ee06c45d48ba704461eac04b80df0de10066000800b0092083c0418086802b0004004800b002200541078089006900560088001173200240058049000601540fb8ba903622e9c11180150de61f8406f87ac802b01540018049002a405c37b87e513a61ec200ac049007a000c00c8163002a1bba000c3ad007a07f4000820b001209346528ca302de0082009c03d067e006c1c340098022006c00980091731006e024807e8013001401e8477002201241538055123a01a41c3832b00262ed45c88b81007e030c08b862d0012068c0d2800111f22e9a009c03d00260e1a008c00b007a0044024808e8023004401e801702ca006c005803d169611bc00181790ade2e141a08cc4803700f4008804900fe2472008c0c100be012401e8055003600bc008801700f6018401b4011800a002c0168031005e00ac0608049007a000c02a843900220fcc1f880cf17ca36dc218825720110046060805f009200f400180550022012c00f805b008610c405e8142803700f400d81670043008c00b401b803611cc0118005188a030402f8049007a0a9c02a801700f601840108c1e8037010c00d802380920014098807c8037030402f803d000601ec00d805b06ce0fac055401b800a2f3c02f8049007a015400b807b2012008c236811d0035008e0028c1f054e3114010c0210229007e5f8816d17e5006e77b8022800b002c02180050092007c006801b023e034c1388d3b0219006e00280491e3211cc23b803d0082007c04e80a9209a01ec01383c50035008e00d8160803f00140208080801f022c03d400580860124002800b007a008c0068041001e0194035805100d9003e002803d0046000c6f8870d01b61c2a002c041007a000c007801f004a001200fc023007a003400f84c4801f011c01e8023001a174c17e800f003e17ea007c0550082000c0074047807a0104001800d00ee013403c804700dd013600180770082008c005803d001a013400f802900ae018c0388eaf09c201746e9808d00e9015e01e8144809b0154033840902c615f2007c12b001e313a01dc4390075008e020803d00ae002c01181ab1499008e020803d0016016404a80990242008c001804d011a02443dc889f014a1a42048cdfd1d4a1f92046c0030119016602b843900b2005a046c00d008201542ae808d0116024c1fe8fd90d0240241d68d8503d202441074099807a026402487668133012400180db0e95008e01e809500aa213c27080550006008c4194095807a003404a800300921d1406d8760812f00144f787df02c6005c0738438812b003402a8a4310aa000c4f980a51a6d00a60248028804b036c453401f804a007a049c55d0801005602a801501ed011600a8044812300542ed408f802a041a045c0150679022600a8278810f005469c4085802a39d2041c0150ae1020600a8f7680ff005476c407d802a366a003c5d7000d01e600a894a80ef005409a4075802a24c2039c015061101c600a895080df00544a4406d802a1c7a035c0150e35019e00a881080cb005438e4063802a255a02ec0150f8d016e2f08006806717940034017800e15140038491002a001c01980070a7a001c02d8003002e330c032853500c62d2c237805d07f5005e001801718420eb45dd802f000e0eb45dd81551692016c2f0853d06ce0f5403386a717ed01760af805c80cf0fdc0554017800e01545a480611986177c033805b0a7a14d45a5800300ca0fec00b8e9e80d30e1c0018c3680cf01545a4806100c701ec10581fd01de329a030c55f2012001c2ef84ff019101760c3807280b700540038055007a017402d8c47169204840018489186e3b642f080ab00c2141480440619a3601ea02ec007002a05a409084891a72329c00185d500b600f45a4846d08ee06e42f0804306ce039c081824b192d016e003848900b607f4000405b802a04847b9816b046d01660b189ca80af000c003853d000a28a405280070a6a37ec518404d800e0054019c489033100a60cc8015800e0b9c02480070a8a013429e85410006005402a81090066308402b8163005223c448580a51c022462014c033042600a202bc0030066010401485a5000900ce00385450a82000c020800d002a015401986e70dda1ba4028c163202d013600384d9001600542488a2a8097318c630816d1731011e0528dfa802b001c0018047002a015c026804b00a223c2025c01500ae01640c680070a8a012a02cc0070006013402380591362132c2a28e9680b3001c00180470052180406389f50fc23abc10b805b13cd015e0038015031a061402380290c0206f402b8059018e1dac3798eaf042e1d8c02dc09316310166003854501f2132a02bc00700a3132c2a28162802b001c001818d030a00a4300800501ca01443af80df002a11840608545137e029458c8a2880a3001c0c68185008e01443ad80570ace14d43ab4057800e063402381850eb6015c2be854501f1015e003818d008e06143ad8601018e1d643778235042e16747c840518052000c7488004809b274c014404b800600a474881ab000901262488006808f061401e8003031a11ea021c53d000d01062448006807b15140034029800e15140018055091204ac0148163007a)) (q (ReplayFast.packedGroup 2 0x18b4310865316962ee40aa801706ee00e434e815f16e9000e001833300a629ec12b8e36801f000401e8003004601ec00785070d01003e02a807b0d86141c0298fd9147e0782004c049000a00f400081bb008a000c02a8c3719fe013c00e80d1023611543be8013165e05dc039400180020024138800b0092) (ReplayFast.packedGroup 1 0xcc020800d00020814014800b009200f40478011000a00f40008049037601140048085001e001c23580bb00062ed41538b8108ee2e44061846f022e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25443 : (runProg 6 (evenMask 217) (s25443,get4 s25443 0) p25443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s25443 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5323 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),Z5817,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1976 u110 110),Z7083,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z272 u5 5),Z5444,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7592 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R Z4248 u60 60)⟩,⟨⟨Z485,(R Z5566 u93 93),Z485,Z485⟩,⟨Z1566,Z6418,Z1566,Z1566⟩,(R u116 Z2590 116),Z4793⟩,⟨⟨(R u80 Z794 80),Z5681,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u107 Z1802 107),(R Z6738 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z4977 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5362 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5838,Z1076,Z1076⟩,⟨Z2047,(R Z7132 u28 28),Z2047,Z2047⟩,Z3373⟩,⟨⟨(R u71 Z324 71),(R Z5484 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1337 u94 94),Z6078,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2313,(R Z7688 u28 28),Z2313,Z2313⟩,Z4422⟩,⟨⟨Z546,(R (R (R Z5586 u60 60) u93 93) u127 127),Z546,Z546⟩,⟨(R u80 Z1642 80),Z6492,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2655,(R Z4836 u60 60)⟩,⟨⟨Z811,(R Z5701 u127 127),Z811,Z811⟩,⟨(R u108 Z1853 108),Z6812,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2945 57),(R (R Z5052 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5398,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z5855 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2081,(R Z7248 u28 28),Z2081,Z2081⟩,Z3613⟩,⟨⟨Z387,(R Z5509 u93 93),Z387,Z387⟩,⟨Z1388,Z6202,Z1388,Z1388⟩,⟨Z2454,(R Z7742 u28 28),Z2454,Z2454⟩,(R Z4546 u60 60)⟩,⟨⟨Z599,Z5627,Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z6542 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u84 Z2710 84) 116),Z4860⟩,⟨⟨(R Z885 u20 20),Z5738,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6848,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u121 Z2961 121),(R (R Z5233 u60 60) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5420 u93 93),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1184 23),Z5960,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7523 u28 28),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3756⟩,⟨⟨Z459,(R Z5532 u93 93),Z459,Z459⟩,⟨(R u84 Z1434 84),Z6350,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),Z7786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4732 u60 60) u127 127)⟩,⟨⟨Z683,(R Z5650 u60 60),Z683,Z683⟩,⟨Z1756,Z6602,Z1756,Z1756⟩,Z2825,Z4889⟩,⟨⟨Z915,(R Z5772 u60 60),Z915,Z915⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6918,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u116 (R u108 Z3114 108) 116),Z5274⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5340,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5823,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2013 71),Z7100,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3315 u127 127)⟩,⟨⟨Z291,Z5451,Z291,Z291⟩,⟨(R u121 Z1276 121),Z6012,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7604,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z4332⟩,⟨⟨Z489,(R (R Z5570 u60 60) u93 93),Z489,Z489⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6430,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,Z2611,(R Z4798 u127 127)⟩,⟨⟨(R u80 Z798 80),Z5687,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1818,Z6743,Z1818,Z1818⟩,(R u116 Z2910 116),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5374,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5842 u127 127),Z1088,Z1088⟩,⟨Z2057,Z7145,Z2057,Z2057⟩,Z3413⟩,⟨⟨(R u71 Z331 71),(R Z5490 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z6128,Z1358,Z1358⟩,⟨(R Z2342 u110 110),Z7697,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z4476⟩,⟨⟨(R u108 Z576 108),Z5595,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1654 u94 94),Z6500,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u116 Z2693 116),Z4842⟩,⟨⟨(R u1 Z823 1),(R Z5705 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,(R Z6829 u28 28),Z1857,Z1857⟩,(R u121 Z2949 121),Z5201⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5402 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R (R Z5859 u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7257,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3644⟩,⟨⟨(R u65 Z415 65),(R Z5516 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z6224,Z1392,Z1392⟩,⟨(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R Z7749 u28 28),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176)⟩,(R Z4582 u60 60)⟩,⟨⟨Z632,Z5632,Z632,Z632⟩,⟨Z1723,(R Z6552 u28 28),Z1723,Z1723⟩,Z2735,(R Z4866 u60 60)⟩,⟨⟨Z897,(R Z5750 u60 60),Z897,Z897⟩,⟨Z1908,Z6856,Z1908,Z1908⟩,(R u126 (R u121 Z2992 121) 126),(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z5426 u93 93),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1219 84),Z5976,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7538,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3868⟩,⟨⟨Z467,(R (R Z5540 u60 60) u93 93),Z467,Z467⟩,⟨(R u84 Z1440 84),Z6360,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),Z7824,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4748⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5658,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1760,Z6634,Z1760,Z1760⟩,(R u23 Z2832 23),(R Z4896 u60 60)⟩,⟨⟨(R Z969 u87 87),(R Z5777 u60 60),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1954,(R Z6972 u28 28),Z1954,Z1954⟩,(R u126 Z3195 126),Z5289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5349,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5827 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨Z295,Z5456,Z295,Z295⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6048,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7618,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R Z4362 u60 60)⟩,⟨⟨Z493,(R (R Z5577 u93 93) u117 117),Z493,Z493⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6448,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2634 u52 52) u179 179),(R Z4814 u93 93)⟩,⟨⟨(R u80 Z803 80),Z5693,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1831,(R Z6754 u28 28),Z1831,Z1831⟩,(R u116 Z2917 116),Z5018⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5380 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R Z5846 u127 127),Z1103,Z1103⟩,⟨Z2069,Z7164,Z2069,Z2069⟩,Z3427⟩,⟨⟨(R u71 Z363 71),(R Z5497 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z6142,Z1375,Z1375⟩,⟨Z2347,Z7712,Z2347,Z2347⟩,Z4492⟩,⟨⟨(R u108 Z581 108),Z5605,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1672 1),Z6512,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2698 116),Z4846⟩,⟨⟨(R u65 Z849 65),Z5714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6834,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2953 121),(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5409,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5864 u60 60) u117 117),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3661⟩,⟨⟨(R u65 Z424 65),(R Z5524 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,Z6248,Z1423,Z1423⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7758 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,(R Z4666 u60 60)⟩,⟨⟨(R Z650 u93 93),Z5640,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1734,Z6572,Z1734,Z1734⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4880⟩,⟨⟨(R u84 Z903 84),Z5763,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1922 u117 117),Z6862,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3029 57),(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5431,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,Z5986,Z1224,Z1224⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7578 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R Z4042 u60 60)⟩,⟨⟨Z473,(R Z5548 u93 93),Z473,Z473⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6374,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2556 u117 117),Z4779⟩,⟨⟨(R u71 Z745 71),(R Z5662 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z6718,Z1764,Z1764⟩,(R (R Z2874 u87 87) u117 117),(R (R Z4903 u60 60) u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5781 u60 60),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1962,(R Z6993 u28 28),Z1962,Z1962⟩,(R u126 Z3204 126),(R Z5296 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5358,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1038 23),(R Z5831 u127 127),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2030,Z7123,Z2030,Z2030⟩,Z3355⟩,⟨⟨(R u71 Z318 71),Z5466,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1317,Z6060,Z1317,Z1317⟩,⟨(R u108 Z2286 108),(R Z7651 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u107 Z529 107),(R (R Z5581 u93 93) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u80 Z1638 80),Z6468,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 Z2645 116),Z4826⟩,⟨⟨(R u80 Z807 80),(R Z5697 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u116 Z1847 116),(R Z6796 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2924,(R Z5034 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5394,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z5850 u60 60),Z1112,Z1112⟩,⟨Z2077,Z7222,Z2077,Z2077⟩,Z3449⟩,⟨⟨(R u71 Z367 71),(R (R Z5504 u60 60) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,Z6192,Z1384,Z1384⟩,⟨Z2429,(R Z7734 u28 28),Z2429,Z2429⟩,Z4502⟩,⟨⟨(R u108 Z587 108),Z5614,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1695 65),Z6532,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2703 116),Z4852⟩,⟨⟨(R u65 Z856 65),(R Z5730 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z6842 u28 28),Z1879,Z1879⟩,(R u121 Z2957 121),(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5413 u60 60) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R (R Z5871 u60 60) u117 117) u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u121 Z2128 121),(R Z7491 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3689⟩,⟨⟨Z440,(R (R Z5528 u93 93) u117 117),Z440,Z440⟩,⟨(R u84 Z1428 84),Z6268,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7771,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,(R Z4702 u60 60)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5645 u60 60),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1746,Z6582,Z1746,Z1746⟩,(R u126 Z2815 126),(R Z4885 u117 117)⟩,⟨⟨Z907,(R Z5767 u127 127),Z907,Z907⟩,⟨Z1928,Z6888,Z1928,Z1928⟩,(R u121 (R u107 Z3058 107) 121),(R Z5266 u60 60)⟩⟩,⟨⟨⟨Z267,Z5437,Z267,Z267⟩,⟨(R Z1232 u87 87),Z5994,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7588 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R Z4116 u60 60)⟩,⟨⟨Z480,(R (R Z5562 u93 93) u117 117),Z480,Z480⟩,⟨Z1554,Z6408,Z1554,Z1554⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4787⟩,⟨⟨(R u80 Z785 80),(R Z5668 u117 117),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z6725,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,Z2878,Z4949⟩,⟨⟨(R u84 Z1004 84),(R (R Z5785 u117 117) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u110 110),(R Z7000 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5308 u60 60) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5325 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5818,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2007 71),Z7084,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3304 126)⟩,⟨⟨Z287,Z5448,Z287,Z287⟩,⟨(R u121 Z1265 121),Z6004,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7594 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R Z4306 u60 60)⟩,⟨⟨Z486,(R Z5567 u93 93),Z486,Z486⟩,⟨Z1585,Z6422,Z1585,Z1585⟩,Z2596,Z4794⟩,⟨⟨(R u80 Z795 80),Z5684,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u107 Z1805 107),Z6739,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4983⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5839 u117 117),Z1077,Z1077⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7136 u28 28),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3375⟩,⟨⟨(R u71 Z326 71),(R Z5486 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1339 u94 94),Z6092,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7689 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4462 u60 60)⟩,⟨⟨Z548,Z5588,Z548,Z548⟩,⟨(R u80 Z1649 80),(R Z6494 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2658,Z4838⟩,⟨⟨(R u1 Z814 1),(R Z5702 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1854 116),Z6813,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2946 57),(R Z5054 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5399 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R Z5856 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2082,(R Z7249 u28 28),Z2082,Z2082⟩,Z3633⟩,⟨⟨(R u1 Z389 1),(R Z5511 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6212,Z1389,Z1389⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7743 u28 28),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4548 u60 60)⟩,⟨⟨Z609,Z5629,Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z6544 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u84 Z2711 84) 116),Z4862⟩,⟨⟨(R u84 Z891 84),(R Z5741 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1898,Z6849,Z1898,Z1898⟩,(R u121 Z2962 121),Z5235⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5421 u93 93),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 Z1191 23),Z5962,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u108 Z2166 108),(R Z7524 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3823⟩,⟨⟨Z461,(R Z5534 u93 93),Z461,Z461⟩,⟨(R u84 Z1435 84),Z6352,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),Z7790,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4743⟩,⟨⟨(R u80 Z689 80),(R (R Z5652 u60 60) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1757,Z6610,Z1757,Z1757⟩,Z2826,Z4891⟩,⟨⟨(R u23 Z935 23),(R Z5773 u127 127),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6920,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u108 Z3116 108),(R Z5275 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5824 u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2016 71),Z7102,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨Z292,(R Z5452 u60 60),Z292,Z292⟩,⟨(R u121 Z1277 121),Z6020,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7605,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z4340⟩,⟨⟨Z490,(R Z5574 u93 93),Z490,Z490⟩,⟨(R (R Z1604 u87 87) u127 127),Z6432,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,Z2613,Z4803⟩,⟨⟨(R u80 Z799 80),(R Z5689 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1819,Z6745,Z1819,Z1819⟩,(R u116 Z2911 116),(R Z5010 u60 60)⟩⟩,⟨⟨⟨Z35,Z5375,Z35,Z35⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5843 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2058,Z7147,Z2058,Z2058⟩,Z3422⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5492 u60 60),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1370,(R Z6130 u28 28),Z1370,Z1370⟩,⟨(R Z2344 u110 110),Z7700,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z4482⟩,⟨⟨(R u80 Z577 80),(R Z5596 u60 60),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1659,Z6502,Z1659,Z1659⟩,(R u116 Z2694 116),Z4843⟩,⟨⟨(R u65 Z843 65),(R Z5706 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6831,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2950 121),Z5203⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5405,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5860 u60 60),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u121 Z2115 121),Z7267,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3645⟩,⟨⟨(R u65 Z418 65),(R (R Z5517 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z6232,Z1393,Z1393⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7751 u28 28),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,(R Z4584 u60 60)⟩,⟨⟨(R Z646 u93 93),Z5633,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1724,(R Z6560 u28 28),Z1724,Z1724⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4867 u127 127)⟩,⟨⟨Z899,(R Z5751 u127 127),Z899,Z899⟩,⟨Z1919,Z6857,Z1919,Z1919⟩,(R u126 (R u121 Z2996 121) 126),Z5247⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5427 u93 93) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1220 84),Z5978,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7567,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z4002⟩,⟨⟨Z469,(R (R Z5541 u93 93) u127 127),Z469,Z469⟩,⟨Z1443,(R Z6362 u28 28),Z1443,Z1443⟩,(R u121 Z2542 121),(R Z4749 u60 60)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5659 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1761,Z6644,Z1761,Z1761⟩,Z2836,(R Z4898 u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z5778 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1956,(R Z6982 u28 28),Z1956,Z1956⟩,(R u126 Z3197 126),(R Z5290 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5350 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1025 23),(R Z5828 u117 117),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u71 Z2022 71),(R Z7118 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨Z296,(R Z5462 u60 60),Z296,Z296⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6052,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2279 108),(R Z7633 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z4364 u60 60)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5578 u93 93),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6452,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2635 u52 52) u179 179),(R Z4816 u93 93)⟩,⟨⟨(R u80 Z804 80),(R Z5694 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6756,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,Z2920,(R Z5019 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5381 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z5847 u117 117),Z1105,Z1105⟩,⟨Z2070,(R Z7205 u28 28),Z2070,Z2070⟩,Z3430⟩,⟨⟨(R u71 Z364 71),(R Z5498 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,Z6184,Z1378,Z1378⟩,⟨Z2401,Z7713,Z2401,Z2401⟩,Z4494⟩,⟨⟨(R u108 Z582 108),(R Z5606 u60 60),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1689 65),Z6514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4847 u60 60)⟩,⟨⟨(R u65 Z851 65),(R Z5715 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1862 108),(R Z6839 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2954 121),Z5210⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5410 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5866 u60 60),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7332,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3663⟩,⟨⟨(R u65 Z427 65),(R Z5525 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1424,Z6252,Z1424,Z1424⟩,⟨(R u80 Z2489 80),(R Z7760 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z4682⟩,⟨⟨(R Z651 u93 93),(R Z5641 u60 60),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1739,Z6574,Z1739,Z1739⟩,(R u126 Z2809 126),(R Z4881 u60 60)⟩,⟨⟨(R u84 Z904 84),(R Z5764 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1923 u117 117),Z6866,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3031 57),Z5255⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5432,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1225 84),Z5988,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7580,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R Z4044 u60 60)⟩,⟨⟨Z476,(R (R Z5549 u60 60) u93 93),Z476,Z476⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6392,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2560,Z4781⟩,⟨⟨(R u71 Z746 71),Z5664,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6720,Z1765,Z1765⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4935 u60 60)⟩,⟨⟨(R u84 Z1001 84),(R Z5782 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,(R Z6994 u28 28),Z1963,Z1963⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5359 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5833 u60 60) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2041,(R Z7128 u28 28),Z2041,Z2041⟩,Z3357⟩,⟨⟨(R u71 Z319 71),Z5468,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1322,(R Z6064 u28 28),Z1322,Z1322⟩,⟨(R u108 Z2294 108),Z7652,(R u108 Z2294 108),(R u108 Z2294 108)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5582 u60 60) u93 93) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1639,Z6472,Z1639,Z1639⟩,(R u116 Z2646 116),Z4831⟩,⟨⟨(R u80 Z808 80),(R Z5698 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u108 Z1849 108),(R Z6808 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2928,(R Z5040 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5395 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5851 u127 127),Z1114,Z1114⟩,⟨Z2078,(R Z7228 u28 28),Z2078,Z2078⟩,Z3495⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5505 u117 117) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1385,(R Z6194 u28 28),Z1385,Z1385⟩,⟨(R u107 Z2438 107),(R Z7736 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4506 u60 60)⟩,⟨⟨(R u108 Z588 108),(R Z5615 u60 60),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1698 65),(R Z6534 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 (R u84 Z2705 84) 116),Z4853⟩,⟨⟨Z864,(R Z5731 u127 127),Z864,Z864⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6843 u28 28),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z2958 121),(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5415 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5872 u60 60) u127 127),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2136,(R Z7502 u28 28),Z2136,Z2136⟩,Z3690⟩,⟨⟨Z452,(R Z5529 u93 93),Z452,Z452⟩,⟨(R u84 Z1431 84),Z6272,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7775,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5646 u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1750,Z6584,Z1750,Z1750⟩,(R u126 Z2816 126),Z4886⟩,⟨⟨Z908,Z5768,Z908,Z908⟩,⟨Z1931,Z6890,Z1931,Z1931⟩,(R u121 Z3059 121),Z5270⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5438,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1235,Z5996,Z1235,Z1235⟩,⟨(R u107 Z2230 107),(R Z7589 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z4200 u93 93)⟩,⟨⟨Z481,(R Z5563 u93 93),Z481,Z481⟩,⟨Z1557,(R Z6410 u28 28),Z1557,Z1557⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4788⟩,⟨⟨(R u80 Z787 80),Z5669,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6726,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,Z2888,(R Z4950 u60 60)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5786 u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1972 u110 110),Z7004,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5309 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5332 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5820,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2010 71),Z7089,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3305 126)⟩,⟨⟨Z288,Z5449,Z288,Z288⟩,⟨(R u121 Z1270 121),Z6008,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7596 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R Z4308 u60 60)⟩,⟨⟨Z487,(R (R Z5568 u93 93) u117 117),Z487,Z487⟩,⟨(R (R Z1600 u87 87) u93 93),Z6424,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u116 Z2598 116),Z4796⟩,⟨⟨(R u80 Z796 80),(R Z5685 u60 60),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u107 Z1808 107),Z6740,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u116 Z2905 116),(R Z4989 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5370,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5840,Z1079,Z1079⟩,⟨(R (R Z2053 u8 8) u39 39),Z7137,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3376⟩,⟨⟨(R u71 Z327 71),(R Z5487 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1340 u94 94),Z6124,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7690 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4472⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z5592,(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u80 Z1651 80),(R Z6496 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2659,Z4839⟩,⟨⟨(R u1 Z817 1),(R (R Z5703 u60 60) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1855 108),Z6818,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2947 57),(R (R Z5056 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5400,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R Z5857 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z7250 u28 28),Z2083,Z2083⟩,Z3641⟩,⟨⟨(R u1 Z392 1),(R Z5513 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6214,Z1390,Z1390⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7747 u28 28),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z4562⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5630 u60 60),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1706,(R Z6548 u28 28),Z1706,Z1706⟩,(R u116 (R u84 Z2712 84) 116),Z4863⟩,⟨⟨(R u84 Z892 84),(R Z5745 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,Z6851,Z1899,Z1899⟩,(R u121 Z2963 121),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5423 u93 93),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1197,Z5964,Z1197,Z1197⟩,⟨(R u108 Z2177 108),(R Z7526 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3854⟩,⟨⟨Z462,(R Z5537 u93 93),Z462,Z462⟩,⟨(R u84 Z1437 84),Z6356,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2518 57),Z7800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4744⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5656,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1758,Z6626,Z1758,Z1758⟩,Z2827,(R Z4892 u60 60)⟩,⟨⟨(R u84 Z945 84),Z5774,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6949 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u116 (R u108 Z3117 108) 116),(R Z5276 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5345,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5825,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2018 71),Z7107,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3319⟩,⟨⟨Z293,(R Z5453 u127 127),Z293,Z293⟩,⟨(R Z1282 u93 93),Z6028,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7607,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z4342⟩,⟨⟨Z491,(R (R Z5575 u60 60) u93 93),Z491,Z491⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6440,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,Z2630,Z4807⟩,⟨⟨(R u80 Z800 80),(R Z5691 u60 60),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1822,Z6751,Z1822,Z1822⟩,Z2914,Z5013⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5377,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5844,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2059,Z7149,Z2059,Z2059⟩,Z3424⟩,⟨⟨(R u71 Z361 71),(R Z5495 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z6136,Z1372,Z1372⟩,⟨(R Z2345 u110 110),Z7705,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z4486⟩,⟨⟨(R u80 Z578 80),(R Z5597 u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u1 Z1663 1),Z6506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 (R u84 Z2696 84) 116),Z4844⟩,⟨⟨(R u65 Z845 65),(R (R Z5707 u60 60) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),Z6832,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2951 121),Z5205⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5406 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5861 u127 127),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u121 Z2117 121),Z7308,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3647⟩,⟨⟨(R u65 Z421 65),(R (R Z5519 u60 60) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1421,Z6240,Z1421,Z1421⟩,⟨(R u108 Z2485 108),(R Z7753 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z4644 u60 60)⟩,⟨⟨Z647,(R Z5636 u60 60),Z647,Z647⟩,⟨Z1726,(R Z6566 u28 28),Z1726,Z1726⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4877⟩,⟨⟨(R u84 Z901 84),(R (R Z5752 u60 60) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1920 u117 117),Z6858,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z2997 121) 126),Z5248⟩⟩,⟨⟨⟨Z189,(R Z5428 u93 93),Z189,Z189⟩,⟨(R u84 Z1221 84),Z5980,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7568 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z4022⟩,⟨⟨Z470,(R Z5544 u93 93),Z470,Z470⟩,⟨Z1461,(R Z6364 u28 28),Z1461,Z1461⟩,(R u121 Z2547 121),(R Z4750 u127 127)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5660,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1762,Z6672,Z1762,Z1762⟩,(R u23 Z2838 23),(R (R Z4899 u60 60) u117 117)⟩,⟨⟨(R u84 Z998 84),(R Z5779 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,Z6991,Z1957,Z1957⟩,(R u126 Z3200 126),Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1027 23),Z5829,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u71 Z2023 71),Z7121,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨Z297,(R Z5463 u127 127),Z297,Z297⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6056,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),(R Z7643 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z4376 u93 93)⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z5579 u60 60) u93 93),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6456 u28 28),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u116 Z2642 116),(R Z4820 u93 93)⟩,⟨⟨(R u80 Z805 80),Z5695,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1845,Z6759,Z1845,Z1845⟩,(R u116 Z2921 116),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5391,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R (R Z5848 u60 60) u117 117),Z1106,Z1106⟩,⟨Z2072,(R Z7217 u28 28),Z2072,Z2072⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5501 u60 60),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1379,Z6188,Z1379,Z1379⟩,⟨Z2404,Z7718,Z2404,Z2404⟩,Z4496⟩,⟨⟨(R u80 Z583 80),Z5610,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1692 65),Z6516,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4848 u127 127)⟩,⟨⟨(R u65 Z853 65),Z5725,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6840 u28 28),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2955 121),(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z87,(R Z5411 u127 127),Z87,Z87⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5868 u60 60) u127 127),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7355 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3665⟩,⟨⟨(R u65 Z430 65),(R Z5526 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1425 84),(R Z6256 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u80 Z2490 80),(R Z7762 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,(R Z4686 u60 60)⟩,⟨⟨Z652,(R Z5642 u127 127),Z652,Z652⟩,⟨Z1743,Z6576,Z1743,Z1743⟩,(R u126 Z2812 126),(R Z4882 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5765,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,Z6869,Z1924,Z1924⟩,(R u121 (R u107 Z3047 107) 121),(R Z5256 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5433,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1226 84),(R Z5990 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7582,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z4064⟩,⟨⟨Z478,(R (R Z5550 u93 93) u127 127),Z478,Z478⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6404,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4782 u60 60)⟩,⟨⟨(R u71 Z748 71),Z5666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z6721 u28 28),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,(R (R Z2876 u87 87) u127 127),Z4944⟩,⟨⟨(R u84 Z1002 84),(R Z5783 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1966,(R Z6995 u28 28),Z1966,Z1966⟩,Z3231,(R Z5301 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5360,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5835 u60 60),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2042,(R Z7129 u28 28),Z2042,Z2042⟩,Z3359⟩,⟨⟨(R u71 Z320 71),(R Z5471 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1328,Z6068,Z1328,Z1328⟩,⟨Z2295,Z7655,Z2295,Z2295⟩,(R Z4412 u93 93)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u80 Z1640 80),Z6476,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 Z2647 116),Z4833⟩,⟨⟨(R u80 Z809 80),Z5699,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1851,Z6810,Z1851,Z1851⟩,(R u57 Z2939 57),(R Z5045 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5396 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R (R Z5852 u60 60) u127 127),Z1118,Z1118⟩,⟨Z2079,Z7241,Z2079,Z2079⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5506 u60 60),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1386,(R Z6196 u28 28),Z1386,Z1386⟩,⟨(R u107 Z2440 107),(R Z7740 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z4510 u127 127)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z5616 u127 127),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u65 Z1700 65),(R Z6536 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R u84 Z2707 84) 116),Z4856⟩,⟨⟨Z869,(R Z5736 u60 60),Z869,Z869⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6845 u28 28),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2959 121),(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5417 u60 60) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5956,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7512 u28 28),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3691⟩,⟨⟨Z453,(R (R Z5530 u60 60) u93 93),Z453,Z453⟩,⟨Z1432,Z6276,Z1432,Z1432⟩,⟨(R u80 Z2500 80),Z7777,(R u80 Z2500 80),(R u80 Z2500 80)⟩,(R Z4722 u60 60)⟩,⟨⟨(R u80 Z679 80),(R (R Z5648 u60 60) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1752,Z6592,Z1752,Z1752⟩,(R u126 Z2818 126),(R Z4887 u60 60)⟩,⟨⟨Z909,Z5769,Z909,Z909⟩,⟨Z1937,(R Z6891 u28 28),Z1937,Z1937⟩,(R u121 (R u107 Z3060 107) 121),Z5271⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5439 u117 117),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),Z5998,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2241 107),(R Z7590 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z4240 u117 117)⟩,⟨⟨Z483,(R (R Z5564 u60 60) u93 93),Z483,Z483⟩,⟨Z1560,(R Z6412 u28 28),Z1560,Z1560⟩,(R u116 Z2587 116),Z4789⟩,⟨⟨(R u80 Z788 80),(R Z5670 u60 60),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u107 Z1793 107),Z6735,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4951 u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5787 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1974 u110 110),Z7008,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5310 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5338 u60 60) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),(R Z5821 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2012 71),(R Z7097 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z290,(R Z5450 u117 117),Z290,Z290⟩,⟨(R u121 Z1271 121),Z6010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7597,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z4322⟩,⟨⟨Z488,(R Z5569 u93 93),Z488,Z488⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6428,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u116 Z2602 116),(R Z4797 u60 60)⟩,⟨⟨(R u80 Z797 80),(R Z5686 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1814,Z6741,Z1814,Z1814⟩,(R u116 Z2909 116),(R Z5000 u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5371 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5841 u60 60),Z1082,Z1082⟩,⟨(R (R Z2055 u8 8) u39 39),Z7140,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3380⟩,⟨⟨(R u71 Z329 71),Z5488,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z6126,Z1341,Z1341⟩,⟨Z2336,(R Z7692 u28 28),Z2336,Z2336⟩,Z4474⟩,⟨⟨(R u80 Z573 80),(R Z5594 u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1652 80),Z6498,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2665,Z4841⟩,⟨⟨(R u1 Z819 1),(R (R Z5704 u117 117) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 Z1856 116),(R Z6819 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5401 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R (R Z5858 u60 60) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z7252 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3642⟩,⟨⟨(R u1 Z398 1),(R Z5515 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z6216,Z1391,Z1391⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7748 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z4578⟩,⟨⟨Z629,(R Z5631 u127 127),Z629,Z629⟩,⟨Z1712,(R Z6550 u28 28),Z1712,Z1712⟩,(R u116 Z2713 116),Z4865⟩,⟨⟨(R u84 Z894 84),(R (R Z5748 u60 60) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,Z6855,Z1902,Z1902⟩,(R u121 Z2964 121),Z5244⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z5425 u93 93),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5968,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z2187 u110 110),(R Z7530 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3866⟩,⟨⟨Z464,(R (R Z5538 u93 93) u117 117),Z464,Z464⟩,⟨(R u84 Z1438 84),Z6358,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),Z7809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4746⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5657,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1759,Z6632,Z1759,Z1759⟩,Z2830,(R Z4893 u127 127)⟩,⟨⟨(R u84 Z952 84),Z5776,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1951,(R Z6961 u28 28),Z1951,Z1951⟩,(R u126 (R u121 Z3156 121) 126),Z5285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5348 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R Z5826 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),(R Z7108 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨Z294,Z5454,Z294,Z294⟩,⟨Z1288,Z6036,Z1288,Z1288⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7613,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z4358⟩,⟨⟨Z492,(R (R Z5576 u93 93) u127 127),Z492,Z492⟩,⟨Z1606,Z6446,Z1606,Z1606⟩,Z2632,(R Z4811 u60 60)⟩,⟨⟨(R u80 Z801 80),(R Z5692 u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1825,Z6753,Z1825,Z1825⟩,(R u116 Z2916 116),Z5016⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5845 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2068,Z7153,Z2068,Z2068⟩,Z3425⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5496,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1373,Z6138,Z1373,Z1373⟩,⟨(R Z2346 u110 110),Z7707,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4490⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z5598,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u1 Z1666 1),Z6508,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2697 116),(R Z4845 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5712,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1860 116),Z6833,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2952 121),(R Z5206 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5407 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5862 u60 60) u127 127),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u121 Z2119 121),Z7309,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3651⟩,⟨⟨(R u65 Z422 65),(R Z5521 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),Z6244,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2486 108),(R Z7754 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z4650⟩,⟨⟨(R Z649 u93 93),(R Z5639 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1729,(R Z6568 u28 28),Z1729,Z1729⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4878⟩,⟨⟨(R u84 Z902 84),Z5762,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1921 u117 117),Z6860,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 (R u121 Z2998 121) 126),Z5253⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5429 u60 60) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,Z5984,Z1223,Z1223⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7577,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z4038⟩,⟨⟨Z472,(R Z5545 u93 93),Z472,Z472⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6370,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),Z4777⟩,⟨⟨(R u71 Z742 71),(R Z5661 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z6680,Z1763,Z1763⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4901 u60 60)⟩,⟨⟨(R u84 Z999 84),Z5780,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,(R Z6992 u28 28),Z1960,Z1960⟩,(R u126 Z3201 126),Z5295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5830 u60 60),Z1032,Z1032⟩,⟨Z2024,Z7122,Z2024,Z2024⟩,Z3353⟩,⟨⟨Z298,Z5465,Z298,Z298⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6058,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2281 108),(R Z7647 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z4396 u93 93)⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5580 u93 93) u127 127),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1637,Z6460,Z1637,Z1637⟩,(R u116 Z2643 116),(R (R Z4824 u60 60) u93 93)⟩,⟨⟨(R u80 Z806 80),(R Z5696 u60 60),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u108 Z1846 108),(R Z6769 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2923 116),Z5029⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5849 u117 117) u127 127),Z1108,Z1108⟩,⟨Z2076,Z7220,Z2076,Z2076⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R Z5502 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,Z6190,Z1381,Z1381⟩,⟨(R u107 Z2428 107),(R Z7733 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R Z4498 u117 117)⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z5612,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u65 Z1694 65),Z6524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u84 Z2702 84) 116),Z4849⟩,⟨⟨(R u65 Z854 65),Z5729,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6841 u28 28),Z1871,Z1871⟩,(R u121 Z2956 121),(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5412 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5869 u60 60) u117 117),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u121 Z2126 121),(R Z7357 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3670⟩,⟨⟨(R u65 Z431 65),(R Z5527 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z6260,Z1427,Z1427⟩,⟨(R u108 Z2497 108),Z7769,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R Z4688 u60 60)⟩,⟨⟨Z657,Z5644,Z657,Z657⟩,⟨Z1744,Z6580,Z1744,Z1744⟩,(R u126 Z2813 126),Z4884⟩,⟨⟨(R u84 Z906 84),(R Z5766 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,Z6875,Z1925,Z1925⟩,(R u121 Z3048 121),(R Z5257 u127 127)⟩⟩,⟨⟨⟨Z247,Z5435,Z247,Z247⟩,⟨Z1228,(R Z5992 u28 28),Z1228,Z1228⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7587,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z4114 u60 60)⟩,⟨⟨Z479,(R Z5560 u93 93),Z479,Z479⟩,⟨Z1553,Z6406,Z1553,Z1553⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4783 u127 127)⟩,⟨⟨(R u71 Z751 71),Z5667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6723,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4947⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5784 u60 60) u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1969,(R Z6996 u28 28),Z1969,Z1969⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5305 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5361 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5837 u60 60) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2044,(R Z7130 u28 28),Z2044,Z2044⟩,Z3372⟩,⟨⟨(R u71 Z322 71),(R Z5472 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1336 u94 94),Z6074,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2310,Z7659,Z2310,Z2310⟩,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z540,(R (R Z5584 u60 60) u93 93),Z540,Z540⟩,⟨Z1641,Z6484,Z1641,Z1641⟩,(R u116 Z2649 116),Z4835⟩,⟨⟨(R u80 Z810 80),(R Z5700 u60 60),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6811,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2941 57),(R Z5049 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5397,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R Z5853 u117 117),Z1121,Z1121⟩,⟨Z2080,Z7243,Z2080,Z2080⟩,Z3550⟩,⟨⟨(R u71 Z370 71),(R (R Z5508 u60 60) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,Z6200,Z1387,Z1387⟩,⟨(R Z2451 u127 127),(R Z7741 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4542⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z5625,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R u65 Z1701 65),(R Z6538 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4857 u60 60)⟩,⟨⟨Z882,(R Z5737 u127 127),Z882,Z882⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z6847 u28 28),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,(R u121 Z2960 121),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5419 u93 93),Z141,Z141⟩,⟨Z1182,Z5958,Z1182,Z1182⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z7522 u28 28),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3696⟩,⟨⟨Z456,(R (R Z5531 u93 93) u127 127),Z456,Z456⟩,⟨Z1433,Z6292,Z1433,Z1433⟩,⟨Z2507,Z7781,Z2507,Z2507⟩,(R Z4724 u60 60)⟩,⟨⟨(R u80 Z680 80),(R (R Z5649 u117 117) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1755,Z6600,Z1755,Z1755⟩,(R Z2821 u117 117),(R Z4888 u127 127)⟩,⟨⟨Z910,Z5771,Z910,Z910⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6907 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u116 (R u108 Z3105 108) 116),Z5272⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5441 u60 60),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),Z6000,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7591 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R Z4246 u60 60)⟩,⟨⟨Z484,(R (R Z5565 u93 93) u127 127),Z484,Z484⟩,⟨(R u23 Z1562 23),Z6416,(R u23 Z1562 23),(R u23 Z1562 23)⟩,(R u116 Z2589 116),Z4791⟩,⟨⟨(R u80 Z790 80),(R Z5671 u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1794,Z6737,Z1794,Z1794⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4964 u60 60)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5788 u60 60) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1975 u110 110),Z7048,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3301 126),(R (R Z5312 u60 60) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25443 ok25443)
