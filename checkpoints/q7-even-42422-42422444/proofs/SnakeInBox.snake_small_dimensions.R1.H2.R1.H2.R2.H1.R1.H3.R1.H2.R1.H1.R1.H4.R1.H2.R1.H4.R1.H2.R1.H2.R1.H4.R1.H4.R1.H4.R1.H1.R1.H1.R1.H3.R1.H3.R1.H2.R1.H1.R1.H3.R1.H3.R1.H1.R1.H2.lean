import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008905279020367883) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1035933474257109050) (lf 113263322349706) (lf 113263322349706)) (node (lf 136356019617974) (lf 1130507971080994852) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 221195) (lf 105561572507659) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1026906484061798428) (lf 11879702699) (lf 11879702699)) (node (lf 6376071191) (lf 1080969471202115648) (lf 6376071191) (lf 6376071191)) (node (lf 3277079) (lf 138003608223832) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 125353386295396) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1008900882987483180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 126450951569484) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 108861583835156) (lf 3244363) (lf 3244363))) (node (node (lf 1946329101) (lf 8486367048604578218008) (lf 1946329101) (lf 1946329101)) (node (lf 15235342531) (lf 8855473082258443518004) (lf 15235342531) (lf 15235342531)) (node (lf 62129856897103) (lf 16845438984) (lf 62129856897103) (lf 62129856897103)) (node (lf 864774700399067160) (lf 122058542137406) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 1597575) (lf 100064886882358) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 85767947239452) (lf 1351817) (lf 1351817)) (node (lf 7449731147) (lf 126450682921018) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640382) (lf 1130500274902138922) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 774698310208405636) (lf 6040420363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 9150395803058917769260) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 1035937872303718472) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162411) (lf 765686709349597192) (lf 3162411) (lf 3162411))) (node (node (lf 99516339658901) (lf 136348502573176) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559221) (lf 819754094268170292) (lf 12953559221) (lf 12953559221)) (node (lf 65428391780391) (lf 1080989262411497562) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 7305766419586253045782) (lf 3375461) (lf 3375461))) (node (node (lf 12953297041) (lf 1035911484024651800) (lf 12953297041) (lf 12953297041)) (node (lf 6912794691) (lf 8412580088802280210486) (lf 6912794691) (lf 6912794691)) (node (lf 1080995317645164718) (lf 1130512367516958732) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 819740903416971292) (lf 122059750096976) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 2483200005) (lf 109960491499578) (lf 2483200005) (lf 2483200005)) (node (lf 95668988559498) (lf 864776898818342940) (lf 95668988559498) (lf 95668988559498)) (node (lf 62127843434573) (lf 125351439925306) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293443) (lf 138000521166896) (lf 3293443) (lf 3293443))) (node (node (lf 1695883) (lf 8456339467) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1035922479140782124) (lf 12953460881) (lf 12953460881)) (node (lf 1567305452923486236) (lf 1008916276150272072) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3473717) (lf 999873890375893000) (lf 3473717) (lf 3473717))) (node (node (lf 100065759912070) (lf 774702705905336344) (lf 100065759912070) (lf 100065759912070)) (node (lf 69823216705591) (lf 864790090541957172) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 1035951068054077536) (lf 1892581) (lf 1892581)) (node (lf 3309935) (lf 114360215797796) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 8486529178191163850776) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 1008906378532192310) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 1130534358286712852) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1035913685262712860))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1116978477548535836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080978823360086160) (lf 900825485704495168) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178765) (lf 1130534361105285182) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 8456454151) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 900814491930394668) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338129) (lf 126450683035724) (lf 6510338129) (lf 6510338129)) (node (lf 3522881) (lf 96766418878476) (lf 3522881) (lf 3522881))) (node (node (lf 32437673631771) (lf 819738701105381400) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575613) (lf 1035926877187440692) (lf 12953575613) (lf 12953575613)) (node (lf 1117024664420122824) (lf 126452293779558) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3506553) (lf 104465013653546) (lf 3506553) (lf 3506553))) (node (node (lf 12148056227) (lf 7379472334386467536924) (lf 12148056227) (lf 12148056227)) (node (lf 14027399305) (lf 1008906380545622070) (lf 14027399305) (lf 14027399305)) (node (lf 1728691) (lf 1130494776270176282) (lf 1728691) (lf 1728691)) (lf 1035922481624170540)))) (node (node (node (node (lf 286731) (lf 1026919680415924276) (lf 286731) (lf 286731)) (node (lf 10847144912193109417990) (lf 819740897981153308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167996997) (lf 109956263641146) (lf 5167996997) (lf 5167996997)) (node (lf 206716307161176) (lf 1130525563267301412) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 109960491647048) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8855473069064303984668) (lf 11745452199) (lf 11745452199)) (node (lf 6375923735) (lf 1026926275271098432) (lf 6375923735) (lf 6375923735)) (node (lf 3195163) (lf 7010393326728413020168) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 126452897759334) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 1026915281496997932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 195719848542276) (lf 131948912394316) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293521) (lf 855765298966937620) (lf 3293521) (lf 3293521))) (node (node (lf 103914386186381) (lf 900803493458673688) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505150531) (lf 900819985864540214) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076833871) (lf 1130517864806744072) (lf 61030076833871) (lf 61030076833871)) (node (lf 83571944030232) (lf 114362363281476) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 1335443) (lf 1026920779659116598) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 85769020981276) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 8456339514) (lf 14027448523) (lf 14027448523)) (node (lf 17249018049) (lf 1130512369530224682) (lf 17249018049) (lf 17249018049))) (node (node (lf 253969) (lf 123154631229516) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 7379517379178834346028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087579) (lf 109959619117128) (lf 6376087579) (lf 6376087579)) (node (lf 3309867) (lf 108860778528776) (lf 3309867) (lf 3309867))) (node (node (lf 12147957909) (lf 7379400274593406222360) (lf 12147957909) (lf 12147957909)) (node (lf 12685058205) (lf 819754096684089396) (lf 12685058205) (lf 12685058205)) (node (lf 13208400238163494748198) (lf 1080990361923141722) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 936831191771381782) (lf 3506533) (lf 3506533))) (node (node (lf 15101075601) (lf 1008889885857890328) (lf 15101075601) (lf 15101075601)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713616) (lf 1130534357749841932) (lf 202317723713616) (lf 202317723713616)) (node (lf 864776894657298443) (lf 130856782774366) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 10000343173) (lf 125351036928011) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 8412616103305648078876) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 126450951569466) (lf 62128917192781) (lf 62128917192781)) (node (lf 3416479) (lf 16845946950) (lf 3416479) (lf 3416479))) (node (node (lf 927837190414745734) (lf 125353654517850) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 7379562415175108132908) (lf 3691421747) (lf 3691421747)) (node (lf 8523620447) (lf 1026930674659786824) (lf 8523620447) (lf 8523620447)) (node (lf 3522871) (lf 675616915825278988) (lf 3522871) (lf 3522871))) (node (node (lf 48929945346069) (lf 7379508360984463310872) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251522628260181950494) (lf 864790092957876276) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16711999689) (lf 1080987064327864416) (lf 16711999689) (lf 16711999689)) (node (lf 3457393) (lf 93469628776486) (lf 3457393) (lf 3457393))) (node (node (lf 12013887651) (lf 1026904286380720152) (lf 12013887651) (lf 12013887651)) (node (lf 12101424440460528091144) (lf 1080963973643862070) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 811059) (lf 1130496975025029142) (lf 811059) (lf 811059)) (lf 1116978478823964700))) (node (node (node (lf 1630343) (lf 105562445135936) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1035913683048022044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 105559156686912) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 1130534361507938372) (lf 3326221) (lf 3326221))) (node (node (lf 14027202705) (lf 1026943869403299936) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 1035922479140929580) (lf 169328347742228) (lf 169328347742228)) (node (lf 140752589668560) (lf 8456454220) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 9395961868) (lf 3227973) (lf 3227973))) (node (node (lf 50031738707987) (lf 8855256894083166552088) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231151792) (lf 1008905279020679220) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1630363545429098538) (lf 1117024657037197418) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 855777393594843178) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 8412490002516081475612) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829174317131) (lf 1026920779055136822) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121147495) (lf 1130507970409906202) (lf 8121147495) (lf 8121147495)) (lf 1116987274916986924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964502642695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 8264961085922410414108) (lf 15503581351) (lf 15503581351)) (node (lf 5167947789) (lf 1035937872303685690) (lf 5167947789) (lf 5167947789)) (node (lf 2056429) (lf 16845684774) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 109960223342664) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 85770363551772) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315682838) (lf 1035933474525855808) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 3227941) (lf 7305586267904576503816) (lf 3227941) (lf 3227941))) (node (node (lf 29139004465171) (lf 131948912394247) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220062870) (lf 1035922480751755308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 195719848296484) (lf 136347898544204) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490139) (lf 91269531746326) (lf 3490139) (lf 3490139))) (node (node (lf 2080595991) (lf 8486403077401597247512) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 1035927976698921014) (lf 13490495683) (lf 13490495683)) (node (lf 110620845065368920025317422) (lf 1130485979237498892) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026904284635267083) (lf 114362497499206) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 1089541) (lf 1080963975456096310) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 7114276922) (lf 13893198023) (lf 13893198023)) (node (lf 1157561459784024256) (lf 1130525563669954602) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 253959) (lf 126450682920971) (lf 253959) (lf 253959)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 109958277054536) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 130851011411976) (lf 3457325) (lf 3457325))) (node (node (lf 6641530511650192507012) (lf 8486204919017992585240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738356244527) (lf 98962086772788) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040911015) (lf 136347495776346) (lf 16040911015) (lf 16040911015)) (node (lf 3424615) (lf 7453250302382673575962) (lf 3424615) (lf 3424615))) (node (node (lf 123158188490896) (lf 1116976278525394968) (lf 123158188490896) (lf 123158188490896)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 16175194321) (lf 1130496974890811412) (lf 16175194321) (lf 16175194321)) (node (lf 85771235721244) (lf 1071961172301512766) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 11074117765) (lf 7114014731) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 8456585274) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3547567) (lf 16846143582) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 7114276871) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 864785693569187884) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 1080973869248757832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506491) (lf 7231817308207136849932) (lf 3506491) (lf 3506491))) (node (node (lf 1261056275853262856) (lf 8412526029114077249560) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12886466734) (lf 8412616116499787612212) (lf 12886466734) (lf 12886466734)) (node (lf 1974501) (lf 1035953267077333092) (lf 1974501) (lf 1974501)) (node (lf 3391859) (lf 108862791794726) (lf 3391859) (lf 3391859))) (node (node (lf 55528357404707) (lf 1035911485635477528) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490512069) (lf 1035927976699183158) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 1130511268676403222) (lf 2023651) (lf 2023651)) (lf 819749693805658123))) (node (node (node (lf 9740205138888510980100) (lf 105560230330379) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 85770363420700) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 105560230428736) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 1130534361642156102) (lf 3260687) (lf 3260687))) (node (node (lf 3422724115) (lf 123154363039840) (lf 3422724115) (lf 3422724115)) (node (lf 103366241173652) (lf 1008900880974168108) (lf 103366241173652) (lf 103366241173652)) (node (lf 6778806339) (lf 1080987063388209228) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 891789697939456012) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897410068490) (lf 83567984459800) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 1080962874132348980) (lf 5570601027) (lf 5570601027)) (node (lf 16175177901) (lf 1130480481410842632) (lf 16175177901) (lf 16175177901)) (node (lf 3441023) (lf 114361021104176) (lf 3441023) (lf 3441023))) (node (node (lf 12148056197) (lf 9150359765465805717532) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 1080963973644107830) (lf 58829979607107) (lf 58829979607107)) (node (lf 1040503) (lf 1130517866014703642) (lf 1040503) (lf 1040503)) (lf 819754097288069172)))) (node (node (node (node (lf 1335429) (lf 900819985864507399) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 8855256896282189807644) (lf 1368229) (lf 1368229)) (node (lf 6376005711) (lf 109959619084346) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 1130517866820010022) (lf 1941693) (lf 1941693))) (node (node (lf 95118293082253) (lf 1117002668079775816) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688749) (lf 7379508371979579588652) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288921) (lf 1116998269160849472) (lf 6510288921) (lf 6510288921)) (node (lf 3227943) (lf 6272631650169745866760) (lf 3227943) (lf 3227943))) (node (node (lf 10182836931262867980292) (lf 9329164394) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629418) (lf 819754092120686644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062975421309026468) (lf 1080987063388209242) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211615) (lf 114359276273686) (lf 3211615) (lf 3211615))) (node (node (lf 6375596055) (lf 900803496814116888) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 100064014319670) (lf 15369543813) (lf 15369543813)) (node (lf 131957436235982) (lf 1130496974353940492) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116976279532273688) (lf 114362765934666) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630585349) (lf 105557411708939) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 8412580074508629049372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1026943867054456890) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 1130511270421233712) (lf 3219847) (lf 3219847))) (node (node (lf 1187975) (lf 131950724382796) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 900814488306401324) (lf 12953460909) (lf 12953460909)) (node (lf 745501) (lf 8412724213885960978504) (lf 745501) (lf 745501)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873))) (node (node (lf 100615582834835) (lf 774702704831594520) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356211743) (lf 1116991671687921716) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870067985174806694) (lf 136347898544218) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 855768597501820954) (lf 3441003) (lf 3441003))) (node (node (lf 2885984291) (lf 1008889886529028120) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 8855337975369133785142) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177905) (lf 1130512368053829652) (lf 16175177905) (lf 16175177905)) (node (lf 1008892084880637959) (lf 999907975236354118) (lf 1008892084880637959) (lf 1008892084880637959)))) (node (node (node (lf 13221798021) (lf 136348502523962) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1026906483658948636) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 900825484630753344) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 131948912263175) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 8265042159511796252716) (lf 12148170899) (lf 12148170899)) (node (lf 15034212558) (lf 1080973870188331080) (lf 15034212558) (lf 15034212558)) (node (lf 3375425) (lf 8781343810401557757964) (lf 3375425) (lf 3375425))) (node (node (lf 10268893321) (lf 819738698957897752) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 900818889976905780) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712081609) (lf 1080989263351119972) (lf 16712081609) (lf 16712081609)) (node (lf 3408249) (lf 122056931524646) (lf 3408249) (lf 3408249))) (node (node (lf 55528894275589) (lf 9150666008041444212760) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512009) (lf 8412724203990356328502) (lf 13490512009) (lf 13490512009)) (node (lf 2056403) (lf 137998776336406) (lf 2056403) (lf 2056403)) (lf 900814492802809900))) (node (node (node (lf 13490135177) (lf 1080969473014235200) (lf 13490135177) (lf 13490135177)) (node (lf 7449468971) (lf 8855446047466539712540) (lf 7449468971) (lf 7449468971)) (node (lf 1720468) (lf 1008911876090445888) (lf 1720468) (lf 1720468)) (node (lf 3227925) (lf 1130534361910591562) (lf 3227925) (lf 3227925))) (node (node (lf 3422773267) (lf 125351439925259) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 1080958476085837868) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 125351439925324) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 91269397528596) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 7379562404179991855128) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1008905281033994292) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 1130493675550572552) (lf 62129856929895) (lf 62129856929895)) (node (lf 774702701744422923) (lf 999895880608448560) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 125906229502117) (lf 7084360458003596869660) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 900825483422728250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974903) (lf 1130494776941264932) (lf 974903) (lf 974903)) (lf 900818886352863243))))) (node (node (node (node (node (lf 286725) (lf 1008905281906409524) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 8412526031313100505116) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 105560230330426) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 1130512369127571492) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 105562445430848) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 8855464061865049227292) (lf 11879702695) (lf 11879702695)) (node (lf 5973270551) (lf 105561572720704) (lf 5973270551) (lf 5973270551)) (node (lf 3293463) (lf 138004682096728) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 125352782102539) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1026915280154820652) (lf 105015642841255) (lf 105015642841255)) (node (lf 1035953273856082082) (lf 1080990361923141708) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 114359142055956) (lf 3178833) (lf 3178833))) (node (node (lf 10537361557) (lf 864774698452910104) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 1035926878798266420) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574799) (lf 1130507969201946632) (lf 69826572574799) (lf 69826572574799)) (node (lf 864774695634010123) (lf 130854635290686) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 1204363) (lf 100064886997046) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 1008892084880883740) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 7114162234) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563509310) (lf 16845717546) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 774704907479523466) (lf 9328869452) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446929) (lf 810742499382820908) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426767385) (lf 109958276939848) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195179) (lf 792708307113869320) (lf 3195179) (lf 3195179))) (node (node (lf 10537345173) (lf 136348771008632) (lf 10537345173) (lf 10537345173)) (node (lf 12953559213) (lf 8264961099116549947444) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 1117018059967332442) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 882787996242837526) (lf 3391845) (lf 3391845))) (node (node (lf 15100780689) (lf 83569997873176) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 8486367065097252634678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 1130514566540247052) (lf 131407076245678) (lf 131407076245678)) (node (lf 85765799510027) (lf 130855843250256) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 4630683653) (lf 9060433978) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 900805692481929244) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1080989262411497530) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 1130525564072607792) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 123151745499147) (lf 1433735) (lf 1433735)) (node (lf 16174817457) (lf 94565114003500) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 8486529204579442917448) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 1071931485487562760) (lf 3522869) (lf 3522869))) (node (node (lf 100065692762246) (lf 9150359763266782461976) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705583) (lf 8412580087702768582708) (lf 69823216705583) (lf 69823216705583)) (node (lf 16712081639) (lf 1080987063388291168) (lf 16712081639) (lf 16712081639)) (node (lf 3375473) (lf 11006574628) (lf 3375473) (lf 3375473))) (node (node (lf 11476967587) (lf 1026904285038542872) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1026920777310109750) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 1130488178931875862) (lf 974947) (lf 974947)) (lf 1035913685531148316))) (node (node (node (lf 1122439) (lf 105562176585792) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 85770363306012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898670224) (lf 8855337980866691924032) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3195149) (lf 1130512371275055172) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 9060728922) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 94564040409132) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690018385) (lf 7114276940) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 107761535320076) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 8412535036313332006936) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575601) (lf 98963160662068) (lf 12953575601) (lf 12953575601)) (node (lf 61030076604459) (lf 9150666050922397696102) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 108863060230186) (lf 3539321) (lf 3539321))) (node (node (lf 15369281699) (lf 774704902915325980) (lf 15369281699) (lf 15369281699)) (node (lf 936859236700815496) (lf 8486529194683838267446) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1126035161941164210) (lf 1130496975293464602) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 94567328989228)))) (node (node (node (node (lf 286739) (lf 1035926879402246196) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7379517370382741323804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 109957203165242) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924184) (lf 1130534359360454692) (lf 25233924184) (lf 25233924184))) (node (node (lf 1400971) (lf 1008916276754251848) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1035913684658733084) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856315781190) (lf 8855464081656258527296) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3277083) (lf 630578720528236552) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1035922479409578028) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 195719848542244) (lf 8456585292) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 891794095985967124) (lf 3342673) (lf 3342673))) (node (node (lf 10537312397) (lf 900803494398197784) (lf 10537312397) (lf 10537312397)) (node (lf 55530505183301) (lf 100060658876470) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833839) (lf 137997836812296) (lf 61030076833839) (lf 61030076833839)) (node (lf 83568923705351) (lf 13154058308) (lf 83568923705351) (lf 83568923705351)))) (node (node (node (lf 1597587) (lf 1035927978913873974) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1080949679992553500) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 123151745499194) (lf 14027448519) (lf 14027448519)) (node (lf 17248952545) (lf 1130514568553513002) (lf 17248952545) (lf 17248952545))) (node (node (lf 647185) (lf 125353386082380) (lf 647185) (lf 647185)) (node (lf 91882494649641645491191824) (lf 819749695282135084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586635) (lf 1008916274136957000) (lf 6107586635) (lf 6107586635)) (node (lf 3375405) (lf 114358336749576) (lf 3375405) (lf 3375405))) (node (node (lf 10537312389) (lf 702645109854011416) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 864790088797077556) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012120989734) (lf 1117019159478976602) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539301) (lf 1071939182068957206) (lf 3539301) (lf 3539301))) (node (node (lf 105563586494608) (lf 1026904284635807768) (lf 105563586494608) (lf 105563586494608)) (node (lf 1035937878814244998) (lf 864791192469504054) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 202317723713584) (lf 1130485979774369812) (lf 202317723713584) (lf 202317723713584)) (node (lf 864776899690758172) (lf 891817185730150462) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 11074084997) (lf 125353654517818) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8486403079600620503068) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1080990361923141690) (lf 62127843418129) (lf 62127843418129)) (node (lf 3449251) (lf 16845979722) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 126452897726554) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 864785691555921964) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701855) (lf 1035937872572366920) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 6125012663782550487052) (lf 3359035) (lf 3359035))) (node (node (lf 48929945346057) (lf 810731500911099928) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691372719) (lf 900818886621462580) (lf 106115691372719) (lf 106115691372719)) (node (lf 2040039) (lf 1117015861346893920) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 96768163708966) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 1035911484293300248) (lf 15235113123) (lf 15235113123)) (node (lf 12101460469257547055112) (lf 100064014467126) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 679987) (lf 1130500273559961622) (lf 679987) (lf 679987)) (lf 85770362912779))) (node (node (node (lf 1122313) (lf 1026926274868150283) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 85769021243420) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 1008911876090331200) (lf 745555) (lf 745555)) (node (lf 3162383) (lf 1130514570432561222) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 94565114150956) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 1026943867054456908) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 122055186694156) (lf 3342661) (lf 3342661))) (node (node (lf 85231410240267290920763402) (lf 819738703521300504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1026919677798596660) (lf 1597507) (lf 1597507)) (node (lf 1630363545428901930) (lf 131949851967594) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359103) (lf 8781505956480817807402) (lf 3359103) (lf 3359103))) (node (node (lf 12148121765) (lf 8486276978811053899804) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 1035927976967716918) (lf 50032947060803) (lf 50032947060803)) (node (lf 991351) (lf 1130511268944838682) (lf 991351) (lf 991351)) (lf 94566456066055)))) (node (node (node (node (lf 1106053) (lf 98965107228724) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 8412535038512355262492) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 109958276907066) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 1130507971215212582) (lf 2056381) (lf 2056381))) (node (node (lf 80999653353768227677749252) (lf 109960491778120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1080949680932519964) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422855913029654) (lf 1035933475868033088) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3260709) (lf 675614716802023432) (lf 3260709) (lf 3260709))) (node (node (lf 29139004497941) (lf 131950724382826) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1080958476085968940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 1026943867054456922) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178845) (lf 8191120063133374562326) (lf 3178845) (lf 3178845))) (node (node (lf 4228112411) (lf 900803495471939608) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 100062672142390) (lf 15369543875) (lf 15369543875)) (node (lf 110621361578709332567638062) (lf 1130488178260787212) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1035911486239457304) (lf 13288276038) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 872488965) (lf 1116992772206690358) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 864776895462899740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 131948912263226) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 1130534359763107882) (lf 3162371) (lf 3162371))) (node (node (lf 385055) (lf 7114162187) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 8855256905078282829868) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765570287405265141786) (lf 1080973869248626760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 855758701897170952) (lf 3178801) (lf 3178801))) (node (node (lf 3691192343) (lf 702645111867277336) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244511) (lf 1008905279020417076) (lf 35738356244511) (lf 35738356244511)) (node (lf 16577781959) (lf 8456585306) (lf 16577781959) (lf 16577781959)) (node (lf 3457383) (lf 111061009776666) (lf 3457383) (lf 3457383))) (node (node (lf 123158188458128) (lf 83571340165144) (lf 123158188458128) (lf 123158188458128)) (node (lf 44535120453701) (lf 8412616117599299239990) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194289) (lf 1130500273425743892) (lf 16175194289) (lf 16175194289)) (node (lf 85770967400476) (lf 936856480538820676) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 13221601413) (lf 9329000506) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 900805695837372444) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 131949851967546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3383707) (lf 16846274670) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 9060565082) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 864785694911365164) (lf 3959840787) (lf 3959840787)) (node (lf 15034212558) (lf 1117002666804592712) (lf 15034212558) (lf 15034212558)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 1261056275853246472) (lf 8486313005409049673752) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105565935550638) (lf 8486403092794760036404) (lf 105565935550638) (lf 105565935550638)) (node (lf 16711983305) (lf 1080989262411546724) (lf 16711983305) (lf 16711983305)) (node (lf 3424627) (lf 111061815083046) (lf 3424627) (lf 3424627))) (node (node (lf 55528894275619) (lf 1080947480969691160) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514274869385) (lf 100062672404534) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 1130512368188047382) (lf 2023635) (lf 2023635)) (lf 819749699509993516))) (node (node (node (lf 9740205143287027277830) (lf 105562445267008) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1080969471202000960) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 1130517869235929162) (lf 3293455) (lf 3293455))) (node (node (lf 5570207763) (lf 123153758814219) (lf 5570207763) (lf 5570207763)) (node (lf 99517749035156) (lf 1026915279752085548) (lf 99517749035156) (lf 99517749035156)) (node (lf 6778806307) (lf 1117015860944044108) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 82473304375316) (lf 3293511) (lf 3293511))) (node (node (lf 10470252682) (lf 83568923983896) (lf 10470252682) (lf 10470252682)) (node (lf 5033746499) (lf 1116991671688183860) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 1130484879457419272) (lf 15906676909) (lf 15906676909)) (node (lf 3473791) (lf 11811881008) (lf 3473791) (lf 3473791))) (node (node (lf 15369412773) (lf 774704906270769180) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 100064014712886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800631) (lf 137999044771866) (lf 8523800631) (lf 8523800631)) (lf 864790088797028363)))) (node (node (node (node (lf 1597573) (lf 900819990092513334) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 819740902544556060) (lf 1450151) (lf 1450151)) (node (lf 7449747535) (lf 6040420410) (lf 7449747535) (lf 7449747535)) (node (lf 140754267504828) (lf 137999850078246) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 95118293049477) (lf 109960223506504) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 810742496027377708) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120901705) (lf 109957203198024) (lf 8120901705) (lf 8120901705)) (node (lf 3260711) (lf 6493992579054663139336) (lf 3260711) (lf 3260711))) (node (node (lf 10268876947) (lf 1117024658043895920) (lf 10268876947) (lf 10268876947)) (node (lf 1414164371814629402) (lf 7084369478396991160372) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 1117015860944044122) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 10067050518) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 83568924131352) (lf 6375858207) (lf 6375858207)) (node (lf 1026930679425286276) (lf 7379562420672666271798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957436235950) (lf 1130500272888872972) (lf 131957436235950) (lf 131957436235950)) (node (lf 83571944439832) (lf 13556711498) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1409392645) (lf 105562444922938) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 8486367050803601473564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1035951066443415610) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 1130512369932877872) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 136348502523980) (lf 1433745) (lf 1433745)) (node (lf 16174686381) (lf 94563100737580) (lf 16174686381) (lf 16174686381)) (node (lf 794701) (lf 8486511190180933402696) (lf 794701) (lf 794701)) (node (lf 3375413) (lf 909801897425715208) (lf 3375413) (lf 3375413))) (node (node (lf 819738705199775878) (lf 8264916047727113371672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823350956087) (lf 98964502691892) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175128805) (lf 1026943867457142880) (lf 16175128805) (lf 16175128805)) (node (lf 3457387) (lf 891797394520850458) (lf 3457387) (lf 3457387))) (node (node (lf 3422855203) (lf 8855446045267516456984) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057660081) (lf 1130514567077117972) (lf 132507057660081) (lf 132507057660081)) (node (lf 1008892084880637963) (lf 1071965570348023878) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 73735) (lf 136348770959418) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 1035913683047907356) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 8265042170506912530496) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 1130517868430622782) (lf 3260681) (lf 3260681))) (node (node (lf 1187981) (lf 131950724382810) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 8412616112101741101100) (lf 12282388643) (lf 12282388643)) (node (lf 1827022) (lf 1117002667207360584) (lf 1827022) (lf 1827022)) (node (lf 3408193) (lf 91268860657676) (lf 3408193) (lf 3408193))) (node (node (lf 10268876937) (lf 7084369463003828371480) (lf 10268876937) (lf 10268876937)) (node (lf 21475369022) (lf 98962086920244) (lf 21475369022) (lf 21475369022)) (node (lf 2040049) (lf 1117018060370149476) (lf 2040049) (lf 2040049)) (node (lf 3424633) (lf 130853024677926) (lf 3424633) (lf 3424633))) (node (node (lf 10773132750418740527108) (lf 1080947481909264408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399365) (lf 8486511180285328752694) (lf 14027399365) (lf 14027399365)) (node (lf 2056371) (lf 1130525562327777302) (lf 2056371) (lf 2056371)) (lf 94563100622859))) (node (node (node (lf 7379382255801213173892) (lf 1116998269764829248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 14094467220) (lf 1026926274868363328) (lf 14094467220) (lf 14094467220)) (node (lf 3277077) (lf 138002668650576) (lf 3277077) (lf 3277077))) (node (node (lf 5570256915) (lf 1080989263955099748) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 94566456442924) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 1080989262411497548) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 6494019607249497178132) (lf 3490121) (lf 3490121))) (node (node (lf 15944730714125) (lf 864774696439644184) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8486529193584326639668) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 1130494775062216712) (lf 69826572574827) (lf 69826572574827)) (node (lf 810731504870522904) (lf 107764890763326) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 125905692565637) (lf 7379508363183486566428) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 105558217064506) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130791) (lf 1130496975964553252) (lf 16712130791) (lf 16712130791)) (lf 98961147199499))))) (node (node (node (node (node (lf 548869) (lf 1026919680147488820) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 8855247889082935050268) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436448843) (lf 1116998268757737530) (lf 5436448843) (lf 5436448843)) (node (lf 206716307161176) (lf 1130514568150859812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 614411) (lf 109960223096904) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1026906485403975708) (lf 12819243183) (lf 12819243183)) (node (lf 5570617367) (lf 8486511185782886891584) (lf 5570617367) (lf 5570617367)) (node (lf 3490073) (lf 1130534363252768862) (lf 3490073) (lf 3490073))) (node (node (lf 10403111059) (lf 125353654730852) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 8855464070661142249516) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1117019159478976588) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 9932832788) (lf 3211601) (lf 3211601))) (node (node (lf 10537361549) (lf 8855301930079440338968) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 1116991671688314932) (lf 1613893) (lf 1613893)) (node (lf 69826572574767) (lf 1130512367248523272) (lf 69826572574767) (lf 69826572574767)) (node (lf 900803497418096664) (lf 108864805060676) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1335435) (lf 1008906381418037302) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 1026906483658801180) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 131948912148538) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 1130507971483648042) (lf 17249018097) (lf 17249018097))) (node (node (lf 774704907278172292) (lf 123151745384455) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681342992) (lf 819749694074175532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087635) (lf 1080973869248512072) (lf 6376087635) (lf 6376087635)) (node (lf 3244331) (lf 104462731952136) (lf 3244331) (lf 3244331))) (node (node (lf 99516071190661) (lf 6641530511643681980440) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559197) (lf 8412535051706494795828) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219142) (lf 125352782102618) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 891795195497594902) (lf 3424613) (lf 3424613))) (node (node (lf 15101075613) (lf 1080947480969445400) (lf 15101075613) (lf 15101075613)) (node (lf 127007486189767) (lf 864791191127326774) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 1130517865075179532) (lf 1974385) (lf 1974385)) (node (lf 85771235573788) (lf 14898937944) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 4630814725) (lf 9328869434) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 900805693421453340) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1117018059967332410) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326211) (lf 1130534360165761072) (lf 3326211) (lf 3326211))) (node (node (lf 1695879) (lf 123154631229530) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 1080958476085575724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338139) (lf 1026930673317609544) (lf 6510338139) (lf 6510338139)) (node (lf 3359031) (lf 81373255860236) (lf 3359031) (lf 3359031))) (node (node (lf 1253401) (lf 774702707247513624) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 8486367063997741006900) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175128777) (lf 123153758896224) (lf 16175128777) (lf 16175128777)) (node (lf 3408241) (lf 122056797306916) (lf 3408241) (lf 3408241))) (node (node (lf 15235063971) (lf 8855464059666025971736) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1035927976699068470) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 1130493676490096662) (lf 974899) (lf 974899)) (lf 85771235967004))) (node (node (node (lf 1237127) (lf 105562445021248) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1008892084881145884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8855446076609906933904) (lf 9150485886046581620800) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244301) (lf 138001863344196) (lf 3244301) (lf 3244301))) (node (node (lf 1450129) (lf 8456454155) (lf 1450129) (lf 1450129)) (node (lf 169328347856916) (lf 1008900880974053420) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321425) (lf 131948912263244) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 111060070252556) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 8486322012608304431128) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559295) (lf 1080962874132234292) (lf 17248559295) (lf 17248559295)) (node (lf 58830516477995) (lf 1080990362862747750) (lf 58830516477995) (lf 58830516477995)) (node (lf 3187075) (lf 11409227818) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499043) (lf 774704903854850076) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1026920777712959542) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 1130500273828397082) (lf 2023543) (lf 2023543)) (lf 1080958477897957420)))) (node (node (node (node (lf 548883) (lf 1080962874132037643) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 819740899189112860) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 1008916274136809530) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181909238) (lf 1130496976098770982) (lf 17181909238) (lf 17181909238))) (node (node (lf 1663115) (lf 1026930675263766600) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1080949679992946716) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315781142) (lf 9150611986836148224064) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3178789) (lf 81372987424776) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 126452897923174) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 8855473077860397006892) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1603336999258325028) (lf 1117024657037197388) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 84672461881366) (lf 3359063) (lf 3359063))) (node (node (lf 12684861581) (lf 8265042148516679974936) (lf 12684861581) (lf 12684861581)) (node (lf 55530236715013) (lf 100061598400566) (lf 55530236715013) (lf 55530236715013)) (node (lf 69826438324303) (lf 1130525561388253192) (lf 69826438324303) (lf 69826438324303)) (node (lf 83572212580376) (lf 130855037943876) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 1597603) (lf 100064887128118) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 1116978477548388380) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 125351037190202) (lf 14966989007) (lf 14966989007)) (node (lf 17248952513) (lf 1130517867088445482) (lf 17248952513) (lf 17248952513))) (node (node (lf 253963) (lf 125351037075467) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 8264961094718503436332) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107521051) (lf 1026930672914874440) (lf 6107521051) (lf 6107521051)) (node (lf 3391789) (lf 9127526408) (lf 3391789) (lf 3391789))) (node (node (lf 12147990677) (lf 702645110793535512) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 900818886352912436) (lf 1564735) (lf 1564735)) (node (lf 15504007367) (lf 126452293746778) (lf 15504007367) (lf 15504007367)) (node (lf 3359079) (lf 91269800181786) (lf 3359079) (lf 3359079))) (node (node (lf 123155772539024) (lf 83569997987864) (lf 123155772539024) (lf 123155772539024)) (node (lf 1035941177416278150) (lf 900819986133090358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317723467824) (lf 1130488178797658132) (lf 202317723467824) (lf 202317723467824)) (node (lf 900805696441352220) (lf 909831584239665214) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 13221568645) (lf 126452897726522) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 900805694495195164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 126452293746746) (lf 62128917192777) (lf 62128917192777)) (node (lf 3482023) (lf 16846028880) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 126450683035659) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 864785692495446060) (lf 3557187619) (lf 3557187619)) (node (lf 8523604059) (lf 8855473093253559795784) (lf 8523604059) (lf 8523604059)) (node (lf 3391803) (lf 6272586616372495335436) (lf 3391803) (lf 3391803))) (node (node (lf 48929945329673) (lf 810731501850624024) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550638) (lf 900818887560986676) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892553) (lf 1035953265735155812) (lf 1892553) (lf 1892553)) (node (lf 3539313) (lf 104464745218086) (lf 3539313) (lf 3539313))) (node (node (lf 8338730055520019054755) (lf 8855473066865280729112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039095304) (lf 1008906378532306998) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1666396739890462770) (lf 16845553686) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85771236130844))) (node (node (node (lf 9739988966106397196292) (lf 1035933476472012864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 1080949679992815644) (lf 3288719403) (lf 3288719403)) (node (lf 680003) (lf 1026926274868248640) (lf 680003) (lf 680003)) (node (lf 3211535) (lf 1130517868967493702) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1116987273641558060) (lf 103915996881045) (lf 103915996881045)) (node (lf 6913040483) (lf 1035951066443415628) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 855760900920426508) (lf 3162439) (lf 3162439))) (node (node (lf 85232590831888008332066826) (lf 864774695634288664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1035926877187555380) (lf 4765294659) (lf 4765294659)) (node (lf 1630361895557480490) (lf 136347898544234) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 999892582073565226) (lf 3383707) (lf 3383707))) (node (node (lf 11611185285) (lf 774704904928591900) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 8855473083357955145782) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 1130512368456482842) (lf 8121147447) (lf 8121147447)) (lf 94566456066059)))) (node (node (node (node (lf 1138821) (lf 100064618299446) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8486322014807327686684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1080973869248479290) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 1130512369261789222) (lf 2105581) (lf 2105581))) (node (node (lf 81000833945388945089052676) (lf 1080973870792310856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 6715425585324827770924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288969) (lf 1080969471202246720) (lf 6510288969) (lf 6510288969)) (node (lf 3162407) (lf 8191029983444245594120) (lf 3162407) (lf 3162407))) (node (node (lf 29138736029701) (lf 136348770959466) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638576050203) (lf 94566456573996) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 1035951066443415642) (lf 15906676901) (lf 15906676901)) (node (lf 3195229) (lf 104463671476246) (lf 3195229) (lf 3195229))) (node (node (lf 6375596059) (lf 8855337958876459368472) (lf 6375596059) (lf 6375596059)) (node (lf 15369576645) (lf 1080963973643714614) (lf 15369576645) (lf 15369576645)) (node (lf 110621361578709332299202606) (lf 1130493675819008012) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1080947482513244184) (lf 122059079008326) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1409359877) (lf 100064618856502) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 864776896402423836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 136347495645242) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 16845766704) (lf 3187075) (lf 3187075))) (node (node (lf 81605370723245044590002182) (lf 9329000524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 819749698637578284) (lf 12953460911) (lf 12953460911)) (node (lf 794715) (lf 1117002666804461640) (lf 794715) (lf 794715)) (node (lf 3211569) (lf 7674728314962298044424) (lf 3211569) (lf 3211569))) (node (node (lf 3691175955) (lf 6641602569237720039448) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956091) (lf 1026919677798334516) (lf 69823350956091) (lf 69823350956091)) (node (lf 15503777959) (lf 1117024657037197402) (lf 15503777959) (lf 15503777959)) (node (lf 3359083) (lf 10335485978) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 8412724187497681911832) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 8486403093894271664182) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507191877809) (lf 16845537300) (lf 132507191877809) (lf 132507191877809)) (node (lf 85767946993675) (lf 936857580050448454) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 11074183301) (lf 131948912001035) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 85767947386908) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 136347898544186) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 1130511271360757822) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 7114276875) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 900814488574951468) (lf 12282405043) (lf 12282405043)) (node (lf 1835231) (lf 109959619362888) (lf 1835231) (lf 1835231)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 10268893333) (lf 8855247886883911794712) (lf 10268893333) (lf 10268893333)) (node (lf 12819284142) (lf 8855337974269622157364) (lf 12819284142) (lf 12819284142)) (node (lf 2040037) (lf 1117018059967381604) (lf 2040037) (lf 2040037)) (node (lf 3252619) (lf 114360350015526) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 1116976278525526040) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 1080963973643976758) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 1130514567211335702) (lf 2023603) (lf 2023603)) (lf 94561892663307))) (node (node (node (lf 9731907717) (lf 1080969472745799744) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 14161584277) (lf 1116998268757835840) (lf 14161584277) (lf 14161584277)) (node (lf 3326223) (lf 138002265997386) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 123154631475296) (lf 1812127763) (lf 1812127763)) (node (lf 846776247694688404) (lf 1035922479141044268) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7181492323) (lf 123153758814284) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 6272631656766815633428) (lf 3342663) (lf 3342663))) (node (node (lf 85772310036618) (lf 1026904284635545624) (lf 85772310036618) (lf 85772310036618)) (node (lf 13356277955) (lf 98964502954036) (lf 13356277955) (lf 13356277955)) (node (lf 131957302001836) (lf 1130485978969063432) (lf 131957302001836) (lf 131957302001836)) (node (lf 3539327) (lf 122057602613296) (lf 3539327) (lf 3539327))) (node (node (lf 15369281669) (lf 6715425576528734748700) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 1080963974583681078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974951) (lf 1130525562596212762) (lf 974951) (lf 974951)) (lf 900818886352863239)))) (node (node (node (node (lf 1204359) (lf 900819985864507403) (lf 1204359) (lf 1204359)) (node (lf 1368201) (lf 900805692213379100) (lf 1368201) (lf 1368201)) (node (lf 5302214727) (lf 123151745384506) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 1130525563401519142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6346382602072256233604) (lf 6040420359) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 810742496966901804) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973286937) (lf 1008916274136842312) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 91268592222216) (lf 3309863) (lf 3309863))) (node (node (lf 10537312403) (lf 1117024658312331376) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814563866) (lf 7379517383576880857140) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808365639) (lf 123153758814298) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 122055857782806) (lf 3318163) (lf 3318163))) (node (node (lf 12953297049) (lf 1008889885857775640) (lf 12953297049) (lf 12953297049)) (node (lf 1630279) (lf 864791189114060854) (lf 1630279) (lf 1630279)) (node (lf 1080995317645164718) (lf 16845471756) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83572212875288) (lf 122059347443786) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 2483134469) (lf 109960223064122) (lf 2483134469) (lf 2483134469)) (node (lf 95669055742090) (lf 864776897476165660) (lf 95669055742090) (lf 95669055742090)) (node (lf 8781650092566125297862) (lf 123152416636986) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3252619) (lf 1130514568956166192) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 136347495530507) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 94564040261676) (lf 132504104607917) (lf 132504104607917)) (node (lf 794653) (lf 1008916274808094792) (lf 794653) (lf 794653)) (node (lf 3391797) (lf 936823495189987336) (lf 3391797) (lf 3391797))) (node (node (lf 83573018345606) (lf 8412490000317058220056) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823350956063) (lf 7379562419573154644020) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711999717) (lf 8855464099248444571744) (lf 16711999717) (lf 16711999717)) (node (lf 3244399) (lf 91270471270436) (lf 3244399) (lf 3244399))) (node (node (lf 2886000675) (lf 9150593950447406153752) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 900819989488533558) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248952529) (lf 1130517865612050452) (lf 17248952529) (lf 17248952529)) (node (lf 1026906486007955484) (lf 999913472794493008) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 188423) (lf 9060728890) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 85769021128732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670280) (lf 8412616123096857378880) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3293449) (lf 138001460691006) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 136347495645195) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 8486403088396713525292) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 123151745499212) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 93467883945996) (lf 3440961) (lf 3440961))) (node (node (lf 84122707067016) (lf 7379517368183718068248) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 1008905279020564532) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974473) (lf 1080990361923174502) (lf 1974473) (lf 1974473)) (node (lf 3449251) (lf 999890383050309670) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 1116976278928293912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 1008906379203444790) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859795) (lf 1130534358420930582) (lf 1859795) (lf 1859795)) (lf 94567328743468))) (node (node (node (lf 1138699) (lf 105561572507655) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 1008892086894460956) (lf 7449468967) (lf 7449468967)) (node (lf 1605780) (lf 1035933474257322048) (lf 1605780) (lf 1605780)) (node (lf 3162391) (lf 1130525566220091472) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8412724198492798189612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 1117018059967332428) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 104463537258516) (lf 3162443) (lf 3162443))) (node (node (lf 1946378261) (lf 864774697379168280) (lf 1946378261) (lf 1946378261)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929871) (lf 1130496974085505032) (lf 62129856929871) (lf 62129856929871)) (node (lf 819738704125280280) (lf 108864402407486) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 125906229436549) (lf 810733699934355484) (lf 125906229436549) (lf 125906229436549)) (node (lf 13826089098) (lf 105559156588602) (lf 13826089098) (lf 13826089098)) (node (lf 16712130743) (lf 1130500274499485732) (lf 16712130743) (lf 16712130743)) (lf 98965375369268))))) (node (node (node (node (node (lf 286727) (lf 1026919677798285323) (lf 286727) (lf 286727)) (node (lf 10847144907794593103878) (lf 810733703289798684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 105561572507706) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 1130517866685792292) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155211) (lf 109960491532360) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1035913683316555804) (lf 16040468655) (lf 16040468655)) (node (lf 7986733127) (lf 1008911876761583680) (lf 7986733127) (lf 7986733127)) (node (lf 3162395) (lf 6493884492663606050824) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 126450951569415) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 9150611975841031946284) (lf 135802505322663) (lf 135802505322663)) (node (lf 55531981545509) (lf 126452293746764) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244369) (lf 122055723565076) (lf 3244369) (lf 3244369))) (node (node (lf 86322065875085) (lf 864774699795087384) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 1080962875072053300) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826438324327) (lf 1130514566271811592) (lf 69826438324327) (lf 69826438324327)) (node (lf 900803497686532120) (lf 111063828348996) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1597579) (lf 1026920777309929479) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1035913683047759900) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 136347495530554) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 1130511270018580522) (lf 17249018081) (lf 17249018081))) (node (node (lf 139271) (lf 123151745384459) (lf 139271) (lf 139271)) (node (lf 11216124835161333678124) (lf 7084369473998944649260) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376087627) (lf 1117002666804346952) (lf 6376087627) (lf 6376087627)) (node (lf 3260715) (lf 107761266884616) (lf 3260715) (lf 3260715))) (node (node (lf 10268876933) (lf 702645108646051864) (lf 10268876933) (lf 10268876933)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 13208400242012121219110) (lf 126450951569498) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 8781541974282720559126) (lf 3457381) (lf 3457381))) (node (node (lf 15101075609) (lf 1116976278525280280) (lf 15101075609) (lf 15101075609)) (node (lf 927851487757353094) (lf 8855301946572114755638) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856716849) (lf 1130525561656688652) (lf 62129856716849) (lf 62129856716849)) (node (lf 864776899422322716) (lf 15972810840) (lf 864776899422322716) (lf 864776899422322716)))) (node (node (node (lf 9463472261) (lf 123154631229498) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 8265042150715703230492) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 125352782102586) (lf 62127843418185) (lf 62127843418185)) (node (lf 3350935) (lf 16845881406) (lf 3350935) (lf 3350935))) (node (node (lf 1695919) (lf 125351037190155) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 94566456180780) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 9150611991234194735176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 82472767504396) (lf 3424567) (lf 3424567))) (node (node (lf 13745439023113) (lf 810731499703140376) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 8855301945472603127860) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1974503) (lf 9150666047623862812768) (lf 1974503) (lf 1974503)) (node (lf 3441009) (lf 8781505953182282924068) (lf 3441009) (lf 3441009))) (node (node (lf 11476983971) (lf 9150611964845915668504) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 100062672289846) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811091) (lf 1130494776001740822) (lf 811091) (lf 811091)) (lf 1116978478555529244))) (node (node (node (lf 1368199) (lf 105562176700480) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1026906483659063324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898621072) (lf 900825487046672448) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3293453) (lf 1130525565414785092) (lf 3293453) (lf 3293453))) (node (node (lf 1712273) (lf 9329164378) (lf 1712273) (lf 1712273)) (node (lf 1387137825643986964) (lf 1026915279751970860) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17248821457) (lf 136347495645260) (lf 17248821457) (lf 17248821457)) (node (lf 3195205) (lf 114358605185036) (lf 3195205) (lf 3195205))) (node (node (lf 50031738740763) (lf 819738702179123224) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559217) (lf 98964502839348) (lf 12953559217) (lf 12953559217)) (node (lf 1630363545429098570) (lf 1117019159881777254) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 122057199960106) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565667) (lf 8264916049926136627228) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 8855464076158700388406) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523817079) (lf 16845586458) (lf 8523817079) (lf 8523817079)) (lf 1116987274648551468)))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 819740900128636956) (lf 12282355879) (lf 12282355879)) (node (lf 5436448781) (lf 1026930672914726970) (lf 5436448781) (lf 5436448781)) (node (lf 2105595) (lf 1130500274633703462) (lf 2105595) (lf 2105595))) (node (node (lf 1155085) (lf 1035937874518523976) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1116978477548781596) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419557378146326) (lf 1026926276613275712) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3195173) (lf 82472499068936) (lf 3195173) (lf 3195173))) (node (node (lf 29138736029715) (lf 126452293746699) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107986125593821334) (lf 9150620983040286703660) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1603336999258325028) (lf 131949851967564) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 693636811892932630) (lf 3424599) (lf 3424599))) (node (node (lf 846763051944411276) (lf 8412616101106624823320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953832472922519257092) (lf 1026920777309962294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826438291535) (lf 1130534357481406472) (lf 69826438291535) (lf 69826438291535)) (node (lf 1026904286984699928) (lf 111063962566726) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 7158066364012550996100) (lf 1080963973643681803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 85770363158556) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 126450683035706) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 138000118513706) (lf 17248821441) (lf 17248821441))) (node (node (lf 385035) (lf 125353654517836) (lf 385035) (lf 385035)) (node (lf 11216124835161333661712) (lf 8412535047308448284716) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232909840411) (lf 1035937872303833160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 122054918258696) (lf 3440941) (lf 3440941))) (node (node (lf 12147925125) (lf 8412417942723020161048) (lf 12147925125) (lf 12147925125)) (node (lf 35738356244535) (lf 98961147248692) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911047) (lf 131948912394330) (lf 16040911047) (lf 16040911047)) (node (lf 3408231) (lf 93468823470106) (lf 3408231) (lf 3408231))) (node (node (lf 123158188490904) (lf 1080947480969560088) (lf 123158188490904) (lf 123158188490904)) (node (lf 1035941177349128326) (lf 900819987072614454) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194349) (lf 1130494775867523092) (lf 16175194349) (lf 16175194349)) (node (lf 900805696709787676) (lf 936853182003937342) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 10000375941) (lf 9060565050) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 8855337961075482624028) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 131948912394298) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3514795) (lf 2056280) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 126453166162010) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 8486367059599694495788) (lf 3557187603) (lf 3557187603)) (node (lf 69825364451359) (lf 1035937873914544200) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473723) (lf 84671790792716) (lf 3473723) (lf 3473723))) (node (node (lf 1261056275853262868) (lf 8264952076524132401176) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12886466742) (lf 8265042163909842763828) (lf 12886466742) (lf 12886466742)) (node (lf 16712081637) (lf 9150621013826612281444) (lf 16712081637) (lf 16712081637)) (node (lf 3359091) (lf 107763280150566) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 9150620972045170425880) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 1026920777310224438) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056439) (lf 1130507970141470742) (lf 2056439) (lf 2056439)) (lf 810742494416699403))) (node (node (node (lf 79791760533807327459983364) (lf 105560230330375) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 1116978477548650524) (lf 3288719399) (lf 3288719399)) (node (lf 679955) (lf 1035933474257207360) (lf 679955) (lf 679955)) (node (lf 3244303) (lf 1130525565549002822) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 103366241173668) (lf 94566456328236) (lf 103366241173668) (lf 103366241173668)) (node (lf 7181475939) (lf 123152416637004) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 8781505939988143390732) (lf 3211591) (lf 3211591))) (node (node (lf 85232590957989897477251082) (lf 900803493190123544) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 98963160776756) (lf 5033730115) (lf 5033730115)) (node (lf 16175177957) (lf 1117024657439916144) (lf 16175177957) (lf 16175177957)) (node (lf 3408255) (lf 108863462883376) (lf 3408255) (lf 3408255))) (node (node (lf 15369347237) (lf 8855211860285916020764) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 1035927978309894198) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800679) (lf 1130514567479771162) (lf 8523800679) (lf 8523800679)) (lf 94567329153068)))) (node (node (node (node (lf 1204357) (lf 864791193341919286) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 819740901202378780) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 1117002666804314170) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 1130514568285077542) (lf 2105533) (lf 2105533))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 810742494819418156) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 105561572851776) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 693629115311538184) (lf 3211559) (lf 3211559))) (node (node (lf 10182728842672787832836) (lf 8456585227) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 1080958477025542188) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 123152416637018) (lf 15369543845) (lf 15369543845)) (node (lf 3162463) (lf 108861718052886) (lf 3162463) (lf 3162463))) (node (node (lf 4228112407) (lf 9150485864056349065240) (lf 4228112407) (lf 4228112407)) (node (lf 13490495621) (lf 1116992771199549494) (lf 13490495621) (lf 13490495621)) (node (lf 110621361574202983892762670) (lf 1130494775330652172) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1080947480969019403) (lf 130855172161606) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 2483101701) (lf 100064887291958) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 8456454202) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 1130507971886301232) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 131948912148491) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 864785690750566444) (lf 16174686383) (lf 16174686383)) (node (lf 745549) (lf 109959619231816) (lf 745549) (lf 745549)) (node (lf 3244337) (lf 882780299661443080) (lf 3244337) (lf 3244337))) (node (node (lf 84022336846697872777953286) (lf 7379472332187444281368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 1035926877187293236) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143297191) (lf 131949851967578) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 122056126218266) (lf 3391851) (lf 3391851))) (node (node (lf 2617548835) (lf 8486511163792654336024) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 900819988146356278) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177937) (lf 1130507970007253012) (lf 16175177937) (lf 16175177937)) (node (lf 85771235835932) (lf 8191291226307494019142) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 13221666949) (lf 131950724382778) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1008892084881031196) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 900825483691229248) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211529) (lf 1130512370872401982) (lf 3211529) (lf 3211529))) (node (node (lf 5436219409) (lf 9329000538) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 900814489514475564) (lf 12148170915) (lf 12148170915)) (node (lf 15034212558) (lf 9150666034429723279432) (lf 15034212558) (lf 15034212558)) (node (lf 3350935) (lf 693631314334793740) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 810731504266543128) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 9150485879449511854132) (lf 1581121) (lf 1581121)) (node (lf 1876169) (lf 125352782151780) (lf 1876169) (lf 1876169)) (node (lf 3375481) (lf 11140792358) (lf 3375481) (lf 3375481))) (node (node (lf 55528357404677) (lf 83571340296216) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912455614601) (lf 100064014581814) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056419) (lf 1130517865746268182) (lf 2056419) (lf 2056419)) (lf 864785695783780396))) (node (node (node (lf 13490004101) (lf 1080969471201902603) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 1008892085552283676) (lf 4228243499) (lf 4228243499)) (node (lf 1720516) (lf 105561572606016) (lf 1720516) (lf 1720516)) (node (lf 3178773) (lf 1130525565817438282) (lf 3178773) (lf 3178773))) (node (node (lf 3422740499) (lf 1035953267681312868) (lf 3422740499) (lf 3422740499)) (node (lf 103366241058964) (lf 94565114265644) (lf 103366241058964) (lf 103366241058964)) (node (lf 7181459523) (lf 1035953265466703948) (lf 7181459523) (lf 7181459523)) (node (lf 3408201) (lf 6493992585651732906004) (lf 3408201) (lf 3408201))) (node (node (lf 10403070090) (lf 83571339903000) (lf 10403070090) (lf 10403070090)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1130488177992351752) (lf 1957999) (lf 1957999)) (node (lf 774702707851493400) (lf 8781505959779352690736) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 99517413499013) (lf 810733698726395932) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 1116992771602710582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986798647) (lf 1130534358689366042) (lf 7986798647) (lf 7986798647)) (lf 900818890580885556)))) (node (node (node (node (lf 1335431) (lf 100064618446902) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 85767007715356) (lf 1450149) (lf 1450149)) (node (lf 6375989323) (lf 125351037075514) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563640414) (lf 1130534359494672422) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 702640716170477700) (lf 9060433996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446957) (lf 8486313016404165951532) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901657) (lf 1026930672914759752) (lf 8120901657) (lf 8120901657)) (node (lf 3326247) (lf 6494019600652427411464) (lf 3326247) (lf 3326247))) (node (node (lf 12147925139) (lf 131949851967499) (lf 12147925139) (lf 12147925139)) (node (lf 1414162721943142426) (lf 819754093328646196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365607) (lf 125351439925338) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 130851950936086) (lf 3514795) (lf 3514795))) (node (node (lf 15100780697) (lf 1026904284635693080) (lf 15100780697) (lf 15100780697)) (node (lf 6912811079) (lf 864791190053584950) (lf 6912811079) (lf 6912811079)) (node (lf 131957436039342) (lf 1130507969470382092) (lf 131957436039342) (lf 131957436039342)) (node (lf 819740903148535836) (lf 13959364688) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 4630618117) (lf 109955995090955) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 8855301932278463594524) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 1080987063388209210) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 1130517867491098672) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 136348770959436) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 1008900880973905964) (lf 132503030833297) (lf 132503030833297)) (node (lf 630813) (lf 9150593976835685220424) (lf 630813) (lf 630813)) (node (lf 3424565) (lf 8191291192222633558024) (lf 3424565) (lf 3424565))) (node (node (lf 819738705199775878) (lf 8486276976612030644248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576148527) (lf 864790089602433076) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023753) (lf 1026943868799320160) (lf 15504023753) (lf 15504023753)) (node (lf 3285391) (lf 93469494558756) (lf 3285391) (lf 3285391))) (node (node (lf 3422871587) (lf 1008889887871205400) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 100061598548022) (lf 48933703852101) (lf 48933703852101)) (node (lf 16174948529) (lf 1130525562193559572) (lf 16174948529) (lf 16174948529)) (lf 1026906486276390940))) (node (node (node (lf 319495) (lf 9329164346) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 1080949679992700956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 8486403099391829803072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 1130525565012131902) (lf 3326217) (lf 3326217))) (node (node (lf 1187977) (lf 136348770959450) (lf 1187977) (lf 1187977)) (node (lf 1482805) (lf 9150485875051465343020) (lf 1482805) (lf 1482805)) (node (lf 6510338137) (lf 125351037190220) (lf 6510338137) (lf 6510338137)) (node (lf 3473729) (lf 7453250294686092181516) (lf 3473729) (lf 3473729))) (node (node (lf 1269787) (lf 819738700165857304) (lf 1269787) (lf 1269787)) (node (lf 21475369008) (lf 1026919677798481972) (lf 21475369008) (lf 21475369008)) (node (lf 2040009) (lf 1117019159479009382) (lf 2040009) (lf 2040009)) (node (lf 3473785) (lf 96768432144426) (lf 3473785) (lf 3473785))) (node (node (lf 11611185315) (lf 6715389547731715719196) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 8855446061760190873654) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 1130493676758532122) (lf 1859763) (lf 1859763)) (lf 94564040146955))) (node (node (node (lf 106507) (lf 105562176995392) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 8486529180390187106332) (lf 7449600047) (lf 7449600047)) (node (lf 6376071239) (lf 105560230543424) (lf 6376071239) (lf 6376071239)) (node (lf 3227927) (lf 1130534362313244752) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8855446056262632734764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 125352782102604) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 107762072190996) (lf 3195211) (lf 3195211))) (node (node (lf 1946378253) (lf 8412580072309605793816) (lf 1946378253) (lf 1946378253)) (node (lf 14161600707) (lf 1026919679543509044) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 1130500272620437512) (lf 69826572574823) (lf 69826572574823)) (node (lf 83566776221707) (lf 12751405118) (lf 83566776221707) (lf 83566776221707))) (node (node (lf 8412526040113556504708) (lf 810733700873879580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624688778) (lf 1026926274868150330) (lf 13624688778) (lf 13624688778)) (node (lf 16577781943) (lf 16845668388) (lf 16577781943) (lf 16577781943)) (lf 1008905279020367879))))))
set_option maxRecDepth 524288 in
private def p31869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc85b5101a15643fc04390eb0b9e175c29c90671ca638d41398e0d1c5235f421280d32202037488380c721b238ac1b983a30dda1bcc31a86430caa1a740388003040d441e8338de3216601941aa80c905f210b41048e31220b1a640ca863d220719bc05a51018c22183c2e090fca1ff021c145823d04aa089287ed0b104e642cc6f18e291c5a35f421285a71a52312c0b390fb816a19ac33786350c7a195437890b7a16e01c287cc28b1c4543a6833835106aa0d5c17c82ad0d6618d43358695016a082487450f784aa08f287ac5d921e70f7c23b43dd87ba176423b50f18762176487383dd08ed43b634e871d0de5439e04190eb0b9e175c29c82730c22183c2e090e721da399434a86990c6a18f4359866f21de169c7368df11cfa10940ca80b4a1df3574625822b055143b604182731c32378470e841b0b4e06546ae8c4b016a08ac33990bd055143ae02f80611c29439e041827321ce106c2d38d5d1a52312c11582a90d6618d43358695016a3994874c1671bc1439e70c8e6d1cca109434e86430de60e8c1b990e59ce6438e21984daa1c3081c055c1b50481029e72880a704e602ac7088e65837a081a055c0d70156029c34e86430de639241d883a306da11fc73d83dd1cc9437e23f8e40a1bb0dcc1d150db8786390286cc08707f9435e1158c4aa1ab00a412050d380be081483481b51c420a2c12050cf834a135a864ce3d202638ea855ce53051e42ac84790cf21ae0d441aa8305042638d41ab80a904f2020c0338d9d048e435415286b30d6a18d431c86a10cc643247f580e7217603248428183085205e40498003007608cc2b18dbaa193184430785c1161a169c6eb8191043237c4703908502f24322586cb0d21a62c4a86bce53219e42ac847906d051e019c1a88355060a084c71a8d9d06ae091c00384130836109c86a80c901ce06a426b8e7ca1ab1fbc3f185870fc1434e2c38b16800f020c12380cf000d43468098e6ea19f42ac847906d1c4543366f690131bdd432e0368001026d0aae15580b4a193033c01e90c781260a9433190c58ece1ad285fd0bf0169430e33f90c18eaa19ba85fc6711fff3ffc09b50ab843242aa155c673055642f632186b8a17742e46fa81991b8542e60c881951bb542de00283a2800f09cc15290650d66001c02e80610c6a37246e986a1202608cc85ac5631ba942ce04080831bc542c606b80d31b1142b604380a0a1570a3c04390a700ce394c309861104c20d441aa8357060a036c06490972156388c6e68e351bce09e40c890aca15f161c54f50ad8102104c043805d20ca034c83c8d80a15738d48558dfea0bb021c0c5905ca1570914711467d8eca19f2854c06d016a417e82f8654a14f071c12050a5879e0e6a851c2f906ae4252850d00b0549427e137805f016a419433783570c7a0d3c34c82f904094276834835705f20d3a84dc087013d42660c88136a12f06148425095854a402c10250938eca1a52848c7670d11423e3098611211b0994134808b0516070c120508b8eca1bb2844c7670cd9421e142836306a142160448172a0af176c2e7806500ce0c3c82b50838c6a1954036508181fa04ea83fc6810e7e1a6a83ec13700da19f43b28654a0f71db43a7506d811641b283cc047014141de7f58e7ea0eb1a0c0de820520e7190c34e50718ede1cde3b48736a0df1a7405a86430ce541b6145823ca0d73fac74250678112419a058c0b3016241a60de8204a0cf04140bb5065854a418e05a90618d66417e3b2866aa0bb013c04e505b8846107c82cce71202639e282bc0c306a91d2605d83548c9b19343a450558bce194c3105053872a11da828c08902ed3f5e2f38fd6a09f10dc27446c985260d42328c6510d9140ae81586caa09b40dc329c6530ed5412e2f38622a04b409436550498c12411e17290458eb21af63b486bc8c971d6c32586dd06b1194e32987570c11410e2fa839f0915410616a82f0a07f0434172503d8bfa40ee314860ca073179c30450378be6188a81ac12d08f140ce1ad82ff20631b64362c76d0d8940be09184788d7f1afc1ad864b0db940b63b5902b8eda1aea814c2c905c9409e09982fe95cf2bf425d8ae68ea712f44f446858ea61732327c64f0d0940963b68756a047192c36382fe8e1b1db438650218eba1afa80fc0290056140a80ec1330919406e151835e88cf187c2d4876b0eda1d0a22ec45d017a119a80cc08b0386405e145823aa02b0bac0808130a0270234218837d0801404619082eea01f03f4098500d8552402e34a90098eca1aca803c43709a54016191861aa00702f40d6500180c6037c0ad807a9fff1cfc3404ffd818203140174ffb80d210c41d34ff981be05640d64ff79fd63fba38bc7650e2d3fd62728ff3885a11921b3c36701ca0b127f8c2870b41139e273861a9fdf361c2578d8c87f702341bb83fa9fdb10ac03483cf06ea0ea27f5c4e51fd310b426b4fe780c6038c1ee807a87f710a41fd4fe583fa07a40174fe38bda12843044fe18656186a7efc3250c3508e60e382389fbb181c2858fdb8eb23f663b4872288b7115422d80c89faf181c3108fd58eae3f4e3b6876a9fa317ac24f86089f9f17b43044fcd88e211cc0174fcb853e16b27e4c2d1065e0c627e3c1c7051208527e2c4970936316a7e1c49709362ec27e0c447089a33ca7dfc39f078d) (ReplayFast.packedGroup 6 0x32c06b80d3019e38b46be822f1b3123460b08e31095e0654042805f20ce090c46880b50196035c06980cf1c5a35f46cc8a8b07ae43c2468c243010a017c336866f0c7218f434486ff0d32082410382f90016003c3a4835502da0fcc05f81790122028c6cc44cf81160a2c11e90f507b20f768478065008e0f72053c09902c2419c7298e3504e642ac05384cf0ac635946f088d11c393596041805f037a39941198b0f8d2e241e3b386a291a3394c8558e350132029c26785630842089c04182730c2618440ca84af11a22bdc1308221120e02d4337863d1c221a64732490781a63602267c08302c2404c83380651bde385c73b8195037a109c84f80cb01ae034c0678e731b0e368c117c159008e0f5c03d40a781060584809906704e6090c1228247014e16942d3829f054208bc6f78e171cee065402f8e65084e41ba265d0c10d3108be2b189070996017c11788d0899710842b189070106440404384cb0c7a1a647328e191bc237e406e842b095e01441ea8465122231fa265c0870cde1cf405a8597032a132c2678ddf1be2345c63f805101ba24460d2809c920f369c7048e7d010e01442c8c0dd0141029e0b0906704e6029c21085630b221cf431e8699120e387402f8e64920f24442a38907161e349a488c9111a5e2c3e732822f895e3782053c247048a090c04181612026419c1398da31bde385c7028e7700be39940288427032a1a5c34c86390c7a1a24337873d016a164406b822b014e39ca0b0c43709b5029e043901320ce37bc06e842b013a136c0bc8e77032a05ac077905d1b7502668338e531c6a09cc85586110c1e175c2e7853902c22c3c04380990486091411780a70b82037486c8d650ac62c347024d65a20e43ac69385910e7a18f434c8e651bc212b470b422f848a090c04190eb04e6169c87c82a104563584693822f0b0603746b280b502ce133c7f58df49acb021c875866f0c7a1a647328df9161b0144050422f810643ac70c8e6d1be2399421290dd0d31029e86b8d5c81332c3c0b08083215643ac2e785d70a72419c7298e3504e6184430780991bc206f473286950d2e18d431c86b30d4608cc2b18def21b217046f880d70b4e43ba04cc6130c220584113822f04c22c3c04180a7215643ac2e785d70a72394c71a82730c1e2c342e08ff7201a02642d390f91c3239b40de8e65084a088434b90b10c72427c351816704662a262bd8d2c8133021c8338273151235746948c4b1aca0264878858d21620ff406390e8a01b020c73991071c2e035c2d381bd213e34a40b38c4a961b184c3088161044e08bc1308b0f0106029c85590eb0b9e175c29c90671ca638d413980dd21b2441c8068ff71c2e06f473286970c721a8c119823121ce2a248788b0ca1cf15ec696822102ce361c069909ea01b184c308822704c209cc2d28221161a3fde2b184ad1a4d2c3670b8d871cca034c806422f961e058404180a72156173c2eb853920ce38d472986110c1e2bd45608b0b16222c3411785630b1a170406e90d91c2e37bc0b38165213e27ac06990f11fed3a0604683fc961f029c71a8e531d022c3c20d8427084a39b47f58e6e9d03019406580d3019e35c40ac807b002e04f2587d08f02c2020c85590eb0b9e175c29c90671ca638d41398b0f017602f41a890ff0352091c26b9100961f423c0b080a72156173c2eb853920ce38d472986110c1e2c3c2e090e7161a091c6d08d931b4a169c1dd8a8921e235c2586cb0b162215ec5864b0fa1d6419c139860f0b9e3fac880824715ea2c4456e860d161e133424d8e80a203020c6cb8d931b4e441473250ff84e62bd45608b0b162215ec8744161a15643ac7298e3504e6058487a8e0d1c5235f421280d32202366487f8674a21319ac3b28660a20344240b090ab21ea35f4714808722020eec1db8e2d1c4e0374887c053014144260b090ab21ea35f4714908f220243fe1de8e2ea1eb022c145823d21fe423a0b0c0a700ca0584045828b047a0904847801907bb036487a4161814e42ac87585cf0bae14e48338e531c6a09cc3098611216638346f18e29084a0f7407190f102c208841308dfb036e081c34a86350d662a2c6cc80cf04960aa2545c087008e02720b0c2730c26184411082611bf606dc10386990c7a19bc87c8161150e15ec545416182c2059405a82a115e943e6626857b18912a266948c4b02ca2a22878c06521e243d60ac807aa1e3184c0238049031d0f767298e29014e42ac2e785d70a7238d4308860f0b8238b42d38ccd077238ba053d0ab21d6173c2eb853920ce394c71a82730c22183c1d890f5211e41b485980a71b32383471480cf084a19d46be83dd0b8238b42d38d29189643e48744675806642dc03882070caa003c31a86ed0745029e83390f5211e41b485983b12156173c2eb85391ca638d488480a721e219d4886c08d221710a41fe40a781a6033c6b88feb014d442687380d7019e369287ac3b12156173c2eb853920ce38d472990f521fe42cc88091092162439a884c67521b310a486c467584e6441c33a80d31aee361c7fb85631a4d441e21084251cd519d687586751c2a37b47358e650ac61a646248d2721bb18f40b391028ceb19d4732869d216e190c6c386f321b919d66f08e170ac60dcc6248d270746059c323c6f5016a191c33a50b78d2a1a7431a86430caa)) (q (ReplayFast.packedGroup 6 0x176c2e78297000e0a4c1aa830f212e086432150ff85a20d0418d505d81b6417287ac29321e310bc877c5b10b3d1dae3b6876b20951b2e165831b0d961db43ab8606a163378c2b18dee9fdf3fbc6bb46b9852e001c149835520da0a9c14b80070526415c2ed85cf05f20c3c1a883570d7241e621c8dfb8a5e168a35cc7090d72032c06780d71ffe030421790b120f23692384c26d04de383235cd0eb20ce0a9435b87550d321ae438490691c211c268758e0d040a06dc1108dfa8d730a9435b87550d32196487590b30d72082483482050a3635f471480030b3601c42d883bb1c591ae615286b90e3a1c248758de11c2a35ec87785a50b3e104c21d9065032a3872877d0ef1c32039c2d8842f0fca0322877c41707761924229819509ba3874873c43b09ad0a9e14b800705261b241ab835504260c142cd85a30b4a16c421c843b0432087485882a7055e1adc3aa863b21d209b487350e99c62122471450e780ba0a4c2d1843b087210d404182ab217606648288e6f1b1a382473b80eb037200dc1b98010854f42c46e4826d054e375c6e986b71b8a35d41dd80610eaa00dc32c80708133108c20f8098a18303fc8284fff8b46151c2cf42ab8b36168c2d284130555163e7ff805f0ce21a6c05a858f0415190e32190c11b31437671590131c51427e045828b047a090412181b5213d435e02f90690412148c71450cf899641a283dc7550d31418e6e48db11afa411e0a381369ba3034c0678d708c87092c1238dfa8c7b1d5432c463580be41ea28ec5631c2d026670b90131c29001e8558e531c6a026428e863d000e385a2c8c48909b63872003d0131c2a10946e3805d0b2209cc2ed85cf061e0d3c0538357018e0a2c8318e0d000e020c6cb80b521b219ac70c86350b4e1acc156463d8132394c71a82732156176c2e7805f061e0d3c05380bf018e0a2c8239013080200ac1b5837720a218f46e98dd11b9210942918e650d3a190c37983a3076a376231ed0b320260d5c02f82731c4639246f381bd084a148c0c88207000e1a646ce863d21b219bc726909d81ae02d2823c51d1c9539d61de8e748c7306f402f82330d421a8c31a86390d661a5c84e82a48a3f4114303451d813237348558099014e031c2e785db061e0d3c28e81910332379c8238e508a3b42ac04c80a70516173c2ed830f069e0d5c72984211c6a388c0038d9d212e379c28e8feb1ca21204727451d9ca642ac04c80a70516388c2b1851f0842021471a82730c22183c2e08e4d01ae169c28e50c1848a3652800c049200141ee01a806ca0c706440cc8de11c3a411e8679084a01b0b2c267d0470c0d029e2ed85cf061e0d5204cd0ab1ca6026405384cf1c9224462918e108e47385c2918e6a814f029c28f46f78ece198a324d0630551164606b80cf1c3243646cb451fa1563842117d0d90b81029e72990ab20ce02641178317014e42cc28f90131c95147e7298523037a017c71a82731cd6147c2c882330d421a8c31a86390d661a5c83482f9069e0d5c15382a50b4e033c73690d91b41164672985231c6a16242bc85870c9243648478da115f62b1c06785908c9338d4308860f0b8239b469b8c5301ae16460b3909e8a3f394c2918e3504e618443078245048e380c6d0822121b2170473690b10836169c28e85870456314a28ec1bd00be34bc62786f702ce18d405a86b30cde0ab431e83570d320d3c1eec2f920d10c5e6f08def0a46404c6f6422f814e419c85980991c6a42ac72986110c1e158c1178de10a4637b40b08df5062e090c12282471bbe364c02883dd0a3a17046978d6b098e13a46a1451d810e16421eec087048616942d3857f053e37c464b83d501ba10ac4888464862f419c2918ded037a017c13982330d421a8c31a86390d661a5c83482f9069e0d5c15382a50b4e15fc0698df1162a35dc1ea83dc845f394c05380991c6a42ac196822f0ac60c5c70e81611c2a14742b184ad0c26184432481cf048a098457b43178a36184430785d9095e34cc2bf8d2f0b82157418b8e151fda11da18bc39f196108be72980a70ac6419c85980991c6a0cb428f822f062e091425686488def19ac35080b502ce08da324cd330afe34bc2ad85511a62347c285904b0a433f4c39044b19cda058473e43178a3e14840de805f0ac609cc309861104661a8435186350c721acc34b906905f20d3c1ab82a70afe2c546998c5104c207bc2588317039e355c28583c98b9a41ec390422f8132394c291851f0a42029c2b1842120ce42cc71a86110c1e06542578d330afe34bc2e0855b0aa2157421f8d311a3e32c411780d307922bdc1ee8d8087931764122850b0e46192437b83c915170e1423b422f837a427c1228fdc814f419c85980991ca638d413990ab1c1a378c02f85231c52404c0b0822f1c5638c42108195095e02d4335866d0cde18d431c863d0d661a2437f8699014e2a2c10282f9069e0d5c1568ff78afe15e46994a8b8486148c71490131c561084308860f0016003c0db816d07f20fcc6fd81790af2161c0488d3711ce36642e088d181ba014404e40a780be108413980b50cda18e437f866b0c6a1acc84f82a9001e15e41fc4099a0ce394c71a8273215602648098161014e133c7068e311bc638ac2138085045e017c0b08e31032a234405a90650cde0d5c31e834f0d320be4104422f80ca) (ReplayFast.packedGroup 6 0x47ae29c91e98a463122129c28104a50fae8f0809307d6058e0b180108b2713342d3859323cf0eec8f1857923cd478e04691e2a3cf131422951e3a3c647628f2c2f906a9471e046842901d2471c20051e386d60ffa8c9c05b1ce2464c73451e18066025a8efc52321f545c602d808b038e090470b801f005a06d40e1827d1c0a02d401b866b20de1d9428d91710e45477602d9068a0170ab48059068a3af105402d837323ad476e2d1851b082a0354040805b04ee02d4336866f0ece1d5434486a30de21a641f891d91cde14dc7328e1ca3b3016c8ebc3bb074547568348695216e47263b2851b0d6647242cd510f8486443a8e9c05b038e090470e81c304f6469470451d181a603346cd51cf8e0611428e2c08b0482007c3098611011608f412080c9038647128e6c06f2397051409e51c98b4a0ab28e3c0210191471606e8268a387022c1468241005a10d420051c18a3641ba8ddc05b1c5639cc04581c7051a03548dd51bf885e0a3487751bd811a10d41fe51bb84820eec70b81c304f638148d2c0b5006e46922dac59f0a6e38ec2da8e6ca3733a142448ddca36f369c86c8e7c9cc3377473080f5062a05c28abc61d22ad46d66ed84af1ba946ce8d9827704f2395c29b8e60a367450c7128e290a6e41f28d8c7550c7546b683e91aca35f43742578e30a35b389413c8e60a32b10048ca83771ca9447685991ad186e05c407a911ca35b0c548d5cdc92353122471843498c3a0d228d3c0b5234b19ac3b2865500e1468e1dd814700dd465e02d9196a343016c0188070a33f12246ea519d82e642c46fb519b9b4636a425791998ac60fe283ec27720f9465e05a91958cd61d9432a805b232700e41db8070a32318f438343f184ee0c54006800f02e20fc411b50fb80b643ea8c7d0131ced441e8838e71083a39e28c6c66b0169462e8ac82711c49418683080b4a31306f483750cd883e108c8665061a0c20ab28c3c52f1c75461620f84231cb2460e8098e56a3030aec11e517fa2fe09f413f8e12a2ff387c13d8e60a1a3434473b51718caa45c28bec5bf08c945ee7128e2b0c3a12bc69651798a4639928bbc563186141be8378206a2e745cc10451758ac638928b9d00b055945c61d483b100e145be3b487518ea217328b6c1bd062a090c1185155a2aa45ae197833b186d45a65cf8c8306822ff28b0c05b22c1459e31e86b6a2cb0f0c72e516389ba13528b0c03700d9457e28d85a2a2bb38cc1288e0aa2b7016c854515984ee09b471b508380b6420a29bc5370b45455e2b18e76a19700cc01a8d97030e36ba83ec27f1c65416e29885a28d07016c32e871d0d3a0814005800320f9197602d865d0d06432a213c42720b5132e2658208a2ab2f5c19a8b8c8da71cfc3695083a10619aa8a9c28506a9422600880b5211218da354c71d0d5145468a88df684a3070c1285151862a38ca374c7550dd1453e1408e0c8deb1b5c37a4253810e094c11e514d850e452e2d9859ea293442405a51478cda02d28a2ce21062a38da8a1c08b038d4506895835e84a3022c128823ea27b016c066913ca27f051c6da513d812601bc89dc63d0cc944e61428350a26f020c1185135829a052c6d55133866a0d62898c76f0d9b1da436646a78e7e1a9a896d0871bc944ae3ad86dc838f071c1448240a2531c74320511d9bb618746ee505f816a417c03751158b6a167a3adc75d0eb5402633980b49bfb37a48338dce909f3734160d0671bcd0a9e16582e482e7213c0b98de71c8e419c309860f05820a9c2ed85cf06190b062ed85cf061a0d5c6fe82c118a10a9e1b482a68d431a8480482a4a14f3fac6f84d4585ca18e60868478854f37f46014173a2220d4442781731a8a37941538de104de017c35c908f010e001c888835720ae036c1aa80c905f210d42178def1be2021406b8639054a378c35b82410eaa06d434c8204854f1ae484780872222429c1534d45a222176c2e7808920ce44748288029061e09041538e34909f05cc843884f0bb6173c6a28de922520ae488a8dfca25335146f4884f0bb6173c58a8341222a2ac26fecdfd065e0d0464b4dfd97e60cd45d24d45a0ce213c2ed85cf061a351415c8b151bfa2ac26a2c5db0b9e0c344278d45174a325c6fec3411c8d35162ed85cf061a213c7238335065e2fca427c5db0b9e314456182b91806421c6f39067061a44aa0b9c173210e37f20b9cdfd1a8a05cc6f342c186762e4a0b9cc510bb6173c833830d172605cc8948c0282e7213c4298c3118a20ad416182c1189e05cc06481a5187a131c728842d1c9a11246114dfd9a8a37f48968de6a25f4114171512da0ce314430985db0b9e183c1b4830d180644ae5c991298676391a893c2ad0b4a1662882c5a50b3537f66f3824320da440471a4d458486176c2e78d4520da379c833911d22020c3c10d91051c42092410c8dfca24b17c426486229a8b3514723512385960b8a890ce811cb1447e72c84211cc1446e044911aa23b44441aa511b847e00a48285119836a08fa88bc5e70c0d35166a28de6a22b086c1854d45a22a0d041978c971a6602240b981a5096a351288ad067065a445419a90670112176c2e7830d17a62e940b981a5096a2f7288ac5db0b9e0c345f941878112061a889c089006600d46cf8db7030f03fc0c38174a2230a4c1428006a20b425c6cd5101a0ce))) (q (q (ReplayFast.packedGroup 6 0x31c20b81630102016c21a8e5906e648b42d991d6a45b1bbc37887670eaa1bfc33783f3016a101c13a91b79b3e094c71250fb8776105c1ce843f0102016c0c990fb22fe10f405a866b0cde1d943aa86550de246dc916814502aa01bc002803523b237042918daea45b0314060813d245700ac1ff51b78102064c02d80b50cda1d9c34480c70182058c0af911d2372474c1208489036a38146e350fb8326105c040805b21f602d413d91879c3a11fc70d50fb886a031c20b866d0cde1d9c3aa86890de208d48ec85b38a3616cc2cd42358326058c040800d06e605c418a91b682c743ec11a816301a603549079087243945ce02d829306a20d542cf85a306ae0be42d2851b0a5e461c8b98e14a4530ff472c522784d6167c2d88e1904de38fa907cfeb1cb547b61828354a3cb3fac8438e5aa0af02342004167a0ae03220b1c16309b643ea0b1d0fb086e392487d842d1c9a08d487d843b0866059c0b190ab095a3962488c66f0eaa1bc433587650e060eec8eb85231c1e13542d3920e82cf086c0b1d0fb02c610cc0b38e4b21f610ec2e784370bae14e47298563122231220b3c23521f610ec729816304f210cc20980c70102016c0b380b50cde1d5437886991c2206f429191d70416479472c4163a1f610ec11a816323da450c8558e24a3db43ec21d842d0c1e18440b185c10776394c21b841302be175c2e7853921fa0fac0b392250a4647b47075225a1f2312a1f5c3eb244709cc13e8e0ea1fb016c0358e211c1a148c87e416382c6487e8a18e2282c708d487d843b1ca610cc21b80c70182175c2e7853902c6488c90f922504a6421c7125225846a421c6cf521f880e487a911ce2b0e46396411e90f906a20af4625521f984630a42c38c2082c743ec209808102ce059490f91eb02c6094c7114163a1f610ec7298433082636640b18d96a43f43ec21d8e530866104c7158e1702c709f40b151eb8066101c04a86630ece1c148b14235a1f608d406a91eb1fd6487a910c2fb0ac62e4a90fc4c30961481e21684371cd947ae87d8235019a035490f808701a6487490d83150196481c91083fd23d5488603382830191481e87d8433240d487e7f58da4a3d745347f58e731cfe158c8f5521d9fd638fa90dcfeb243336941298e2ca42f38cc1298da8a40f08d406a90fb085a12b473951eb873a175c2e791eb1c3108d687d90e30469480620d9077a3f241621f3c3c1089d08d687d823524020f9c9024537852214da1f3d077046a0c541f383ef1845480620e8417240108d687d8235240d4856141914aa427016c8e05189886e10ec7384235a1f6136c83b82770102064c02d80b5046a12b48c4866b0eca1c0c87d842d1ce60eec10d8e3d0b4e12dc228521180b60014038520f89ba114a8c4c235073a41dc13b80810326016c2568e17046f1c8c8c44235a1f608dc11a8e79241b10ec8fc4237846e392a11ad07704ee02040c9805b016a19b43b386a30cd61d943818655062a43ec90683bb22c60fb420391a110a608d426d8243017a10ec0508da8846f41dc13b80810326016c05a866d0ece1a8c33587650e060c5487d920d22c60fb411b84db037a10ec70f520d89b6482e216843b1cfd458e1dd9163089d41de87d90e320ed47f621983fca0ef43ec83b91fd08361084900cfeb1ce547f683b827f032643ec040805b016a19ac3b287032402450c8fe9209a286136c216821b1c5a38842d383bb22c6114a900d07721f647ec9009207895a48160b08e6aa407058470a4e03811619bc3aa86990cd61d94359865504fe016c71d9203048608fc01481b50386081470182f905f645846e981450275480e13f82a90b4e3fac736520184fe064c1f5c08100b602d41f591ff018e136a8ffc08b0cd61d9432a805b0482070c6fc803700e20ef470d43eb8116016c29184db018e09040da906e82c7022c040805b016a43ec140825104a608f41208243003e06d40b18e6707d639aa733c4371b2b039406443eb8cda1d9c31b866b0eca1984040805b1c06368401b83ea82c7020402d80b50cda1d9c31b866b0eca19846ca80371c0a385c6cb837302c5381602d8e669b2b19b43b386370cd61d94330808100b638146ca83730066058e0b18092a3f709fc040819300b602d433787550de238ac70691fb23fb058471451fb8a46475c7f58e2ca0ef43ec8f78e7923f6105483b51fb9c66022c0e3832d22fe064c040805b016a19ac3b2865521ee058473850f7a1ee0ef474150f78116016c0388033006e136c6d48e0b018e43da8aec66f0eaa1a6433587650caa38cc04581c71c3e0cb48bf805b22ba0a040db9161048208140a2801f00520be417d813b1bb947e6148905aa3ef0bec34151f5a3e639ac7148415237e39b28f9c41d082e38ac8df8e72a3e309c413d8e0e9bf70a346fd50e180b63854714808b051a43828f7c43b09b546de71591bf2375442e21d914ca1f712a47284e678a4641ba426ce670102064c18a884c9ccf033406a91b6909b3a1413c8e67202639bc212808d109a390c87d91ed221639f28f6c60f0c2210fc2d385c118a6161c627484da026399c7428e6f084a09e402d80b50cd61d9432a866f0eaa1bc434c821b1d0a09e4737842500b6175c2e78e1d0a7206f4291820b109a0e8c17c82fb000a376c03781450281399e8098e6f076e0eec73383fb1cf9) (ReplayFast.packedGroup 6 0x233c6938c2f1a5a03242bd82811a523894159822b15e91a3614391148b7f0e840558e5b1c26058c2eb85cf085610bc72b85391ca6076e2918d271a5a15ec2df8d288157058c055841303b645340b083a588263a0488341db8826076c2138e85084a10848c7923e83b7104c8a640ab81560e8426d81630bae173c06080c7085a10dc21d84332416481c70c8e730a72148c6938c2f1a5a158c19a857b23f631f469482bd047902ae1d08163015645340ed8e1d1c32387c30e80e9186e238c47380c9062a453a0edc1930102016c1d080ab229a45fc05a86710e7e1c6c0b181db073a404c1d2868d062a30c48ab8c368d1b01a4346917d9cfa38c40748da08d1b01a40c981630c3a239c26884dd01ca03241408e2d0d1a0ec48be468d89ba058c65b84631c5e156424b8d38874b064c040805b016a19b43b386ff0d461a240b18e7f22ba41640748315037a0fc41f9884502de08c404881790486028c6d441dba2fe058c2eb85cf0a7248fc0ed85231196349c6178d2d062a18742bd8e31247a34a20edc66d0ece1a8c344819302c602048ae8315037a05bc0b8823101de090c6e0817f20ba36a2055c1930742058c040805b0182031c1d2917f016a19ac3b286610caa1a34055911d085639f473f861d186e0c54716921904a2090411e80331c0e006401481b5048645840ed8093028a0b7c0898179026236f2055c5d70b9e0e7429c91870326020402d80b50cde1d5434c80c70182058c8ef8523185e34b418a83410c3a38c4055820aa3bf064c040805b016a19b43b386ff0d461a240b18e7f22ba10a4725831522c70fc473dc16f0ddf12fc1f943a5818e064c1d0808100b610d421784391ce63864736837304f602d433787550de216cc1d183bd1cf50e868b183a51c260e8426d8163010210dc21d84331cae394c72c852306e6475c70d86ef22e31d9c37f43a5874a458e2098417083610548a69058874b0e841d284da9cc703946d0c08b050203221d2c1930742058c040805b086e10ec219917f016a19ac33687650ece1c0c37f83a51c2a385c70f83732466458a1d2c0810326016c05a866d0ece1bfc351866b0eca19842198437018e03040b183a5077646247358e6307ee0fcc2b180051b410e96040819300b602d433687670dfe1a8c33587650caa173c21d85d7086e14e421980c502c60e947358e6322db48441f943a58102064c02d80b50cda1d9c344866b0eca19540b183a5062a05c461780eb000203d4291806f239637721d2c0810326016c05a91df22b90e860b1808100b60e841d291c122da397c7098e57032a01a48098e59229a45fc72980b50cd619b43b287670caa1bfc70d836b001e48441d89170a383106420a90d0a2db0e941d08163229a45fc91f806922da387470f861d186e239c18a8e0d050236528b6d0130102064c02d80b50cda1d9c37f816322da0f148e09235062a30dc9178e82a46b19c439f871b0cda1d9c37f819302c6020491a915ca3830ec403480810326016c1b5800f22e347041d4516da02619b43b386ff02c602048b69171062a30dc729922fa33248da8b8d01300d219c439f871b0cda1d9c37f819302c602048ae922f0c3a13442718e2f050245c415f83f3089234da91fc5d70b9e39bc73885390c3a34b461b8d3311c615e418a8d371c5248f614082bea477016c05a866b0eca1954038800320dd0afe045823d057e032287dc0e503590e961d081630102016c06080c708260e9472f8e57032a404c21c8e5922fe394c05a866b0cda1d943b386610dfe386c00290fb1c4a48e62b1840507ed43ee129823d1b3e090c20380969c3746641f98e25080e094c6cf43a588260e840b1808100b6064c87d917f016a19b433887670e7e1bfc38d911d20260e948c08e1b246a0c548cc8c37246f187473b5235a45e1874268844519d148be73b8e3107e6094c2038da69c370e8402d816321f6104c040819322fe02d488e86710e7e1c6c70d83a5076219bc3aa8699018a0dac00783ab0a36081a8c0c66d0ece1a8c3448193010241648ae83f1245d386e0c984131c3a387c30e84d109c6386a1d2d0130cda1d9c37f816322da48bc8c0861d1a6632dc1d28d2d0af2157469b51818326104c06380c102c602048c0522f8cda1d9c37f86890326104c05e80c102c6020482c915d07e60c54201840702de39a46d4817900a6027a8c0d1d31cee4664718516d8cd61d9432a9210a23b031c06081630bae173c7378e710a72187461b8d331a5a0c542bc8e29230234da87dc1930826031c0608081086a10e47358e1504f602d4335866d0eca1d9c33086890d461bfc73183f3000a0fc46d0ce2904a608f46d08243012d398e13d80bd0182020420184071cc6368412980531c5245b405043a182c6020402d85d70b9e0e7420b83bb21f645348bf85390742397c7098e53032a48ba1d0d0fb229a45fc20b81630102057c02d85db0b9e064c05a866d0ece1a2407283a1011a1004010802b01920a0488e922d8616050a1d0c66f0eaa1bc433687670dfe173c1ce85d70a72105c0b180810742476491687230a460fcc919d199080e48c670682531b2d48b6742847f1d050e861b983a11cee39e430e8d2ca1f70eec20b839d02c6020402d85d70b9e43ec72f8e13032a48b4729917f0a7248be29180b51a5a349c335857b0eca1c0c2648452a45b)) (q (ReplayFast.packedGroup 6 0xeec055805b08760abc059819522ea3874721835106aa0d5c17c84cb23aa38c2265c0c70182090411e81b504864252157c43b018e02ac040805b0a6a0d5417c82af1c3a390c13780b5219e302a157c0ab055e089c26587090ab309d470744cb855e031c29a835505f20d441ab84350156020402d80b50cde1d5434c8e3507f2477470b43f98102016c05a866f0eaa1bc433687670dfe19ac3b287030776058c1b991d707f2146c2cd82ab0b4a08ac2658452855f031c29a835106ae10d406083bb0156020402d8559048208f40e18243181638bc1378e171bf200dc03886550cb21d943aa86ed0d6e475c157851b220938be05590de9817031c06083bb06a20d5c2ac823d0486016c05a866f0eaa1a6483285b5818e0d5417c80c121a6383a2acc05b1c42383413780b52476472433545358876031c06083bb02c6020429a8e1d1cbe09ec8e9923b1c62146c18a859b0aba302a29ac435018e03041dd80ab0102016c29a83fd0482070c2438e131c6e380413791a4890f15dc1dd843f0156058c040805b23e246ec05a83730cd619b411a87650ece146c243847f0e061bfc2cd83f90b4a13d4229856909921cd465b876d0ab21d5c3028d388a6b10d405e80c701820eec055808100b6456405a866b046a1d9428d87030b3616942298451222a396471b8407080619246cf910f1ca90ff623f8e2e8157058c14b80ab00ce0a0c1fe84130a6a46542da8e53084241dc07480c911ce163446b51958a6a104c141839d083a41dc8e3868d220d41de7408e728a6b104c20b841b082a41da1fec3fd0a6a064c84391e522e914d6843853507fa02ac141914300ce0a5c0b192070b6a46cc8ca9197246546ce72d8e5301d2471c8d980c8a46738cc7128e2d0c3a03a447380c8a40f481c8a5915d23be48549089176a42b396c2158e56a4230c5430e8c36a3bf452c73f842b1ce14576716842b1c51452e21784391cd914d684385349cf702d48b8866c8a6b0ff405582832286058c040805b0a6a452c8d680b50cda1d9c37f915d2422020402d80ab22860a0c1fe8535229646b405a806702c639ec8cbc315186e211430e80c901d239fa29ac3fd0156450c040805b0a6a1bbc8d680b5232e396c2168e5ea32f19b43b386ff07fa1bbc055914302c602048ef884d085a10cc90591571ce51bbe21d842f1cf914d61fe80ab0506450c0b1808100b614d48d680b50cda1d9c37f86ef22bb389472d8e53238e455c72c46ef8102016c05a866d0ece1bfc34483fd02c639ec18a8c37232e05c40b7861d1cd2003473f83fb0dde392a73dc6710e7e1c6c33687670dfe0ff405582832286058c040915d1c5a18748e384d11c560dcc25d83f28a6b020421a842f1ce6396c716837304ee0c5405a866d0ece1a2437f8e7a87fb14d41fe90872243136c8ba43fda10e14d4055828300ce058c1fe912123f246547298e5f1cae404c73391b3a29e39628cad14302c6460626d91779cde38c47429013062a45dc73b51218102016c29a80ab05060ff48d980b50cda1d9c37f914302c644849199180a24314d490a80aa87fb14d4055914302c6020402d919507fa46b405a866d0ece1bfc9088e251ca6455c89052118cda1d9c37f80ab2286476e26d884d82c602047428e31109a455c73b43fd81560a0c8a184db1cbe058c71891db062a0ff473b51958a6a02ac8a181630102016c90891ad016a19b43b386ff2466389472991571cb202348ca52338a6a02ac141914300ce058c0af80e501922114473861d22a1484629a80ab0506019c0b1921101ca0324043808d1b3e3964917c4071145484605582830a6a168c28d806702c6020402d80e50192023442288e7046a0d0c05a43fd908a0ff229ad0870a69392621c8e48a2af0dcc8cc4e1b986e132461545359c3614d40c99175086e395a29ace1b0156450c8ab91ad02c6020402d80b50cda1d9c37f85352303389472b8e53202648e472c45358156450c8ab91ad0102016c05a86710e7e1c6c70d81632302463c9088315186230dc2b18587185e14d473784331cd5484671884371c51463e8a1861d186e134418a84e31c5d386e70d81931c8d386e055914322ae46b40b1808100b602d48c7866d0ece1bfc9088e5f1ca610cc72c83731c354846055914322ae46b4040805b016a19b43b386890cd61d9432a918f0776058c8ef8315241305c40008070a3bf450c718866b0eca1c0c904915ca31f455c723808100b602d421f839d098610f40608163231e0c5461b91970c3a39a41bb83fea31f19c439f871b02c6457430e918389c213428abc0ab2286058c040805b087610d421c917522ae395c7148e6b062a09dc05a866d0ece1a2435186ff22c545d60c981951cbd455e040805b22ae02d48ba82771c8d45d690f80aaa2af0eec21a843b01560a0c8a1866b046a1d9428d87030b3616942298e511c46391c88ac163062a132e2648c36846b19bc3aa86f10cda1d9c34491d723b208d472c40aba10e02aa1fbc4cb01690e8613a90688157058c1d080ab1cb603a41fb84130d1a447c88a918287ef0e8405583f70b7f483c72f43f7874202ac72d80e902c6020402d81950b7e1a348bf8e53016a19b43b386890dfe445472b8069202639648a780c9050238942b1919907ee003425f816ca29f022c8ba88d6a22b394c70985d70b9e0e7429185391196) (ReplayFast.packedGroup 6 0xc019816d0aee36a40bc82430149159607c917f046a14d426d85648a6b08d421f80ab0c1e184407c85c100e6058c29a9143235a1c240c985b48e13394c72b8e250b4e404c60545b58102016c05a86710e7e1c6c33687670dfe1a8c344866b0eca19548a1843f0156183c30880f90b8201cc0b1815f0b6a10dc8bb918f07e116d67388e290b4e0c546194535846a10fc055860f0c2203e42e0807302c614d421b917502c601cc07c843f0156183c30885c1046a14d4809917f018e0304040805b0b6a394c72c85a71a5e19242b18243047a38922dac16300e603e421f80ab0c1e18442e08535086e031c0608565048208f40da82430aee387c2ac8e1c8aef020402d80b50cde1d5434c816320ca45ac10245658102016c05a866d0ece1bfc35186890cd61d9432a843f0156183c30880f90b8201cc0b1815f22ee15641f8d0591c6645441f885b51866111c1f945598b4e187469b45358bae173c73885391c5d08d621f80ab0c1e184407c85c100e6058c71b8e3b1c8a14d48098e3d0ab2136c721861d046a064c040805b04fe02d4339871d0e8219c439f871b0cda1d9c37f866b0eca19540b1861d09a21654226844922d91566055808b038e383c13f819302c6020402d80c7086e090472181b50c3a41bc11acd330af234da07cc07301f208d472491f8846b02ac07d823522e61c241378dfb1c2908d6149835505f2020402d843b08723854737826f032a427c05a90cf1c5103ee71d84391bf614dc8b985591c4103e603980ab02c6020402d823501f2450c8fc918b087610d421c91751cd6395c71480b50cda1d9c34486a30dfe0fc420283f281f301cc11a8565224201cc11a85650102016c07c8e571c2637ec1378e25037a484c2d18599017e02ec2d286490486091c1228d9f161a380207cc073046a15dc0b1808100b609c405a866d0ece1a243a88315186230dc0b8800b01f603e446d8c2f09ea17bc292916f0e5d236e29792131c291d46040805b00e608d413880b50cde1d5434c85650ea238a424380690a5e0ec41e083a906ea389a3a8c28d1bf6168c28d90e08acb058c040805b0182031c21d843922ea385472b827b016a19ac33787650eaa1acc34c85650a36166c2d28649055a090c8aa823d05f241a471445659c2a016c73290e0846b15dc05581630102016c71b8e3b0326404c21c8dfb1c7a14dc71091451c1e47c40de8c31186e484c05a8565185e19b42f787670a4a1a2439781710ed203ec07c875080e710fc05581630bae173c3078611073a08d42e080732156394c29c8e2f0dda383c29182af9512349a039c2af224208d40399143235a058c055843f0c1e18442e08535055e020402d80b50cda1d9c37f8e511ca638942d3915711b648a2728c23500e6450c8d6808100b602d433687670d1219ac3b287030caa058c055843f0c1e18442e08535055e0eec72883150b69394671985a71a6e114c30e84dd09ae38c2039c43f0156183c30882350b820abc1ce81630102016c2eb85cf22fe14e403980b50326394c7178e3680e70e742e785d70a7245fc21f860f0c2217041dd866b0cde1d943aa86550d32136c4888e2f237201940394e2f8b4e1bb2039c05b1c3e46e403880730006051410282f9028124461ce85cf0bae14e471b8e0f1c8a390c2a2c61d0a4634b211ac2af0776058c2bb8235065a0a4c2cf85a30a8a150c65b8fd7196908d615791f922420abc1dd80ab0102016c11a9159016a19ac336866f0eca1d9c3aa86550d121a642da83151c2648ec83480730a360be40a285a3018604cc0a08dce87d7020402d80ab22b202d433687670d1219ac3b28655044e058c8a2884302e203ac00080f500de472c6e5423581560fac11a91f104de384a11ac3eb055e0eec040805b016a121c8e1828d22be08d2243c08100b602d433787550d3219b43b386890cd61d94359865502c63834712923b00e2146c00080030b3205c410285a5065e0ab21f5c0ab1c6e38848e1828d23de121c72142af887e02ac0b1860f0c220abc8a183eb2156170429a8911032645d47298e250866169c605ce590ac634ba488c16301560abc8a183eb215610fc30786110b8214d48d683bb0102016c05a866b0eca1c0c72985a708a612ec22845b582c6020402d92088a6b45147228c31186e0fe62bd8c3287d70abc063843b07d645d48f690b887d710d421d82af2286031c05583eb06a20d541ab830523560fe413683fc87f302ac1fe8e5107f2467a1fece430912372a1f5c435087602f406380c1077602ac0b1808100b60fac8ac80b50cd619b411a87650ece146c32a87030d12166c8d085a508a611441fe8e771cbe101c18a8da702de05e404f43fd89c6445472e43eb88760abc8a183fd1c610abe1dd839d087e02ac0b185d70b9e183c30882af0b8214e429a83eb0326394c37685a70b6a38da376cd371a5e161c69445b580b6383c2da8523216d0fae05582af000e02ac157853507d6020402d80b5073a173c2eb8539087e183c30885c10776302c3768e1d1c26387c219831512221c8c9124c0b815614d40b186ed1c26484470f46ed810248ec2918e528cb338dc9088e448a6b488c72943eb8156031c060815f087e0eec1578535048200b41ce808100b602d433587650caa0ffc21e83eb21ed14d61ce85cf0bae14e430786110b8243f471942af818e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e403980ab02c6020402d84870002450c8c580b50cda1d9c34486a30dfe08d415783f10016396c7298e57202639648a7856323320034007816d046605e412182471b3e0374051400ba40e462c2438081062a30c4422817102de0fac00580ef02f208c41218247048a3a041fc92110ac648148bb43f1855e08d403984870102016c07c80ab0002450c8c580b50cda1d9c37f816307e2396c7299157221a39621f8c2af046a01cc243808100b603e405580012286462c05a866d0ece1bfc351868902c60c54422817102de003400580ef02f208c41218247048a0fac1f883f92422476a1fccdc11b52382c02a870887e3058c18a8845186e020405e842d085221348cd861d013a370402a8e0a87d730dc618860f0c2217041fc8e7e855f487c000423580e6121c040805b01f202ac0009143231602d433687670d461a2414882af07d608d472d43eb852201cc0b18081062a21140b8816f001603bc0bc82310486091c12290f11b7a369470391f900aa02f404e42af8522450c7168235885e416a000c073090e03e40b1808100b60fc48bf80b50cd619b433787650ece1d5432a86b30d121bfc34c82af046a000472d8e571c26394c8098e591cca466428d836f1fda3952000c16300e6089c903917f062a30c474080010277147470f400180e6121c0408163062a05c400080eb108630dc02d90691cca01b417c8751028a04ec7304235855e01cc243808100b60fc48bf80b50cd61d9432a80f9015608d472d8e57242a384c71291c501760fac7f68e550072459403843eb8116146c83783d5036a08fc12186490b4a118211ac2af00e6121c040805b07e245fc05a86730e3a1d04338873f0e3602ac0b182351c3e385470692031c3201a42158e1d238a18741f584d0846b0abc03984870102016c1f8917f016a19ac3b286b301f202ac0b186ed11a2022c11a85770186031c28d85b511b61d4469985791a6e19242ae8243075200b411f47518b0e15fc3a88c3091b719ac3b286b30bb6173c7018e6f0c3a34cc2bc82ad061645522dac0f90102016c05a866b0eca195473885b51fda01c473483c31d05234615783f100e602ac0b182951c664374714920707ca01a48fd91770c3a239c07380c88ddb183c3088e2d0b8239fc2bb851b1fee1bb22bbc08b016a19ac3b286b307ee41bc17c81b522aa08fc12182a4846b022c11a80f8855f01cc243808100b60fc48bf80b50cde1d5434c866d0ece1a8c344866b0eca195407c80ab02c60e742bb82af11a20c5470991791ca523462e785d70a72058c0408c31186e21140b8816f185e002c07781790b0e08c46e091930486091c02b8da90e13037404e42af8b9e0fc42eb839d0a7245fc039848701f2058c040805b055e384c7128e530116148c693906f1a5a06d42bd8595847e090c32442af80e60fc4243808100b645fc05a82af1c1a165426d91868b2b031c8ff42af82c602ac03983f10aee173c2eb839d0a72121c040805b22fe02d433787550d3219ac3b286b301f21654384808b238a02ec15785a50c920ab41219155047e0be40da8204855f173c2eb839d0a72058c1578163015601cc2bb839d0102016c05a866b0eca19548c983db08c11c261ce8e3321ae148c61783411a5916560b180ab00e60fc42bb85cf0bae0e7429c84870102016c8bf80b50cda1d9c37f80f90182031c21684290b2a08d6120823504791656719884d0a4645ea2bbc5cf0bae0e7429c860f0c2238642e08e7f055f148c1578d288acb016c05a866f0eaa1a6433587650d6641a4909833b224d0fc603983f1090f064c907917487e30fc424380ab22b203e40b1808100b602d433687670d121a8c2b28e13062a21140b8816f001605e41188243048e09146cb88d11bf1159633787550d3210bc02d8e650a3614d62d88598890f02ac03981630c26176c2e7860f1cb60c54185836922aa2ff21f8c0f900e602ac1f8842f237e489c7128193090e0ec42d8859f017611821f8c0f900e638647168e5b04f6022c1468241047a064c11ac1b5048615da07cc0ab01f2001c07c8073015643d471f40f980e602ac71f808100b638dc0c982351c8a09fc05a86710ce61cfc38e871b0e8203e471d842b00d238dc722827f0326058c26d8e430cb2187471084d1238a0fae26e80bb07d616942ca83d50a360eb21f5c42b07aa119207cc0ab1c6e064c11a807302c60fac8a180f887d738fc7f58910846b02ac0398e3f085e08d414890ee846b01cc0558e3f085e38dc0c981630102016c8f880b50cda1d9c34486a30dfe08d471d90c91bf638848a29162846b02ac71b819300e638fc8df80f99c420fac1de8e4080e701cc20b841b082a47048f7905880e702ac07c8007087e02ac307861101f217040398163046a14d42b291430e120fc42ac918087e303e42b29143235a020402d816300e610fc055860f0c22170411a8709032602d433687670dfe1a8c344866b0eca19540af83f08acb14d489080f922fe08d421f80ab0c1e18442e0807302c6020402d85651ca6384c38485a71c5e022c28d864920de090c88c456581f245fc040805b016a19ac3b286b3046a10fc055860f0c2217040b185650b4e34dc6198751866a0ab22b2c565011603e48bf808100b602d433587650caa08d470f85b500e20f1474145b58102016c05a866d0ece1a240b180310002) (ReplayFast.packedGroup 6 0xfc428e8563212e368a1f8c5cf0bae0e7429c8e3107f20fc21d2c413018e030400081731bee37846f790b1010a094c1208d93036a033470241db843600041d281db019602848bf858e83b7031c06280c1000205cc8c48e670866076c2b18e6a8b1f035420980c70182016c2c7906702ee00a407580ff048216fc1f2901321ba38546e98db901060bec0a390be8b7f104c000817300b616cc04180b50cde1d5433f85b50ac6385c6ea85771b7516d602d8ddd1b8215dc70f45b38826031c060805b00d6071c7068dc9010a0bec05a90c320c5163e06a8413018e0304000817300b637b46fb9013216237bc1288253047a02146ef8d93048602d401b84072212025a21ec3bb01aa104c06380c100b6002c0e38dd51b76020c01a814720bd0e9605083a5043604ee06380c102ee00a412080ff01d6419c00081730bb6173c189843d086604ec2c6c1971bba3754243c5631b9104ee83e80d5082600040b9805b090e0fe404180b50cde1d5433f813b00b6148c6ee8dc10aef0bec8234487873a173c2eb853901aa104c06380c100b6002c73c8e17038e37546dd81bd0106121a21ec39d018205dc015843f07fe10f228ed0971b51132e00080cb073a173c2eb853920fa016c7428e311c3a376c6df80830a4606f4243c2fb028e163c5f743f99c66148c70643f19c6638346e4861d05f62fba1d2c0d5082600040b9805b1bee09fc1d29143216642c421980cb1bea02d430e866b0cde19c43b287550e7e1c0c378871b23ce460a1d2c0011bee09fc1dd80d5082605cc6f08523074a42c421982b4874b000402d82530cea364a15ac0011bee3784291839d0b9e175c29c827f01aa10fc209805b019610f46fa861d121e02d433787550de2478a050c001050e0fc4050914c846b0224043808d1b2648bc6f740a18522000415a80a104690ad6000843b019610e420980c1052201cc143805b03b6020c13b80b50cd61d9432a83a48143000421d8435056a0fe48a180010876032c20980c501820a4403982870142419c0bb80290846146c00582772355108e2ed85cf061a0852050c3f92286000421d80cb082602f4060829100e60a1c6f182770156002c20184070a3637ac6c9859b00a60aec05043f9800210ec21a82b5000210ec065841301820a1c2118177005209041fc827704f638321fcc29100e60a1c1fc4423800210ec0658413052201cc1438de104f60fe62d9800a87e337a40448177003a36540008dfd087610e472f84891cad0f560448177003a36521d2c00100b637b483381771ba603fc6dc835d806a0ade0a3806c82cf000421d80cb086a104c0b382b59bde39dc833919e855f422c32a4291885e1a320b7c0011bd23894044816e846b37c43778231a0ce12246eb41db800237b40b78e28838f00046f78e2b02df43540bb4167800205cc1f680aa8197065c0cd8ddb20ce37d2055c0850776016c00580b50a3619ac2cd87650b4a473a005c05b010a191c8eb40018002032c06980d5001602ac8e88e3f010e001c0b1c293085e059a055d0870017000406a80d302c6002c0b780ab243a196472140ab843605bc0b1800101a6033406a800b0156032c0e38d9f1ca6021c86c8e590ac6234c0ed842b01920ac415b82b515ee34bc63f835d0dc21b8c3a68fca83b7384c72985d70b9e14e472b85231a4d071e00080cb02c605bc18a88451086035400580d3019a02ac0e380c90bb6173c11841c7986e30c42eb85cf085614e461785871ca505be0b1800101a6033406a800b015605bc8e8921d1c6e391471080871c86071c30e89111c76076c7f68e3907aa436c65b41db8002034c0b7800b01aa48740b180cd015647440438e21038e244471d842b01960f542a3846082df000406691b704360004066923101aa486c005921702c6032c2ed85cf02de076c91f806922fa187447380c904630ad4185817083b7175c2e7839d0a4614e44658d2d0c3a45f20b7c1630002034c06680d5001602ac2eb85cf085614e40ed911c815738fc72d8e7f24320c549088c311cfa158c872400b8002034c0b186130c1e02ac217868d1c6e0abc055842f0d1a000406a80d3001638dc18a816301964744043884301920a4411a40ab800201ce06a8e4c800302ac0398001000d03e602d900a80030004039841305263ffa039c00102c603e4039842702de08c418a8c31186e16348354231800201cc88f9013074901ce1188073052243c2039c00100e60fc48c285be87e3058c05583eb8c26183c11a82af86d205c211ac5db0b9e0c2a118c00100e608c473690131ce6107c2584231800201cc20e84231ce6438c73e4171a2aa45a207cc00101f2109c0b7906b084a10847f590d082df00040398e7f08420e948098e7281f3000407c816f21ba107c8f78e3082df108c8f990e31c6103e620991c31bf647d2005ce3f1c420a348e2400181560004005800681bb016c265400b800201cc149835501ba05bc21785a304260004149807306aa03e4005826d01ba05bc217859f0b4a0d441ab808100b63fac70e819520c105be70c830523f2375c8a584890ddd037607c800b04da0004149835505f20d441ab80730102016c834869d0d2a1c743b286730d6602d415681950b4a1bbc2cf400b80020a4c07c807321ea0d5417c835106ae016c716808b038e41b41208e19048606d413790948003)) (q (ReplayFast.packedGroup 6 0x372c6d985771c1d02b6044817701fe03ac833868d056500c60008df7046237946f78ded1bc20214210803102c2032a018c0d3011600040b9805b016a19ac33787650eaa195434c80311b860bec1fb82050af206d42ca403181a6000401880fd1b5a18d40a68df2806301a4045800100b602b48b0806d1bbe00c401c81c3005e0dd46f540ad80d2472a04cc00b014200040b98099228608c483381670b1a08c4044817701fe419c83e839d220e016c056816f1c5637546dd8083006a051c05a866b0eca195473a806e82df136c83e805b010a02d433587650caa00040b99067011205dc07f908502f210b41d2816f23d6158c28e40ad8462419c00081730cea02ac8d48563237102ae2438ddc8133002c00080730132032c141813b07490266050800b22fe01cc044817701fe03ac014906702ce026426d800b22fe0284039808920ce059c0bb802901d603fc04c820b001602848bf807320ce0f542ed85cf0626059c1ce910701560ff488d824301590f560428674846f122473b40ad873a173c2eb853900b6196483286490a4643e419783f6815701cc044906702ce05dc01480eb01fe02641ce910700b602ac1f88647010608da04cc0c7048216fa039c0011bcd002e00591f900e6002c0508001087a0224833908502ee059c0bc80ff0a620a3404c80ad032e066c0658dcb1b56372401a90971fd637646c884b1226a091c1e2913c8133002c26d80a1001601cc21e808920ce059c0bb80ff0a620a348f8805b07aa38348658dc71b5e38740418147013242a21eac0a1001601cc21e808920ce059c0bb801d01fe14c4146802b23e2132c15583af07aa06f4041805b0a36484c732841f0d3a376c6df871d05f6051c32e4531a3e2168c2978e1505060aae6e982ab1b71132e6d882ab1b9110f68f880011bde378426d80011bda37ec6f181bd02e602146f280d300b6032c6fa90cd242615942cc85a50c9208ac2538c3680e7002c8fc800b00e6419c14180a102ce02240bb80ff23e23ffc14680ab0847385c1eacdd51b760aae17d81470d050a0e00084db0195059e84b91d081570dcc20e808523e2419c02d80b50cd619b433787650ece1d5432a86370d3202ac0b3820b8b22371a0b3c08902ee03fc075906700b606f400880351b560bec83440ab811205dc07f90671b6237240b38e0c80e7002c0008def23f202840008de509b600046f08fff051a378c0de841d010a09c4069817300b6032c05a906f0cd619bc28d87650eaa166435987030d3216942d882a9055a08146f8822b06760eec22883ed186d002e050800100b603040638413085e10ec21c80730196002c8338177005203fc12081db015639ac6e98db9010a00d40a390a88157028406380c1001605dc0149067018a02ac298842283b745648c58e2082df01cc02d8db11b9238b401a91a28157031c06080a1001605dc014824101fe03ac83380010876032c21780730826016c8f885b3010602d433587650caa05bc0558e171baa059c6dd416f80e638646eb8dbd02cf051c31a40ab882602848f880010876032c217807300b6031c060800b02ee00a4120906701d603fc2d980830bb6173c189908502e610f40b380ab0a3645540b8840707fa0aac1159097034a386c6d3400b800210ec065842f00e610e420980c700b637946f78df11bea37b4138808500160eec05a851b0cd6166c3b285a50e06114c2718df2814300040b9805b0142076c6f48dfd1ca602240bb9113005603fc6db814702de020c13c85631cb2404c2008e57082610a421980731cb6397c1dd819920bd05be0ed816f050238920edc0a103b6082c8a1828307aa3a04118420b83b60004265820b011a404c2008ded005605da105c4cb014245fc0ed85db0b9e163c83383d50626136c10542b380b637747198e1f032e0bec83a85b484170a04044817701fe03ac833800102e6016c06586470d1a43748688e171baa36ec0de861d05f6051c5cc813704561a0455a873f05661a6c5fa857904151a36044817701fe03ac833800102e6016c04284210ac638346d88dc9028e0bec09b86810e7e19c405a80cd0d13425c6cc46478002032c044817701fe03ac833805b1c663a142da8083084e1a0439f86710c8e02d22c7c0011bda08c40348e628997076c26d85cf0142175c1ce853922fe076c000805b0196132c1f2808d080200ac1b5837720a237ac6fb8df5062e0edc212861d0746243c37887550cde02d4066807321b2364a265c5cf0142076c00081730bb6132c2c7906707aa0c4c14083f10cb2158c33ad19f1ced196683391b88c8f033428e458f8b9e175c1ce8539000237c46fb8de11bea08c4074861d0a46022c140890d0191132e050839d220e0004065917f03b605cc02d85db0b9e03542c7808920ce05dc1ea831301d603fc14083f10996020c05a866f0eaa19fc2da84892169163e06a839d220e00046fb8de11bde148c0054231800246720edc21b0002076c1d280cb018e0304050817322fe08c48ef858f20ce05dc01480eb01fe09048ae85630c8e404c8e38e6c8c8f16fc039842b1cd5163e6f8842b1bd90e9606380c1000205cc216920b086637c473981770ac600a41208e2c8463076c0638001074a471c6f882311cf90e9600080cb014245fc06380c102e6176c2e783a520ce05dc189802901d603fc12085bf019a) (ReplayFast.packedGroup 6 0xc41898315044600046bd8d752442363a04cc073233a176c2e78031062638947158e0d1b9238cc17d8099073a058471891af0c3a2f5a04cc5d70b9e38a429c83f9095a2f42039c5db0b9e00c41898001050e0a4403981731bd237bc6bb8de11b8637c403180e105f6028421c80c9013208d2050cdc3221637b42448df480e70a1c018807320f2176c2e783131c8e442c18a80a1236a02c4065c2371cd502860b88b8d0142069c4b981331b9902c68da84af1c3a0bec5c980af87da2e2a050cb8d1c36387417d8dda80e70a1c2ed85cf062600046be8e251c5638346e4806301c20bec0398439019220b4411809987da2082039cdc9221643a2018ce230062467411180010bae173c6bd8d831b0e363c18a856318623fbc0b0853923d23612018d14d000200c40398d76806310ec0008099006201cc6c64099800201cc6c340319c4600c4039c15900ca176c2e7830b028100c6257843b052200043078d83062a30dc26484e91855002e1118d828003002c8438031000202840054031801600048a180730276425c84780fb0002002c09d90ab00e602241478067210a0d441aa81a1019210ec18280311b9606647214073801600041478355060a450c01890bb241a08c2000c00b00e60234000906702ee00ac20080c7014d0006039808d013200c405480b3001600046f08de5015e378c145835106aa09041ab82f9005a037420040af813200046f28de100e6002c0038031015202cc0058293086a0d441aa859f06ae0be42d280f880e701cc04c800b0196001a056c73f0cf501ce04c8031015202cc005800100b637846f28073011641b4145824104860d441aa81b5214501ce0008def006202a4059800b0462378c149835106aa0d5c17c80f90162169434e859f0b361c7421784390a361bcc6f891d71bd900c60058073006204ec050d1bd215500c6039808d006205dc0158401018e02b2018c0730132002c0008de11bca09bc018800680e7002c03980ff210e059a039c00b01420a3c1aa830506a2450c03980eb011242148608179027642ac84b81a1211e058c0e380af01f7440435c40af815e002c00081731b6638846cd80fb1c7e00d40a38229077644f20e3cdcb04da3722075c00b0002378c136912c80e7002c050828f06a2019c02d8073011242140bb90c101d606840648413041602d40418085038d082e005828f06aa0be402d866f0eaa19fc105913f026d082e000884e8277421c00540a18016176c2e780a101fe419c0b3830f22a503fe069800b000244b2050c00b014209ac0399067014d032e00590670526029a050c00b01424444056d067014e002a050c099000237946f78de10142107c20a90a71be902860008def010a002c02d80b5213e19bc1188de30eaa0a4c34c83dd06a9026600580010bb6173c142835505820c3a005c001001637a40448177005602641ff8e58813300040058dfd1bd202240bb80ff1b6e051c0508167222605cc04280991c26450c71281db0ac6394c056915b0332483472f40ad8826107429b8e5681330214000800b1bfa37a4044817701fe36dc0a3908502f202840b391130c6a195c3b386630132066472f920f212e367c2038094813302840058e37000237f46f4808902ee03fc6db814702ce18d432a87650cd609bc042805b016a104c20f84db1cbd002e05080010016023404c80672286076c8de80ad23fa032a056d013011a0004056820b1bd902b6046813b015a082e915817682df169c22840ad8002016c6f28dc3216637dc0698425016a19ac33786730eca1d5438e87030de21d04056848909b637d209dc00100b6419c6f290b31bee034c21280b50cd619bc33987650eaa1c7432a87030de21d04056905700560ddc6f58039076e4732056c0011bee10946f280d30c1e184421484331be217046fa85930ab1026600580010132438c0654099814247c40059013011a0f940008099219237b470a80d320ce05dc07f82aa8133028400591f10062023404c906702ee00ac200813b085210cc6eb84891cf902668f8803107ca000402d8df71bca378418b842501a6026482b83771bd60edc91d90b70012081a04cc001085210cc15a8df08063404c000805b086a470c82b802b06ee41446f58de51bda37848598de300720edc06980710caa1d943358695016a399420b851b0a6a37c2005c00102e6002c01891430462419c2c6800b0062450c118808902ee03fc050816720ce41f404c805b015a37546dd8e2b006a051c0419083016a104c90084271ce63fac73b40ad801600c48a18231011205dc07f80a102ce419c83e805b010a02b410580b4815b00040b991430156016c33587650caa02b42b1835d1b6102b633587650caa016c1ae8dc08063026400580a10002183c308917f00620224833908502ee03fc05681970196372c6ee8dd31baa10dc26b8feb212e067c2e08dd71b2237642d38407226a2692056c0a1001602648bf8031011205dc07f816720ce108c005917f0142026401890670bb6173c18980ad02de082e20f8421082a41ac73f416fa2360214044817701fe03ac0b3906700b602d4335866f0eca1d5432a867f0b6a05bc10590cb1b8e0adc6d7420b810a016c05a866f0eaa1a6433587650d661984121800102e60aa4832857922aa41bc10483ed000606dc17d80971b8a09546c8416f80b6))) (q (q (ReplayFast.packedGroup 6 0x1b2c458431d866a0c7236ac07f01061a32365c4b711991b1e0fc82f48d870e5423e46b18c5e13a2356c62b0c351aae164833b05fd1a9e190861a8d470b5417946a186420bc21d7c3af0d5515ae2bd856a874f0e9c382469d8eb2182234ac69505c91a6627e84fb005d1a562e286088d230214041856a8d1f44ac1ad468d853e0932345c1f305dd1a1e165831e8477070c11d4685810a020c33d46838eb61ce2340c2b906d119fe3ad86088cf713bc2b64679810e036c064466b80a6426a1d1c0e70cd50abe1d182af00e119d601c83b707460abc0374673820a05d21c0c38106fe178a338c32905dd04de17d80ed056e41fc09b466f85aa0bba336c06501910396072845f08c216ec273466b89ca06c2211c1b90466108c0ee4663887618da32ec2cb0631196620680948c8f10ac128464585c61af436d83588b7b10ac22f45b78b7a16dc30d425d81760d4212dc25d04b6186a321c02d07350c4e05683128c8318f4038463f86ea0a0a31dc3a10d7518de14985a08c6b0dc4284426381fa04fa12fc2630c32097a319c703089d06360c6809c814b036c856404f809e02922e6c41f022d076e04182450372076a2dfc0e7035916d61fe835a8b670dec1bc85e28b2b1b1435d442388461a922c9c26f0aef033c01e824b0aed1646073845e86231a9483d82b6840f013c103430986121754188458f8412163687683a2868f1b4c1a3401f80be007a0edc26d03b515de03f90c68acb017c83743f780be0fda2acc5ed0d9503e613780f88a8b018485b40ab80ca02aa1f3c0d507cd14de03f913c8a6b105c8ec453180fe478228ec2751ac901c602d807080db016c036406f80b601ba0b5c08102d5081602f8204812f01fc04b4233810608ca0b6c08102d90e8e03083a2812701fc04943f5810a0fd2104c05f041104de02e813687e702141f9409580fe0252265c75d0d0913063ae873089631d7438744878eba1b1a21ec75d0e49109e3b486ac860b1d5418244238eaa1a4220fc7550cf110063b2918c857f1d9415f43ff8eca1bf21fec6e30dc10fe637186c287e31c7c38843ef8e3e1bea1f5c74b0e750f963a5873287bb1d2c37c43d58e961c9a1d0c76d07410ebe3b68734875b1db439643ab8dae1c2a1d4c6d70dd50d763b3835c85831d9c16043a78ece1b9a1d2c7670d1d0e863a785cc86fb1c4c260435d8e2a1302008c64500210c5e3208010862718fc00843058c760042160c63700210afe3198010856f017c1d042b581ea017484c42b38116405a155c05520290a460738ff4814b021c0524285811a0ffa10ac0670429090604582408477022c11d423d811608f211cc08b047108fe045823e850701a41d4414180ca05020a1c065028501ee031807a813b021c04e40a3810e028a09fc065027d04f6032813c82eb02240ba425580d20eaa129c0690759094603483a6846f0df47fd423580ce3f1a000c0011b1508c60008d7e845300046be420b800235c2103c18b013d076e3508232838f01940aa908082ef1d2c3584173809e426a0b3c32304c1058e07e810908f1058686286a28277011c06c909a813f021c06d809e81ff01a41d740fb8d4e1a2a075c0e708c1037638e86d4813315fc69340738eca1a1a005c00b1c95007e834822b2141002e723800b210a060c84b808502be176c2e79067061a05cc30780dd0c260da404c817107de0fb400f914303b6373402e819701d6085c3218dff1b6a367402080cf00e503ae06e8e34803f002c0af85db0b9e419c18681730c1e03743098369003d03a603f80cf049600f404940b5802244a434e4099810a42140c18179212e419c0008d7f1aea37446b88d7304e201740cb803b01d2024c33187670cda026405a8d89083e3fac6c640e98002090c123911b1af9037611180ca803f05c41f68dcd003e0bec708401f803e2e72005c00b043a032e0008d808017002c6f340b1809a3f9a005ce471c96002c25683ea803f007c19a8bca815f017c10340ab82b2153403d40a18ce202d204cc415213900c602380d92159007e5c980af1719002e6f3800100160204050803101160a04120801f047a090c1298251032602ac0588223000202646c340b181d210ac06440998002363c2108d7b00be0262055c03101160a04120801f04a2094c11e8243014202040c98223220e43ac0008d87013202ac074842d019102ae2e785d70a7200046bd8d8f1b0a3fbc2a28d8c814300c40458281048202c421d8439015637d46f680a10912370a055c031016210e421d808b050209040558e5f1cae02842448dce8163022c1408241003e0afc2cf40ab8062022c14082412216028405580cb1ba902ae88585cf0bb60c4c875808104a60a440458281048206d411e824304a202ac07a80b1095e0ae40b840b19cfa39bc7048da706e600f420380d1012e00448d88664815746d46eb8d91080e306c6748341177d0286014801f0bb6173c9164099800235ec6c48d791ae209ec01e840701a201ce8a48096806300040188073233a0264050800b0bb6173c18983150156385c6ea8e7905f62e6430e81611ced02ae18a839d0bb6173c18980b1095a30c4055856305f6387a058c315171a2e4c25785631d0a462426d40a18002002c2e780730bae14e404c919d0bb600c418983150142385c6ea8e790e460bec5c840a1813201cc8ce85db0b9e) (ReplayFast.packedGroup 6 0x10ec14680c89bd7148c29c86ca916f075412747db8eb6181a1d7c8b700fe020c3ed81d51166093c1d78684916f15c445b4de98f6e11da0c6c0db0319379e34186089bcb16b4396860a8b3b17841874545851a1672001c0030a891db63b68f389bbf17d42f585f11acd377637d850b09de34026edcdd9199e15e466a4dd98afe15ec665471b80661c6a6ebc1b704f608126eac501005d194e2f386528c8f0dd43234dd38c5a1702297c36f08060fca21cc52f0871369e07183e100f51c6e066871b00d9042e08590508b370cac3158da68b331664063859a8df313b437d857f0df137461d28696874f105c1b683bf081a00fc0688499071e0e9c2274dcf809a0f7c03d4825835a20940d548478bd213b442386069b9b364430346418a461902329c6530c3d372e34b82049b931a5c0574755a0e602ba354d1370d521d526e3c10d08f937167d48f9d0ac63d9a6e1c4a902d9370614f835e9b1b065c6c64dbf810606f41604dbd8bba11ea6ddc72d0b51025e12580969b731d7c3054db7836e08126dac22b1f9136ce2bf85249b1f15fc19d874e878f363c1e34db19b623aa41e18f849b630ef41da8ea69af336c46bc806900ca36d403480651b663e4a6dac3bd09023c5a6d8cdb11af136ce2448f1a9b6301a403280631d5212247474da987763e7a6bccd791b520ef41dd8f9f09ae35e46d483bd09ca3e926d6c1d505d2243c2884d93818a02e46c94da99af201a46d48dad1b5f0f147c84dad80d23e4a6d4c4d709ca01a47ca4d799af236a26d5c741222d36a603480631d523ab41dc8eaa9af3135c2728d789b4f15c430d4da58a3e40a26cfc24704963a626cece871d36092474f4d9b8eb21af48144d97818a136a6c9c5b708c136461d087569b1f0fbc3b04d8d84f647da6c5c6bd05d1122e2e585c5091536262f3861e9b0f39ec1f94d85866a412a6c1c6bd05c52c3627685088b9b2c3430542af8b9a0252007cd831d51000e0078003055d360e1dd83c11f0936062b9861a8c8b0b24322467586da19d26bfc90f0a1135f636b86fa9af301a403280631d823a542418eb889af135c6bc4d7b8bde15fc2334d7980ca01a47d28f9509063c7226bc0c509ad35de0d98325035935d606280b908bd35ce7578f1d028e3c1a6b8c3591acb0ff43ba4d2780ce019416a830e985f09bc2b245458a8a02ba0c9c191032640ca605d03106b52e362ee85e10399246624b8a7291eb06dc320c27d015d036622786410e0d011e02380d900f500b600d8021004e00b4380cfcd08f51ba620a840307e60e3c374870091cf3ff4141443988720a0a46bc28f23d9234e05e80bb0b450d261bb905684ff066c13f834891a301740cc900882ab055409e484f8d1e182a423c759108b3f6428448438bd21812412c62f2009208e277850890430e2c28447fd85b2047c17a47ef8af213d42b347e386760d6a3f0c369052e16aa3e9cf8d1d620edc7cb47a5887a1d1a36bc6d70e551e363c681ca8f43021c045857303f2099a3c6c08701160ae42fdc1eb04bd0c560f582f683970c542fd8847034a072c3d245fb896a211218ac7a1062a18bc3c687d30c1a1f8c06080bf0bf61f842d183550fde161c1a08f828fa7069405f808b0fa61f1411583550f9a0d047b047d3818202243e9816509b63cdc3fe822b099a24623fec08b01123cba3e9c84f0fa608ac46b47d3817e022c1aa8f608f1b0c540d2878d0fd21f240438089117e024446f81651d9d1ec61258edc8f3b111c2d443158f621f4c3d08843018202fc1aa84d9033a022c0448f371f020d0418a879d02663c4a3e9c7a1018202fc04484d306aa1ec479b8f810682213c0b287cc8f631ec446284c911cd1ec626284cd11e91e864698823034a1e840b287b10fa51ede2e9860c8f63021c04488211d9d1e363c687fd15121edc25b87b090073f4c31047fd834a20942f681a5064a021c044818f021a04b480688028f1b12f4468878d033a12f43fe478d8f1a1ff625a87b68f1b021c0448325031e043409684b50f1a1ff47f18b0d8eb21af41534a89897e12e4451491188d22a2a487c3d50d812436164811305c9236e0438089031d234e41288d1896a208a410c091104123361a08fd691971d6435e9122916308ac2b445f98bf2409a441c7c90972237a41bc64d0b51205e4418837066a205a441c32f0682220a427c8e70682208a426c4ef0a15210e01181428ed317b43b4476d9e1205ec776476ba0461dc2328c65105fd1da617f86090ca319443b14767806601bc89d85308ecb17b4168832f20651d762658770839712e442241c98392072c2f14755810609b4804475184f6066c881474f8bde18823a6cf8b07823e7a3a5c04b00f51d063b587568e7f144439dcfdb0c0d1cd6277850e8e671a0c2b447318b561cb6326875e8e4f1a3c7e7472589da13d45f2472380661c7e20380948e3b0f141e08f2282d7064407a816a8b9b1734332471ba276024a021c043022d1c56045828b01911c4e12381bd226d1c4602c802e8e1f13fc2ff85e282c309b41528161226d1c2e08281428e130b5419482f08e0b17f43064703a0421b7237fc22b0af63daa37ec34120991bee276850a8df3149c379c3ad0e411bc60f582ee8ddf04a417846ed8c52186a375c57b0c411b9e07381b28dc7189430d46e1884e1d1236bc3f905c512ce26684b28d97)) (q (ReplayFast.packedGroup 6 0xcec19a8b96890f121c3b841018202040c2f150d5817a06ca869c2dd061543464659116a19f0cd46fb50cd80ca0d441844e039c0636224eac49d13a9432e24d8c669cef39dc23e50c98936127c49b50c78bc211da862c4b7194d430e5cd813312f142ee5d28133130542e656a84b715ad42de65184b7196142d65a684b7169542ce2778820a163343c857c4b71a6d42b62f385ed17e93bb60ea8eec96df2dc425b8b6496c72d8c25b8b6ea157092c38d50a996ea12dc5b349b18c4e1c124d3c9b1096e269a853c37504a9428e2778566a03b133480e50a18c5e15d4353509f82663c6a84ed07905dd426619d8358a12b15ec3989038a03b11ac80e4dd98af23762845c29f11cd421e24f89b4a0df12d483746d78dae142a6eac4ff1ba91406280802ea107127c4df50819c063f9a3a0c5e70e8136e66dc850aa0ff09c406b90649cab18b472a467fa24a19fc3b8507d870a11f283cc1e103e200ba6dcc3d51b711aa613686a88d3b17b434e50778c0a3f6c426507586b644ac7e8480390061d0a728c33b0af63942838cbcd0676347282fc1d520bd41be25d8ae2a05b37848168e3e9c0b3814835c4ef0ad141a682c8358a0cf1e942d650638e060b92830c4bb193d417e1648d7c81ff0e0407f502b8bd640aa82dc0bd09b1416632686de9f3b15ec7ee47db9f3a1f6a052c0a520ab014c0c7504d8af6386a823c29f0b5541161d687428d4b06e418286a5226d0296052818ea07f15ec2d45033853e192a399c7330c0d36462f484f51b22210a818c2c90bda0bf2815c4f50af23972813cd790f09408e2f385ed0bd22fba27ec4fd03c61462810cd79110a12ec445434988660d2280bc4f50af215a280ac12d08f9403626484c516e9253e24b849f129d2d768068b5c8ca715ec329500d897612d45ad500b816e06ca804c49f09362632802c4fd03993ffe0c780db03653fee25d84b5177d3fde14f83589feb12dc68c4fef935212dc4ce4fe78af636226ddcdbb20713ce623485cb1e7135c62b786e291cf35c431048378ebe111c41b44f989fa13e44734fe3899a36227eec731222d3f1e2bf85a89f3b445c3ab8fd3094e39827c6c4cd0c3d3ce681f847a95e3048c3614ae595e212dc5724f23979a12dc5e04f139a1612fc5484f09873e36ca233c44d0bde15fc26484669e0f07542f38eeda22e360e7ee87590b92360a36bc5c50dad345e68b84bb096a338a68bcd17096e33ba74fc12308f9398e7318e9e9d9f12ec6514e63897a398a74fccef097e29da74dc4bb096a337a74cc1131c2533ce74c84b7096a33ca74ccd1b0976339a280c5ff0a02178a5aecb5d096e2da274ace7f096a3a1e25d8ce89d0b2f64741c4b5179d39fe67a84b71a3931ae73f8c6b096e31e273fc4b5097631a273ecceb096e344a73dcfcd08ed39e626085249cef0e1439d4e759fb6181271ec05707351f6e3ed8e3c9ce7043423d4e719ce2298425d8a7a9ce312fc25e8cf289bf0cec71184df06b6359481b4e6d9cda12ec25e8a589cdf39bc63584bf146d39be25d84bd146539b667584bf14e539ae7358cf5097e29f2735c4bb097a298a734cd3f097633fa733ce6716ba12fc5004e67897612f44fe4a0396be12fc501474f8b0e38f4838874e8c97192c30346458676191239dc73b104538d671a8e809ccb0b245e04e63896a29aa730c5870bde187a34ec2c922de1a7272ec39f093639743044e5f875a1d5a72ec75f07ca149231dc5f70c75396e27685e91fb9396616485f70741395e27a85871bb1395616183689ca335c470d4e4d8bfe0c3a725c1d51c5738ac7e74e498586374a722d0af1545390e2f486069c83075471fc2c905c538f627a85870acd38ee6bc881a80a3014484d4e39921e0b9a71bc2bb04c138d621484e89c270cec7094e338eea415a718c5870c411dd621484350b8116d62da87749c5f07bc1304e2d9af2222a715c2c9225d38a630587590d7a0a9c17282c91725389e0b28a489b17362c304467f8bce19fa376c3230dd91c9e19787269c4b35e444d48979af2225a430cd7910c1388e19d87269bf300a40158df904813886313861a9c3f45043044e1d857609a270dc5f3067618826e6c4f50bd2373270cc335222e409432e4e17854e411488b4de78bd2379c3f74e159c1e380e70187708c770b2431d902888cb039c2324e138d7e40a23edc5e70fb61ce2707c5ef0afe187a666c57b0b0e33326c5cd8b0eb138362c390548e9b1d347564e0b8d0e40ac89147418e8218226ecc39f0a49311619a8c4499a337646684e098af641526cdcd9b1f9d381e1fc90289c0b0fac3b9862083f707ec28c4e038eb6445a6fbc57f0e9d1fde6bc87f68f5b35e43d64def8d0615aa6f6c57b119937ae1a090ff226218826f1cb810b0e2e1a06cc0d501b11bf62f986fc9b6717bc6d946e986de1ba23a8c05f0ea104de0cb813681f3034c07c4097807a025a6dfc05f1b7d19660688658896711ac25940ab81be02aa29bc0330a6d14be20a852e8ddf0c843774de1867640da298c0cd0a61175e04080851bde404c6f680831bc6450c6f091c31bee175c2e78dea8f43030c0328021018a415c03380a700150a2619387a084730a2411c4e01896a12ec45043af8ade16941d788ac9bfb01440ff42838a8e15741414dfb9be621226fcc0c720ad37d629180029be7020404186869be3) (q (ReplayFast.packedGroup 6 0x29ee13a8a7a9cf300ac1cd4dd7941e12dc5064dc9810609b41229064855b09b41564dc39ea20bec7be4dbf875219a20d9c0df03650416082813c9b1301248074d8380ba017c1804a7b9b7e372253bc0470449059e2b8816694e704a417b46d794e6170c36b4a739b06181a228c41508a128de02c81fe8cff125c33f4709825a1c224f3c5e90b0e187a3aec75d0c451f862bf88cc8fa715fc37d91411fb20cb43a287e08f4b111c1c5856f8b521e9428442b398720d045ec4299946e0a643e9856f14f6156c53c86150c3229d415982b90b4a15542ba42b386d20cb46fb877305661554539456f8fa629d414c856f14f229dc4f38a5694033f5c3dc8fdc93cf445c3ac875f0e6e19343f784051f8d15be2b8856f13ce29cc53b858714021d6488b47d38a8e1f4a500c737229241aa3e9ca790a9629ec2f3854114e6445c3ac875f0e6e193453b8a570f7715ec39d90a3080616a23dcc32d1bad1d1e20c819b20fd1d0e196820106150f1e1f28772873b111c7e34345878e18121a1c3210cdd0ace2bf84ed07aa0f9432685091b6616a41d9855f148d0a6651b839d0eb21d7c3ab8fd90c9a3f4c14c854b0c5229d42aa8a730686156c53c857f1bee1bec2d5832d052e0da419182b286870e743ac855514e6152c53a8fd9039e1bea14cca23053229cc53d83431fae15441a28a7886870a64539855114f20d0c1a2c57f0a8229d21a1ca37053229cc1ce87590d7a0d0450887431402448c2a88a79059629ec70b8343068a1d5c7e9875f0c9a1eec3dc8d890e8e16a488f8fdc8e8f1b342d48fdd08320a841229147063e42440778dc28e870c84279c1f30cdd0a6651b8a7b0bce0e743ab8fd30ebe19343ac8fd90f761ee43a18a790e8e279c7768a0106421f4c2d48d890c4216ac20c819b05320a848a386f714462334508866f2082073c82e850b0df61cfc2798a750aca19641098eda8fa71d0c53c857b14ed1d1e51b874314f20e743af8323057229dc2bd83ea8e870e743ac8fd90aba151c5238a7509da208452b439da27e29e488b8a7b0a9615542af8a7514e6291c276857f0e860a5c11185ab0e8a1d1c7ec84c10a1236cc1c2839d076e0ecc3e98eab085e3fc23a1d13f14f2445c53d854b14ea15fc2aa8a7309da18a473c89e722961d0c2d582b3228a142c190872b144628041fc91228567279c0ea824b048a2804190901105ee0da416b905d05663b723a1c7450e863f647e986fb1bee07541968a0106420da28a5d14b14f244fe2ad913ea297452c53a81cf0afe445c53d86290aaa29cc37d91410e563f6419683f90e8a16ac14b83690642288c8918a00a297152c89f51498456288a8a2c54b0c5229d41b4832d2282156c53c51419bee148437d4e79a28229cc15c8323222e29ec2a5862914ea0da42f784ed065a156c2af8a79148e37dc2bf839f1cf21dc28a0c555227f445c53d511f81ae106483243eb89de0f541f5911f0a152a9602c8aa48b2b17cc2ca44af895e3cb289ec18502ea007433c416f81ae05ba89dc05b234d44d61b283610c35238e7ab82fb1efd0cc619883588ed717c43b5912489af238c26b51319aca3db2897c4b510cd44b60988478a24f12d425e87b29c5b157423148eb85960c6a471c88b0992238a474c88b097622ea396c72d0c0d222e47488eb1af2153444548ef85960e82476c6bd05963ce41d048e9a24e38b447785eb00ce018c11282971c5a23bc03480631af2181c445875f0aba155c32688ed11d2211c2d69129870a10fc1f151279c5a23bc2f581cf1af2181c44587590aae3f6437d88e89c5b157c716512185a20cbc17e511fa0d6073c1138260a17f426c1344dd7852e0da26dec5731b7a14620e4c1c9048102d60db80b51bad1be62f786f882430ca40904097819e025a0aac0fd02a908b602e90be803f08b400f458d8a461634320511d878200e40375119809201ea378c3270de14456193861a8d1f1a3c30351138596443e0899048a21b285c885c4bf178d0a1e1438d94a0c7418c7b651099e0a3ab40a38f1aa20f131c81b45939ee63d0c77485931ead239e19a88e6a20b3e942448f92a20704e4187510185960cd462a50fd866a2cb268dc5dd08ed326619a895891e30e644784bf785f63c7a469c4cd0992346a387cbf71931170646985c084630b54387422987da1d3a105c2310452082a87cc39300593d7e7af8c2b096e30727afc4b50976306a79fc2450cb91ec67af87b11e7d43d67b28f73048e3ba2552c08d21e91ae619d833515490a06140823c845341b435c82470451196601f8658a1ef070c11f50f586ee00ba878c28509f60ddc28c50ef857a09a2876c28b0481415e1c190569ef304f41874c558d7e0b8a2d1c2930b451aae2f986aa97ef31541978bf69edb0cd41ad4f5d9d823db47bc80f91eb92ea609e83088b2b38fc2ca86aa8eeb1dd474046518bce194481c4b97972e2ea2875c335171131461978c50a1d30dd48665009892e4022872c30f170b04242f14b39967208ac5c250cd85ae0b6401748f186520e4c478445f85b6117a602c0670186433222fc2dd005d10b6216845e91e304b44784ba9980a0d045d448f18ffa0bd416b802e91c723c426288e2a1c311ac2669042a1bf3f34017811d08f1048609082f6a1bb178418550db888e3efa4bbc32f12ed436626484cd1351435e26289b2972f) (ReplayFast.packedGroup 6 0x82a289c1571b1107160e285129d6b03347f84167857a059a019c033227d06ce0ac81b29bbf180c6ef45238ae2148a37ac2dd21c91a7e2f58e5c8a6b17c480e4523864643ba27cc4fb09f10aa665b84c91955024e06d866a807b0f3c2de4031848e024a002c031000a3ba2018c1b70c82424c32a803d1f663ab407482231ee500160db864120f61adc13e81cf040200147b9822501ae169c1548030800b148c47a90930caa14d40028fb31d6914d629188f50d3e1bd429a8eb584463ab2146c28d0475163e13e858e8b3b174c2ce400f801e3adc1de83b9076a3ad2007c00f1f21474e31384e8a3a304ac08e8dd4a14b0dd485251ab9eda44ac8d551cf8ae23f828e6c32f1dd9461e09991869ddb0b442fc416382c604f20e3ceed038e11e28e5c39108ed1cc63988606a39315fc7eb51c784260c228e2c57f0bde200a84fc49f213d47062768820a35346a47e84e2f8ae60c8c15c8e2ea2ef0c8c3169176a28b163423084e89adf17a46b788469afb11347df4d6f870a390c3ac88ed0ead35b60ea8d7c921f142c48782e69ad334dc0b28a929ac735b46b185871ad135b62bd857f1abd359e6b38d6f0af235b2074c6970dee4514074458f884a148c2c751bf89ea161c29351bd89da383c1e38db2a37718bc3534803900616a22b7c57f0add46e681e8ac885cf0b2c17351b7844a0a3c10a51b58c5246d253dc1bd14f546d619091b385de175430651b185a245ba8afc4ed0ede1dc47ec84c122bd36fe01f838f1b7e025253ec1d51fb21af453e850aa35f017402d8150a35b40e48d4d1a90ec546ae2509038a3530ff47b651a7919640e28d2c7b7205d468e19a9124a343336c24b8cc0a33f262c25b8988a1d345f4281901f003204c26cfc06921d136760478d9f1b390e061c08250a33b02ec0d540a381b6028a8cdc57b20d54666197834118cd465e05b81b0a32b08ac80b4869825211e42f0847108e621a2280c2d5046214028c9c69903f245ca8c7c38104a9352e4698d4aa31b111c6f24e1d8ae207b470e518b865e456a8c4c32106860154820412585aa049417951878c16053c3278760a30b151c69646c7864e1b1a834d0690b55460e19381eb0cdd46062238cdca2ff299425f8cdca2fb00ac00d81309e07185430c8368828f3c6478181471d5545ee2648d14a21334642648d369de712d425c82989d1f0c3423c4e8da2123a34779814d1d1d3a360a581491d1945e680184d8861b174c2f0830c8a570e7c2955177857a0da2324c07f04da091c324456f89da15ba8bac2c9221d44468888350a2e715cc28c5037872611da4bbc2ff090240da07dd14921fe08cc07d816c8ca30d041688133093e19422efc22b229117462ef85d1061525b620c819b0801256e4ad897706760d044b640718642410201cc039078201c2154c24305513ece1dd8070805b0dd40164b85803601ea1fac41506de0fd2083c10717093af62d382a88e2316cc388407181aa01c275bcebd1d6e0eec7d94ebd87660edc75e51638972337a646ca8509723492626c5710576458a622ce431cbe45ca600cc4519192ffe6008c4d065e2fba5cbcbe9191e0cbc6234b9197222e841a08bfe97230cec19a8b8e954f300419d833517211ae635c8aa7156e0d0456946b98d722ad41978ac692ef256c4bb898692b7256c4b5470f972e1c3a8b9c4ed0a5124ee49c84b5127543ae1bf8476a04b26ac25b899e993303b41164277810609da349c0ad0d251d9e066876688a3100c228445381aa0f14229919100dd256e64c895a9d9b2c8c55681d517b1038e071911891930cec8754873998212ec6544869a0f20bca3ebcbad097e282a3d5c7ab0fad20ee7e790251f911eae3d5887310d2219441d88c584560234043808b0112024476f8ecd07da059442948af915e12dc46448a9918a22a425a88a2918b12dc25d88c4a2db178423c4de181ae058246dc329025a236a3dfc8c909721efa3f1c7e31bc109de13b822c9def09241238ef69dfb051c77e50638596418a8b5c0bf03960d328b4c62d0d4d459e05f8350922708ac3d84027804e00541cd468186461a023f2c7e5122608ac42b412183d60482371c5710dc545962f58c2b9cea208a511ca23185612f45104a23897212d451141fb8ae60e640fd5163864e07ac1304111859e0444172516181be1d2a8afc6fb0a4e073c10082249fb7084c2b042e39fb61bea0dfc1b7037e0b8a8aec5ed0a3e38fa53ec5c905c50f261e4850885330a6453e511d81aa44728adc5ed0d1d43661598d3ea1af436486b89bea2b30b2c115831e8e6713d42bc8732a2af13bc30387590eae1cec8aac38511d9454e0ea86d68c870064321515181a64582739ce7305cd453e06f81ac850f10ec1435067a0ce144289dc03322753a4602d8e90a29b0b341724e9180ba0184748514b80ae11da8a4c34105a20c622b4c57b0ad1451e0b0906aa28b12fc04b50dd85e2184c2f149dda2822772649c5d321b930066498c0106822e8a6fac4251be944fe06680709acb10ac12945cb8b96123a3f1cd650fc5163607384e886db10941b683b50b19447e212858c8e5b1cb42d65091805204c2049c0330125279625b89e4a0ff11e4239813ca0cb091c13682a4a01f459c1524647879e191a7f8c03300dd3bb608481429cf3005c73c431b85a20c6a289c513146d05860dc824502c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c1f183850e7e22ac25f87bc8f13122441e800306a601a4033806311160f8c1c285570aba153411281cf0a921bbc3e084a10f2a1e3c3c98789089215bc3cd47c18c0a1d647ec8511097622aa2a4c5e51a4e152234ac7bd0df61f022a4c5ed0bd215344154489907a000c244806900c60f8c1c285570a9a15244024489907a000c244806700ca018c34a8309044a157419685570a9a073c36b88fb1202472447b469580d2018c1f183850aae153434a4489907a000c2ab806300d215342ae83e3070a17b430387591fb212244118b0d1211122647d848911ed216640984d6907b030c00148299cb21fde086846908f1030e06280c300ce019403182250aba155c2a681cf123623fc48586fb0e423f4c4148833124216843fb8df69053019c03288288fa715742ab854d0fa623fa414c309065a450449047d392161f4c48d47f78afe2fdc37c47d386a60c84474806700c608940e783530c5e1f4c4904003a042000c44b878586a6069c3c283a300ce018c6bc87f7044a226c41e81cf234d1e161a9862f01860c84038835506d1000e44b902106a6000c0d383a38936127c3c24003a04220a40e7806900ce018c00e80131af221144098131074607cc82e888d1ee63e4c7568f9f1eae3b8472d826f082e000a422c1a506a520a6033806304491ece8b682f085eb1ecc17a47f1825a1fc240fc12d22da19c240ad16d05e91df63be84b9113d145640983530c5e1e8400e80130d860e5409886a708ee178428a901087470d4c033806305720e8a409c1a706a5202e2bc90468fe319c43d9c5e108f51eb62b98fe08913146c06280c3120216842bf84888f4f127c8c34463818a02e4231448980d20194701848908fe120479347318bd215e4398477d897e12dc3d94765870a3a7a396c32b0ae6388238fc06900c6211c894872c874707ac11243538eca0e8c3cd8353180a1df21d1c3a30172478c09181b08d2b20a4423882a8a93211c40543a38746478c094881306a630143f843a38f4e17ac03287ad033e478c086806900ce205418483a30d2a1524882469580d2019478b8f1b08fe3c721d1c5eb00d2018c1d183e3070a0e5426786070b920b243ac8845105115262a4869500ce1d940348063090612047548f511f2a0e8c7c880d51b191a5603480650d2a1c7c78a48158a920cb4347479f8f3e12fc40f47a7a3c62184094880f021a152460289211c2620ca3b2c86d10c2152403280630eca203c4908e8d021a418c42c43538a92030c17c833b06a61e9a3b2c0c300ce019440a82f906a61d9441ac8e31e351d96061881505f20d4c031854900ce1d940a58ea505f63a7240ac06500c63a34086854910da30143f8883520c6205242ec06500c63a323b2c0650eca3c5419d885c90db051405c806500c606ac0968e8c903711ec2f082f08f5b1524430881b112e1eb4813806500ce0c2419690748f5b478c6bc81230f5a12fc442481b9af2206c061834d1af215243d3833b1135219e3d3806900ce370c17d886389063d5a3d3c0650f4e3c542418f7e90c330142ad855510c2157c2a4806310c617cc6bc8895111a219c70d87730c9a16ac14b854b22be223a433c57b11211e9e034806700ca1e9a431c55f1c4921862af8e3a8de713b41cf85090de636ca3d3cdc31e411e062b891148a93152443f448980d201942444549a25e152443a85a5018a030c03480650f021e9c28d857f0b4212267dd84891e551e9e436854d10c11e062a488750f4e21ec2f386090eae3f4c4308e0f0f011e9e2af88608f03153443645498a921e9c25f88628a9321d44308d970a9221ec24f819f0f011526313854909d221b421f8d7b099a219a43ad1e710e944be897888aa3cf1574430505580ae41528f1c06300ca0572377c12922da1bba70fc4bb1811054e70f80d302a540362be84430b51159e2bc85670b512da680691e316d13b868f38ee701ae3b828f3c0cf01a23dc276ac07f010a3b5276fc43320ad09de07682768707020c03f80851dbd08c61c182308e3f120c7be417b807605ec38f4277832e09da721c5e90af2390c3998e5b0e621d7c0b0864d01ae16a28f2cfd90e6e208c20487ee8e6717a43994299897612fc14c4d599a7a13246ac44238082108a119c1bd04ea08ca77ecefd1d490c56193831494f329e452f84bd19e137c60458df09beb03346fa4bdb97620e7c5ed51e3899a2de28f0c4cd1a7d159e2018566a02f232c3024fd59f9e3f5470d468390861a0c80b4a49993e12fc52451df819e076a77bcef71d89359e8048cbf0932265a002cfa71e863e7c7c980051ead358e6b18d66a3bb1784238847320f219c28edc5b51bed476623f84811e41475e25b8a6e87030e0429c51d58a9639c289fc4bd227d46fe4648c18a3030cd4877513f896a12ec52a512b8976296a892c08704bd413e30b842b209d43be1ad912b222d28d60118130945f30dc25c8a2e946743bc51a84b7146543be25c84bf18d143965eb84b91435424e0ef81ed005d423e25c8c828b1b16340d5469586b61b6c36e86bd0eb61a52622c5e9188929e625d84bf14f14196197831a972f086c8a1825e97232e445cb48eb866a23aa80ec5d50bb617840e44ff186824492469c8d31a71049e22691808237046c093802e9d6f17bc8df471384de1c4a6c4c0cf20c905be20d816e87eb100c1fa420ba11e) (ReplayFast.packedGroup 6 0x1bd47bc412583e204923cacca3097e29323b5cecf19791d2648883a08e7f37842d44165818a21b406281650f410c6e0e7867082cb069407dc0c50f4203144368165018a2d5c07d862b19b6319460b834f17760b4466383411c8e473c3cd8c5482cb031443680c502c909d63a481ac818b031413a4319893e25ba13ac27506320c6c39f8a1d10f6069c32889288e7f09d447845598642395218dc2750fad0c6613a88f1112e43bc434427584ea0c9407d8559063246847e1831b0e7e048c3e0473f894212d44c5431b981a32e418d8b4f112a151c65d431b8dde1cfa18cc87320721d5c7e987e70fa60d043b58319220e1e541a090390eb21b345a691a71c9619740e7831b15ad1e561a090390eae3f4c88387590bce32c4277879523610c6681c85e70eb232f427791b10f2a0c645a7479588d204b423d838518551dae1a090390eae3f4c65c910719591cfe328898c8ab3069413a431b844e059a13ac89704ea0c6c2ac8dab0cff1334154459591b61e3a2acc2750ab203ec44b831b069e067c2ca865112f11656315867f235a1e6472391cf107a194449b81d50b2a1204816467f8ca2263a2acc89704ea0c6c2ac867f181915665fc819f12de127c711431b9832319c18d91a10e4d0c6e60c819f1332127c39343198d7a1b34720912322922b640e782270ae20cac71b4275912e03ec5de8bb304ea19fc5d84275869e225c0cf87991c8e166c44641bd82661daa07dc0fb196a03ec8624165825a22643ca40fb837a1cfc43a82750fae23c41a088ab0eb21b3418d8165068222ac3ac86cd06361af416880fb097205f41728b4c84eb33245d98b51068222ec2ac41bd82f21cfc13a83190e021e7c44d881301f70d0416885ed115623346d587590eae16143668fd30d8a452487f82ff05fa065407a81bd01f5226e65484b7196d1e7e0d287e68e0306943804319834a1f4a13ac1790e7e225c3cf88ab0eb21d5c3668fd30d8a238c44d85ed05a20c6c18c82ff05fa09d40c880f5037a23a407d915b18c503ee6d5831b0bda1bac2548b4d1e0e03ea471c8971712456c5fc473f91c61e6439f88f7068223c247bc8f111ee0b442f691170eae3f4c362897691ef17b430287410eb21b3418d84a9018a2912478ca53097232da0b2ca4f02ca32ca474d15b18cd238e3cc87d6919708ac8cd473f90ea2e242f68c0f025a207c23e81cf0e7d232628e90309177389c65648ab8c0e445c2f68bbc913f0a7c84c489b977a2eec8778b9a912f225c5cd889723322fe244bd1bf065e23245de4885818a221244ac4ed1add2246115906a911b2c745548b89111a0754465488f8912097a39fc3850e7d22365dd8fd112b9222e1d18478910b291425b8a42891b11ac254848c90ff08ac33d487b948e12ec52141f7864e11ec17a847308e207dc0f2802e90eb287425f8c0890db329c25f8a5090d328c4433c4bf18ad218605e81aa90bb11e4239818e90b3216442e840708063b8a42ecf87081a3b9242ccee71f32102c7c4418fa0a2063a3e0c47908fa11cc23890510f8121162b38822907b2d5c24f8948906f331c24f898e9067329c25b8cb49057328425b8cae902732cc25b8ca4901f0e14402cf390d39041e0838c9e8fcf2ec425d8bac8fa7387c60647c798ae12ec62d47c1a0aa0e6a3dec497169d1e8665384bb197d05765a784bb1695050e0a1815c8f371e6c5ab479f981e331c62e918b176504160828ffe870317742f083808f37075456f479991b604b43cac78f08f11c068308cb88007000c3804793800637c23c7c00323b91e2600190928237000c08d4785800647423bec00310d11dee00191928eef000c6ea450180061402388c0030e211cbe0018aa48d33000c34c471f800639ea143c003050d1c5600190de8e27000c8664695800623c222fc00308bd19e600190788a93000c6d045158006365226bc0030e291226001867888c7000c7f240c98006032222dc00308b500be001802e8747000c7e643538e6e1cba188c32f06b50636029818c820f12dc65640c5897e12e464d40c38e8a411a05cc003213901a66e09059208d019e1888712804320dc302401d81fa04f2009c1070279000e0108353000646d426b80670ba6004c00e881306a606948964067800640ec1a940218006157c1a980030c5218342e984770a2e0084009839a80c713d46ec400380060d4c0d284d68007004c00e885900c604c442e806710b2018c0018353057201a43bb40918b3a11e2034c77b09ae409c28a91530f1d019e009801d10b2018c09880b900060d4c15c809d0f321f9c3e3880f0226019c762406386a6000c031821f0685019613e8df480c7216400983530172000c15c809d00ca018c3cc87e70f8e20cc0998ec700cf024445d406390b20d4c00182c3052e17ac03183a3093e1e5424b888b0a2a1e3c38f854d0f25018e3cf800306a6019478d836310cd000e031800300ce1574422846280cf0d4c031832500061e846c9406380c6030c44b406380c6000c00e801300ce04c426b878507b611f2033c003018a02e44098e2d1ae9018e001806906a60c8431784e50f4216dc062914500d20d4c0d2806300ce08940e781f30fa615342a486950c0d01a6001888b1aea0f6c80a912680071e24244883d0006019c0318557044a15240e780688d2b1d647ec877d0d2901a61a981a500d2)) (q (ReplayFast.packedGroup 6 0x45921c6c4bf12be46a45c54381a11e29021a8c62b08b20a8627480c590c2136a044c547018a1bbc04482a10189022606286ef018a02243be808b10f220c442b87e522d60cbc7b040c5818a0d44149c2d50bfe084c149830e86a30314126c2d50bfe084c185830f222204f427f86f482c3213c64540c586a2022485680c50c0a1d643668161049a0434096838117661e9c455424d849a1a820b0c78d1b2a058425e9035070328ac5468a1913de177c54940c58c06126c2a680c486a3022485686030c0e1d647ec854d02ca126c582835111b604b43c7847b070a208c1c08bf086a342b430387590d9a32e41a88ba7172a46b45fa43819ad60acc6274351980a2fda0b0caff1a862f7c6a485df187d022604481610dde0a8616a85ff04260c2c18782a10d4644e40ab8224854317fc10982d50616459c16a85ff04260c2c888883d024a140433c877706fe1b2429c41618112153416a85ff04260c3c0b08293864223fa0b0c2d50bfe084c185830f222244e412e8351018e0a4c0b088ff07020bb423c417f909e323a0b0c6a322320892044c54d0c0605940bf86ef0542126c0b0834f02521df4044808711b6214c40b876d0f890a86377849b069e04a43be8089010e236c3e6885f102e1db20bfc54d0a360a8430181650bd6126c30287590d9a05fc1c683210c5e069423784df091a443226fca29097e308a246c34121fe1d042548651135911be70487b921290e362f586050ec60ff40b088cb0bd618143b183fd0566300c6288ac2856718143ab870d0eb21b3439390ff2176123463f417f8bd6126c159817f17e62fa4615838b179505fe0bf81a51e2505fe19086050eb21b34213817f20ee073c808824d8bb642820bfc62f13922c24623813305a208ac3b4831f065a06941b48a85052e05fc12642b38bd618143b183fd14a20acc55a8dc117550ace302876307fa1d5c36287590e6e2b4c4ef8c2b20ee13bc342838d1b82261c43e846f180d0a862a690090542137c1ab878d1b2a11e409682b289bf17ac302876307fa1d5c7e9816109be2f744b38ba523562e4a26fc4df190e3fc460144df8e4e137c6288abe85430a843c68d9508f204b473542a18bd6181452882a117e6277e64b876307fa1d5c3628c5115a50a8683b81cf103e37620b0d0390eb21cdc2f38e090af642545c886b920d60a8483b829f04560582465cb931baa2ac239fc0b703550ace7318a23056639ac81c873f0eb2277c39b88ca85673a142f68fcf0eae27b47e982b31509227e7358a111cde349c44f44ff805213fa237c2d1236211bc6ab4dd99cde288c3938a10955b223433c82f693bf277c25e8aac9bab2e946d0c29f22652b4e5698ac7239a2512628c29f06b242646284d97866a382239fc5ed0c0a1d7c32687590e6e41dc2778e090af642542b483410e7d172e09985cb0bf1365619085e108e602e623880b893db288c6f68e62913f365425f8a1713da28f444f8a909b2b31c46858aeb113e2f1a6c9cd8d14d612dc52e4d8d897212fc6714d7b872e35e61c8888d111513fe01184fe9aeb22a423b847d08e222326b7c141213d121e24386ea936b3a6c73e479b8f3626d269fc10f1aad34ee24b9086856712f469d8d3f05661baa61cca25097a30e26b4c9c312fe41344e44d578d8a04cc2fc8301036e09ec0578697058213dc23683a09a4f15ec7ea4c1796c62d148268b8283fb04b43f8847b03fa305a4c2d09f130933de2c38fd499b7378c5b14cb994322a344f78a3f1b6a28aa43dc87b196b12fc8b14a57896a295a56bcad716bd32c678a814b1d49327e64f871498cb0e8c6328131005e0e440014c6598ca11e264fc3910e3d31968e5811a924313244904b8f971e0fe43b186090bda17a45f14b8fa24638fc5c74bff8656026c70e41df8032077c85f4aa7954e2ffa62dc4cd22f529465288be898ab0e5c1c8871298a7048c8178b4f88e6050a580caef09762c02508cb4f141a12ec5084a45896e12ec68a4931948a24c2626ca15097e2f12621c55101890146028826084cb036c1324c1783d20e8a606d1491d29118e09690f9103e11e423984629813180c0624a5f9812297c25b8a6c981312fc25c8ce4980b12fc7118d0e97ef31cc25f8a3e960b354c5f38b051886293c6454bc99ad2314a5d9cbc9097e28625d8c39305ae22323c0c781189a470c0054b7993fa12dc4ff4b57897e12e45df4b4f897a12fc5e04adf978612dc5e74a5994b224ba56bc4b716d52a964ae8c3894eb17b48ba8a59897e267a529ca13097e2f0a528cc8f1aae2c246238a4f845620ea523c3930e29291625f89a091f70e8c47d4937897212fc6704929925224da028c05104c906c605e81b0948740e43b183fd0eb21b3419a91a71e7e44ca4c5ca7f097e33da4bbc4b71a5925be7e98e3092bb12ec60f4949841a1c5249bca75097e33b2494c4bd225524868f08d12923705541844911892e32f2485c8ff061d24265b384bb16f12406024847a91ff0b5409e80fd05e113fe2ee84ff08f22236097888c91f7046c23c48f7a29611e2478c47908ee45f471e48e9892e420a471c1a9019122ee2668d84915712e44d7489982aa11e2446c11f005d21ee53384b714b114062ff8213107a04942804873947221b625c8c7a907b0b748814703a2461c0c89947e7896e33fa3cfc12b0e291e6e25d899e8deb) (ReplayFast.packedGroup 6 0xe1485984ef17f646c4234847b066f04343d34245981209148c58e23188d09162f586050eb21d84327876307fa0ac425f87371fb221341c384b90e4e25c4342884f06be46bc19c8337048a1ae2158c5eb056228c451c8a3b09de0bd672e858714810ac62f586050eb20ac460486050eb23f6417a892f216624aa17ac6050eae1c3436287591fb20bd48e0848a85eb13d426e839f02661a7c2e58491091e161c2c48339094a134438b837c85633f645258a7f2166296a122c29d048a19ec83584211b0d08be11783e500c508be30287590d9a32e20a9c0af0bd618143ac8fd902a6318464885651911054e2f586050eb23f640a985eb0c0a1d5c3868603231605946248c41108e0e7c09987a7070a123c086846908f5054e4e589930562270a0a8cd5d053e2c2a06ec0dd0aa2054c05785eb0c0a1d647ec860302ca054411782f50d9212fc1d2895912c622544b243a58bd6444c5c542f593ea28545098895141108be5b18a1712ce444c5c941518c0603740b28153015e17ac30287570d8a08bc17a8151039e41dc5c78b35168647344a8415182a20e9435089750e4e25fa0a8c605097e0aec3b0864f0ebe0f942fa84f50c920804112806b008e097c1138b3f1076251c42782fb02a119261cf85288beb2d148c58b3685eb0bd4350848b925e28e48e68a2485eb27e449291cd13ed08be30287570d8a1d6435e8fd916c619dc6cd85f50eee0ac20a9c0dd035e053e2b881eb05760c9c134862b0d5a0d3c0058781045d037617a864903de02bc2f586050ec2193c3ab870d0ebe0f9434886d5189a13d434a8bb9174e2c9c50c8969105e0e7c72e884f2226443c089848b0b1209fc2c5814f02a6037446846d58c0a1d6435e86d50e621d5448688aa8eab28fc7118a928e632d1c7118b868dab07bc30287571fa61d7c1f286950d96305c7158d9b0ad224c234ac4f50e6615e439882270a4e0a5c12f820114ed1a462f586050ebe0f945b18691176e285c5f58bf112ce0e7c8878bf30b9236ca348cd9b021a17d46de83850d221a544e983a515191a563af83dd21b61e52348c9a3074a297217ac64903de0a2419382e107260e6438982ee85c30c9c3fe82e1025e0bd233bca81138624345b146498c0602bc2b045f5950e044c4e545079c560e1428388048b9b43ac12a45c59912462c6204565a38231c2158d1c1134505ee068817a8063033401841fd8562236c0fe446391b6118a221c6290d0102d60408ed480bf017c05a40cf819e19221d2c5ed22e90c5e24d916485c30a243bd40638bea018a057c54d015d058630587570d8a454c3aa8ad0823324d46da8946815f151c2a0860302ca02bc0b0811905c20c5c5f385eb178600842bd8be8862f02bc0b0811905c2182c3ab851b0bda38ac221831710d615a44bf43178a360c5c3ab8fd30eb2109c2b283a50ad3010436282c91b0634fa2b2c6d511f90c5e18b893c8887090c71582e10c1617b43ab8fd3062e0e966b489c4862f01043ab86c50592360c3ac8737021e04cc6ab830100121a4447a8dd103b90b8630587590d7a3f643ab84ef104621341c282e11e7217ac1d0411982c2180c0b280af0c161d8c1fe87610c9e1d7c32687590d7a366c2e6914d05ca17242e2811917ce2e844b1900d02a60c5c6e08aae862f209c5d0860b0eb21cdc1218be91c1242542b4833d0d51046630587590b9a366c7ec90b3171503c608687570e1a1d6439b8fd902f213bc411884d0d0a0e1c1c2804508f611a41d081bb01e2046433b82bf00ba018424741618c060594057816101121a520b0c60b0eb23f6405790b301120acc057c5410c0605940448b630c161d8c1fe87570d8a1d7c32687590d7a146c3c78161191223e45f289c31aa617ac1648e2b0266406c08a85f906020cdc19c81bf015e159434b8443074a3f2c0ee41618112058430181650f1e2d8c30587570d8a1d647ec851b22a61b5c0ec81d305c20e1c18b880f0eab250455891cd15850c5e30587570d8a17ac85d8983174a21c443787690602043c18b827b0ea9203e08687c186561f021c3c38709e214223f2c4b71a651ee625b89ac8f1f2d8c30587590d7a3f646cd82e517ca17244108bc682c315340b0476d888e3f2a364cb2521662c7a350c60b0eb21af47ec84ef101e208a280c9f9140a349c503417fa0fa208a0b0c5470d42140435085410c0603ec3648b9102fe38240b04501811214043b64777822628f48e68a288a03182c3ab870d0a011a8604485410c0603ec3508b628edb38a45b14741870a1232364c4ef0c161d647ec86bd2166208c1c28f390d3a2d5c50646a18bd618143ac8fd9140619e685986788d2b2dfc5928b7d1a4e2d0a280c501022612e44d6467993fa17ee25c8b5a85672d9459f8b1f1a4e2d9a158c8db0d29084610882b10449022604482b30a730c9c0f58a728a032a444998a170a6a29aa27fc9a3097e24ca159c0890566153404fc2b9062a07ac40f812f0a02027c5cb42b38112460c18a812f03d6207c2a0854d0c06151c0b284ff0a020a5c24d82b28a031bc40f58225008e01ec2fd80bb203913fe044831503d6081c5cb448d9a2e208c4da43819b1a2972159c5eb0c0a0e343b183fd06be0e045fb90950566300a044c541011111be2f0847308e219e417944599af611da1c6ca5321ca116425f838d1739116650b8a0d0716))) (q (q (ReplayFast.packedGroup 6 0x18143ac86bd1fb2208c2838d6f124a12fc4a5415183d60c9c09a8a59066e205209ac5eb0c0a1d647ec8823070a13d423b847d08d204348d887a7023325cc25c892681e3171406e84ed0bd618143ac8847070a11dc23491b109bd037605785eb0c0a1d5c362848b131618143ac8fd910460e1423e810d0f4e24c2056c0af0bd618143af864d07ca02b406e8b9b176a2edc60480f11552202c2a88bb881e307bc2a886951771037605680af0bd618143af83e502c20464078815101ba018c2a88ba681bb02bc0568161023203c40a88551015a046407884f5015e17ac302875f07ca03740b08151026a0e7c294869f0b1607f43ac86bd037e081434d86d320e616240318ab3105e080c0a941fd80c6154459341358bd607bc2a88695106207f409a4203a14e3e4a0a9c69f073e18143ab870d0eb21af479c88ed2086123c468827f053a192a0a8c5eb0c0a1d647ec815103fa054c1c641fda14e05c20a9c4f50eae1c343af83e50eb21af479c916f11de0b341cf869f208614a42c582050d361b4c13f884e82a33f6436440f1823202b406e85eb0c0a1d7c32683dd174a03c40a88ab102a615445f84153a08e15fc5f94151905a04d42a8838517e2436c5e340f18bd603c43024119815a02bc2f586050eb23f6408c8beb0bd618143af864d0aa22fb45e2879d0af62fba09ac57303de45cc6de84fd09f61e7a08ccbeb17c642cc5e240f18eb23f641228be4815b037405785eb0c0a1d6439b80ad01e21e6408c8b3d18c22b2462f86a118ba1544631919517f1046605780dd015a03c43cc85eb0c0a046409a8c090aa213d43af864d0eb21af43ab84211532202c5aa41358bd618143ab86c513262d8c099822e82330ce466540f181ba02bc2f586050eae04d4078855102c205440a984f5015e17ac30287570eb21af434f84210ebe0f940318cda81e305840a8815309ea02b406e85eb0c0a1d5c36287590d7a03c42108951239a2cd2078c6050eb21b3435080f10f4e04620b0c79901b9054e0a880ad01ba02bc2f5879902c2154436586050ebe19343ab81fd02a6273449f8fcb088e26820fec75f0c9a2e0454f8fcb088e2d820b0c6050eae1b143ac86cd02c21a8408c91cd166d058636589c102a62dea0a8c0ad01ba02bc2f586050c061e645b18d9b02c204340a881fd0aa21d5c36289c3239a31020fec56121f209540b8c39f1f2505466a6855102a235748c68d00815b037405785eb0c0a1d5c362875f07ca0cac05681fd18c2317c861897909ea1e6459e82c91cb20c04236820305ea15c415d855102e2317488f83ea85eb302463181ef0d2907f605680dd015e17ac30287570c060bd462187570d8a1d7c1f285eb181207bc0fe83390d2a26545aa81330d56336219cc6cb16a60f344c842f58d8a264c099879916c608be3558cd4815b037405785eb0c0a1d5c0568135826a1e6411784f5073e39740b88587130d08be2f586050eae1b2c5a28153130104d62f586050eae1c3485d8c91073e123c2358c7e815b037405785eb0c0a1d5c0568799026a08bc27a82f5073e1a7c2c3895702e31c343628133091e172c235817085eb1d6435e84210ead08be2a8822f0bd61b2c30283cd1c462e0a09ac5eb0c0a1d643af83e50eae037405687990d7a04d427a833905ea10864149028867304d405685eb09ea090c30287570e1a1b143af83e5073e04cc8e6848f0a52172c248846b04060ce425284f50d3e162c2c485870ebe0f743ac87370976134438c8907226e15b420284091f7d04d605780ad026a273469389d0826b02bc36585eb0c0a03740568799079a2e0409a8b60879b1d6435e87571c7e15a481441358bd618143ac8fd921660cac3af864d1a4e111c2d682971aa207bc2b98134815b037419580af0bd618143ac86bd015a15c415d879916c638fc0e7813584c209a411a8a76815b03740bc80af0bd618143ab86c50ebe19341ee87590d7a10845b18e3f205201042b2839f0b2a04cc09a81171346274c05684470cb616b48a883cc8b2b1d5c38687590d7a123c79c90a702823c5a2b2c9cb02661aac6b044218eae1b143af83dd015e165409681eb08f607f41c28421108e33e486d8d52884310844e543a5968a018c5a342f580c62552117c9530d4227020a9ce2b0ad2366a06ec0af02a6037411785eb0c0a1d7c1f2910b097e2eb45e280630aa22eca117c0dd015e285450b8a0b09ea1a7c2c38a1a81bb0e940a980dd015e17ac302822f05ea219c05785eb0aa218143af83e5097e2fdc0318c6e85eb1d7c32684bf0aa20bd42b28ad5101632922b2c4bf0ebe0f9439382f5094b018c612422f874a03742f586050eb21b341178a3113c236d450e43a58aca0e942528c608acb0e9452642f58ec60ff46818dc115d108be1d280af0bd608bc51d84f505e908be06e8153074a02bc2f586050aca1544302822f0ebd15963ac86cd13d636d451343a5815e17ac30287570e1a1b1424583a5130642ec1cf85cb0922123c2e38e5d0c3a325a1d2c0af0bd618143ab83a5094b17ac302876307fa12fc1888c228917272c6488421a39a31221d2c70d0d8a28f44998a87073e172c19d8a9082a7054c0d742b194ae29520a9c15305610e365d090b317390ac61c68c08848b47045e3415381ba02bc0a98c09048a0ac443685eb0c0a1d647ec90b312f618143ac8fd91046) (ReplayFast.packedGroup 6 0x1ec09782f686fb15ec4014353892a12744de432f865e3aac1dc8ea8865f0ef46d742e18dde18a4170860c86270c4c19742f1911a0bc2180c3011f1504d609a893d138225d41a9919486e3333466c4339888a343219bc45d1f3d0cbe6a484cd22110c4e26291088623031c1aa43019d5a0edc7c942e18b9e0b8217fd0c720210bd66688cd485c318a430685d3236a11dc3538517013e15d2166c49f09361e1a158ce5f0c0d07e644285eb056209e40fc8e570972298a15dca4519c212d467642b1896e12fc5388e5714d109e649b8a5a848b0914133c2b1097a12e466e41f999d2326c72b8ce083bb13d42c38e6108fe14920c0c181097e27920c0c9e309722b8a0a9c153097e07720a9cc1b0972287a09ac9c500c6270208bc37d07fe0fca02ec1cf049d0046008805d022e067c0574121839e1b5a08bc01102c104461a08df6802300446c981110022345a020c08b010e099a008c04100ba0044090819f022e04a41704121822e0104008805d0252118c09a4117808200442f6805d022e04a473b82f4822f17b409481f91cee0b32079c685214619ec13c86a4808300440a9805d008217b4094847d070a1cec17a8181033e1c9c07984bf0972306a079c1dd143e293c4f1404180ba17b430380110082118c09481810ec60ff42a8889f14f101060a9801100ba04a402080f30a7230e4527875315f903ce2f686070eb213bc615838508f6288c23491b0808317b40a9801100820aec02e81210021010661580f320ed004602081170022017417f819f05650bfe24d87bd15e2399a020c011022e01042f686070eb21af4814810d05c31b0c14ec49b110904d612286c30269091625f84b70976299209ac49b092e3272020c15300ba067c2f686070eb21af4814915d00820b243ab86c50d9a40bc2348f5f1b9a45bc8328fc9224213dc0778a7a822f017408b8135033e091414e42b385c22de214ec501097e0aca122c551002104d65ae8117802214142f681530c0e1d8c1fe805d028a04d40cf855114be045c25f84b90622306a08bcd27022e298c0eec4b7144104d60a981dd026a29e46938e6a826b07740a980110a7604d20eec01102a601740a2850502f23d7c08bd15d0bda181c3ac86bd2052010416487570d8a1b34527832f20ca20ec17f80f503720774349811680230174122829d033e21ec02e8245053a067c2f686070eb23f643ab8145002209fc168830085c312fc2fd429d828a0b840fcc5ed03f10916122829d00ba0bd60cf887a848b017412285ed02a6181c3ac86bd09de30ac17a838508fa048c52f8d2721510a7614e89b4860327dc25c8b30848b0174122830110f60514008855d093642d2180c87b0bda181c3ac8fd90d42157433c90b485eb40a43fb869c85c30b340088e66859b246425f849719d509162f6824485772a945278ae6853b1a845ae424580ba067c0fcc6070eb23f643a08e9e82a7054c0fc829d04890a262bd879c848b054c0fc8557051215042f686070eb21d7c43483e5074a0b2424d82bb097e091463784691b210aee51f806314750a7602e812903021eac3be42898aa207e2122c6bd08f2091408684bf205227e2122c479021a40a459f41f983f2054c02e812908fa17b41224285969e11e20fcc15303f109fe27787490a1107e62f681f9021a11f4122c3850e7621ca0fcc5ed0c0e1d6435e902913f212e45a04181851207e417086c721f20e64389415398d604460cf805c81e7073c1c287f080bb01740c087b9134501760c0805d12be12dc4b0405d8302054c07981810bda017430387590d7a0444117c49b233d044623186c3021a40a40fe40f38302054c0c0805d0f3240940fe80118bda181c3ac86bd2052457402087570d8a0b246c1873709de1a1439d81d301e645bc08884bf06e200441d4849b071d080e24d898881e7010430387590e6e13bc342873b03a645bc07983710626010a0fec94d096e252a0ddc971096e25ca0c0c49f00b905f608684ce823b04ac08e869882c33fec79141518af642547048fe70e8e16a209ace6b19ee24a206ec44d19d502b6545882280bb02b42ab80dd026a01745f991ad172502be5ab8dd680bb037405680af0bd618143ac81411e36157402e86050ebe19343ac873717c62f0c5f380f78af21fbc20285a880bb01741d887371fb2213427788230d0a01141c2847708d211c4142916f1f3606ec07b836f057e1b94204838e826b037405680af0bd62e8c5d287250c0a1d647ec8ba110461d7c326873717462e742b3855d174d0376056855701b903c659984bb165d037606e80ad015e17ac302875f0c9a1d6439b8fd902823c6c2ae80f1217626146b7898112fe25ec27a884481e305043cc85eb0c0a1d5c36287590d7a3f6407881411e3635bc09a838507a2208c7c989c112a2121427a8e58826b11dc23e8471021a0a148148f9b12960fb44a640f196c640a4086847d0aca0e141ef88471d1a270a06ec0ad0aae02b42f580dd01e204d443986050eb23f64411838509ea11dc23e8469021a46c472181510f4e12e44be41518aba28fa09ac151015a037407885eb026a18143af864d02c212fc4cf814102661e9c0c0817d233a2184764913d1e1d05864f4880b0aba2a0a0a9c153097e12e44cd4153925a12dc495415182a6037407881511ade24bc53a895082a7037407881510bd6)) (q (ReplayFast.packedGroup 6 0x3ee23e80b9817e157405f855b200202fc14280b90aa209d41c280fb05b20d3c13182d707bd0b66553870f12b62e445869023094639d205cc11f027e0a1405c82d904ea186405f855d025e0d3c30b80110e1e0bdc16b89a685ef038c11185c100f50a4e026807a850b151c05f40e580f204a414240bf852609d405f855f01c90a4e2a680be826b04bc38f40bf84ea0d3c05f8135112e0c5211ed04f04a504d609a81f301720bb405f86170ac2053e3db8478826b0f1c1db8293017e0e342aa827501720c9c2cc90a7070a0d3c19486170252400430681410bca121416b8135091641748ce823d06ce112421f83fb05ee0fac8ec814e88931c847e991d30892130c17b8623078a25146ce8e88826b04d44e1448b90462c344e54485954e256c236c39f08d712747c9438d81720a4c16cc6171bd10a4e05f827501cb0d3c07240bf852602e41768275064e152c22c8011017e03041c642938a82152c13a829320020f1a149c0110e1e0d3c23582f3050a0b6409f829288d704a4236445988de11e218ac59906290ede13a80b906520edc0f982ed03c207c422c8027111511668cb8002876f0edc1e3d16d05e50ede13a80b9065204a40d7438d8b3e022c1a789150fd2216c491891d0e1e1bfa1b5c3c71bed0d5605d80bd0b4102e63cc80b886430dac1aa41e99f8207a205cc0b902521eca175c9d9139e27744e342d799623dfa0f5c3a308b102e605c87b305ae07cc0f581e104ea15342af855d04420bac300886106421cfc6bd432188ee176407f83b707c50bbe4908e6885af0bbc16b85e1017209d439f84588173070405c431585ea3e0a17bc7211fb23f4c3a28623130e25147e589da817302e413a873e84231184007414f9f5a3da42b18fb0826b04d44e240e58b3200443878d631f0502e613a834f05ee02e437881eb062a053c2f085db0baa04bc19084771b3e05041c680fb0ac2084443080930392039410d848512b611aa242c34f08d61c3c2518835015d0e3631391b286ef111c40140b98f660bdc13a834f023e04bc05c8477071a0e6c1bb800b08da38842ad857488db00441a780fb134e1c3c24e8f7e88d70cbc224cfaf1d660eec7d543df8022269a1c6cbb10d1502e62f080b885270a4c4d343218bc22ec423b42f7835e09d637782750aba027213ac275034a09d419082f70c5e07cc0f0838d043e0da419683df039e297c4578a890f9a45043e143df8a9a02721e6ca610972339a1dbc57508d506660cc8f36871b02746bd84d084eb09d419087b286e313541c64275813a047c1b882f703e2078413a85d308ee0e44454802e84eb0bdc175813d04e90e3617f8fa486e31e3417b81e1013a0c846ca811f23962ab21b5cc5b098a34b21aacc5b1a810bfe6a584c511a50bde80883430f1a027462a90c685e3398c53c8e71212a39aa0e4c1c904bd0b86046808710b2221a149cefd1e290a3e147835484eb0864187420b9e521c74749409d8f3202720f4ccd7194e112465f41cb932a2624224898c813b1bbc190809d0383037c1c640cf865e122a04fc4cf1376111c4ce409d8642027c13a862f013a0d0c80882f70396176c16b91bb019e2ec42428574819f0bfc04ec275013e0c840e080cf039607c40f08559058606a46ca82f1013a082c0f4855b0a8e11e417586010b6507a604f80cf03961342067c1c10b4a073c13a862f013e1bbc19082f900e2462416a811f20ba07a41c284750e0a145c321839b004e08fc3978559058606a4149836b06f60dd40ba81550696082c2f180c90d5a1794183841308ae13a42d784c305c2033c41b85110e423f4c1b88cd3093e264a1b8c37100ca3a74754858f1d610dc64cc899713ce2642067ce91019e01944c7899720ee264a170c2e106e2126c4ea43719d22123c067ce971d423a2c75180cf1d250b86197848f076d07a616a86ef08ee174c2ec85dd04321bd2067c191019d070604f83210382016417081cb03d2027c17081cb04ea070402c832103c206a4178909b0aea0ddc8dd800b06c6082a170c1c10a2e09d431787050dde0b820e0c275013e11dc0e081cb1b29070631784770ba611c42ee85d90642206c175811f025e1bbc37a81c11ffa136c8a24067803e019a170c56104320f3213ac6ef06420b841a190110bb60dc48b4862d0b7209d41b4437186420b8480882f7013e0d0c0e58371176246d41ef8e7086e30bfc170c6ef09b20dc41a990030b2207cc17081650dde06b405b832103c207c4178837509150b8610c82e1064207840f886ef0ab206b405b82f109b20dd41b883532006164404f9019058616941ab82f9091611b2247c48f1f3d136637781ad016e13466ca847686e3156c170c37105c207cc2b04371811247521a9c3531acd07a60f4839305e1027e377809e85eb0dc417a42f18e260bc2267c445089a26921a9d00906a5052e18984cd024d019625284cf02963c5c76380651e3d133e7748f9300ca3e9a252cf5702963c42180cdb10601124666784cd195d123e1dd8f9289173e4c6d48eac890b0b0c2a383a488db400c26c82a91eb911ae27385be880b224c44388410fb21ebc462888884933cf476d82491e910fb67c08f1d05f63d621f5c9ad099a275a1efc603011215821e6c32105aa17fc48542a98cfe0aa42628cc0876f3a8476185631d750dc66ed8370874b46dc1b4438d8e96) (ReplayFast.packedGroup 6 0x342a04cc001042e377c303875f07ca1d5c7e9870d023e19340e68573065601040f5839902be0e4c22f809903f2077438a820d200a089c08c86eb05120cd418c411996c6126c70c83188133377c30387571fa61d7c32681cd065615cc10b80991fce42542bd829704c2089c34184910f3a097408c40998c0e1d5c386875f0c9a026208fcddf036e0a748578295023e12dc6598e571a51047e69788bb192903de0e68551033e085c26e81790002377c30387590ebe1d5c39b83e50c9a3f4c15082d7023e377c30387570e1a1d7c32683e50eb21cdc04c86530af616a420c80f704660a2424840f781ee13d46f3852506e6045e2538116823f07c408f824d81ee25da04cd0b7049a1e7425b809885af42c414e84b7196634a472b8d2e8543377c24d81b72192077417a9046853b343c6848ca51cae340a14acc4b182a438461941dda196126c63081dd18bd073610b85511bbe181c3b183fd052a0a742ab81cc852b0e5423b85dd22e6060452f8dc1146509e66838063195109d624d891084bb308445d8ce0849b34048708ce284672ba46108b61148631ba117c49f0936266208ec5dd023a11ea10bc557045e085c0ce81a5201108be14e82168453125c24d8cc0842f085c15c82290a82182c3ac87371d2a345c15d8f5f0b0e13d44588210831f005c095818e845306942a081cc842f15040e6815f034a085c30a88a90452346c28c4229833a0e6411481a100f508a61cc83931292089210bc1cd034a0c941b4832d1a2e3a5470682ba839b377c2a881cd14bd080e26a8fa51f263e7c75683bb055107e624f820282bf057c0fc816083c32c7c25d8b2282bf07e40af80111c5e089c2f686070eb21b346068f5e82bf07e40f08011064a00042f68b5d0592181c6d287591a2e3d7c08686bd0d9a08448ac815f014a150479c8dcd057508468378ae483f307840d2801083e70ae400341f18fca342a0f5d173023a36f2070c0e104d107862a881e10aae0a720f0ca5f0a82155c81181cd910a07341c0902b04f1073625f84b7004229a42bc8a6a83971134660844719e90706217843b0d6106de24d849f132904be8008478824b225c1cf8aa681d306dc0748640823f2bbc63b8d071016342a08ccfe318d1037615b8b0f046503161c480f2804f127c4dc4023a0a20292000c0010a96009c3848023018a220c3be40c5804e09d41268000817f085c08c807a809f02dc03d40018f320002001c44701b9000601380010bfa000c16a811f02523de410c8027000219bc30b87048003008c01391830396000c09780c503c207ac13a8023018a07cc0018129004e460c4d390f705da073c02781cd1ce202fc0e08181110a127431580010c360a842dd90f4817f02fc0928fd90e8a358c11441cd817e22141c583cc818b000c13a80270cde185c09480230189000e01382d504ea4104351861303c207cc0f881cd0bfa086418591670005073601380232306072c22c40bf839a02fa062c0c51ce107366008d5a839724543e4885b0fd222fc46288de826b0f3425f91d6824b143c39a84ed1abd008e0119183004d027e04f81ca8047008c2a08023004e07cc3518129004607cc01384f30c3204d427e85190aae154435182d50ce213ec097811f024904d601181f3004e1a8c094802303e6009c279861705aa19c413a83950aa2031480482d8818b03142c64125911a13e47fe80b7080a01ec1084037806e3eca044cef71de9008e01185470111046612e830a817344440054089826a008c01380b904ea1c240448351039902260118027026a02e4804808903c207c46ba88a91af1022613a8023004e04d405c870911d20c9c69d8ddf0232174c23b8385161a398c390808912dd0466013866f0c261a8c08f8023026a02e416a81191ef102e6092812908f211c405c847c826b09d40138ddf026a18143af83e50eb23f6438480230aba21ec0fc84ff0f2a0a541178c70852b12fc8e08a86845f342c8d48c22826b009c09486a3039e1c2430287591fb20bc43be4119804e083416a80230d460c542ae82cc81f70a5433640b98aba0e6a044c0fb066a28ca011c08905ae009c13a81350172008c8b38219175102e609a81f103c2046416b80270e120e8c23c84770172073644284a3045d04d613a82d7004e1c2430182d50d4619bc08f8617039a04d406084db05e5073610681cd1ef2158411285d321e504d630180270d4604d405c8560864f125c6428c3b235226da18ac11f025e00bc2d9813485e7163445442d7804e1c2416a827502520bcc0e7847d08f20e1423787bf0a223f6416b874514662a2452f818110161f12142d1410e861be2140c3352065073614091390ba2073208cc089004e0a1413a81cf0e12046443d42f786f6140a16cc2d91cdd0bc63df86fb05ad0a16013870904ea1a8c33781290c2e0a1216ccddf0c0a1d5c7e98e6b1cc6288c6c28d9706250a163018ddf0c0a1d7c52f8a330302193414f8fcb05e210fc150400388de000c86e901f05090b5e3e184b9119d08a60c08a5f208e28ca08cc1190c0a41dc3ac87631fb20ff437d8d611aba31245858da1192104662e18db881f7127c08c40e5a0e231e205fcd5519fa353c6ad82291a4502e61c8888c804f009c07280b8804f02fc05c81290aa2009c094847c817302fc2ae80fb017202fc2a88027804e1162142c71105e5)))) (q (q (q (ReplayFast.packedGroup 6 0x11e41b1891a81e3086c018c0290abe03e42ae8225039e00c41a583b1035211e40b1801d218206840c580c909aa104c07881db05fe0c845b48ddf1cb634ec4909017188d076e7578f591eea3bac13780d300fe44ea0b1c1cf02c506a62e9825e82c70cb480181ad210a18dc0738e7109aa377c30387591fb2058c7ba8fa11f523cdc6d585a71791058e19081630df634ea0b1c22f05ad03fe8a9890881f300c4183830300520d9407c80ff040e046207fc55d01fe15d47ef40ffa00606b407f80e702c643a42f1416388ea0f8a07cc03106c20d2c014855f01f2083423c810b0746415423e40f986ae400c8bc8489023208e42ae82190c6e3a040e682ff03b500c60188c9311320c22018c02902c60c341068479006204ac64f40318abe08640e68e70805303e41098031035207b4014803106c6069407c8213044a058c726859d055611e207cc031035203e40f581eda00201ec0268017027a167423d41eb806200a40d4903d06c603e42b08361034a08940f5857103da426c84641eb86c608940d281dd08fa23c400e859c81f30864018903d034a073409a402983d600c40d48029200201ec00b813d1d1d00a6018903d00520b0c2b040298c5e1a040d48f0301f20c24112813d0052005c0ff40f9841e03240e0856108ae3922018d03d06a609040bc8325056e00c42b0851b0bfe084c0cc8f5706960d5c17c83631ee609bc104907b0d6e03e402391610b2503e67ab8f7304de3ab411280d3054a090c11d8dfd21e900c61a5817906ae0b0c0d08f73019200c4756804722c23ba47a185230aee41b41368f648063104c7b9862d0b4a0d5c0188f65239e41b2018c0d300b605e417c808301f209b41568f570d6a1acc46b86f708023c6c01881911dd2061479a42b783d639542b04241a29e40f41a9824106a6400c0d6825301ce080a120c5ff033207ac1a582b704823d9215bc2131eae0d5c17c82b720f61adc87d81ad01b63dcc6c48ee885c313542cc82f505523ea2132c07b1b9e24020edceaf1eea034c6e28f751ece076c7a2411b88ee0e4c08d41fb8bba07ec1d1405184ca014216ec8fb074640da16dc55502690b662228cfa85af248464642178bfe085a150c4ef0af61e9214ec5e105b60b7447b8479193e04c214ccec51dee092c77d402da2fa00b214ac36b1d6d0a264f88113128509e671c86fa84cf17f412fc5dd0bc21bd212ec44720cd09362908b0c83d307a46a3833919ad08ce02a81fe842f393407e8f788423026c0c741f1a1da450c18541eb842617fc8e390d30279022e0459124833300a416d820d1ef1045e1b78116804f000401341958c5a473a0a8c6e9214503c607881991e1903c60c881951e39009e1198e9503e2090c0b3802702a212840ce84bb1296257c078897082a307c40a88243004e12ec25a8bbf01e2306a0a8c02709762c7c59782110df903c688b87570d8a1d6436685e70682455c12e4027a22e1d647ec87570bce03c41198151049a07ac013827f042e3992013c167033a009a0f5c167033a253a0a8c23301e2445c3ab86c51fa61d7c32687590d9a07c4121835703d609341338bc1114e22940a8825f1839099e078823303e207ac1268217222e1d5c36287590d9a090c5ee8c3d04bf0d0412ec89511921972126cff519e107ae11980f1222e1d5c7e9875f0c9a07c4121835716ee1ffc400815116ee2c8c88b87570d8a1d6436685e716660d0416881ea842f445c3af864d0eb21cdc2f387ba8423131c25d8b5a83e308cc0f0cb5d22a60842078c1670c5a0b0c0788571239e1dd4126800a81e308cc07881e10bda242410b915322ae2b1a0f0c1f1165103c62ae85050466302407881e10a8e233488b87590d9a179c12e8f0722ae2254585425d96c6177c72241e1a22e1d6435e81e104ba448a078d1170eb23f640788f07158642cc55d425d8a0a078476684bb1e0e2aaa126c0070622151c2d14233834a059a117c2e31085089e276869e842f454c58a41f1a2a62ad20f5d1490fc2147417e41df867640ca0eec643146d073605c817d90f6059e000816681e70b3c07941678566057e0a9815f1b2617ac39d415f870a047e16585eb02fa11f2057c0af06ae0a6413340f789da3c22057c1a7017221ec07b80af068618bc05c8603023e0ae4340816703520cb41a5854d1bbe0acc0af845509d2130c6d586070eb21d5c6c98a2f1fb20b2c13f411f839a047c8a98aef097e27ca08fc0af0686047a0e6c0af06860aca0b3c62f05721a040d481671fb608920b3c2b9027601ec12f801921d903de0d380b910f602bc1a181670aba047c11785eb0c0a151c07b875882cf0b0c317857102ce0c8c34081a903be43b2057c0b9036e17ac05741b780020aca0afc4d7111d02be30387590eae3f6443d80af1b260b2413f411fa22e1d640c08a7d0565046610c8b9681ef3f6408c8a7d01ed04665b38b8323822d6207bcb1115c247045774027892e009a05cc5410081026600782e08083155c3018217039a01042a886311bbe181c3af83e50c9a02e404c8fc504ea084416b880b057502e62b987ad21e202e204cc041042e377c303875f07ca154468b82d718d63a546cb8f5e8083155c0e68551033e085c07b8573065601040f583851bbe181c3ac875f0eae1cdc1ee83e50c9a3f4c386811f013208bc08c824d04f1046666a8d6121b6) (ReplayFast.packedGroup 6 0xfc74e83d300f6055c01ec03d1e2100fe01f8f55079e3fb42158057016e429429d8460807f00fc76d8217011b00cc7ab83c51d6a197c1d586570dee033400e84dd089e106c20a8f5b1ea6023410580e71e9500fe05b8173007300e40c58eda8073025401f8f4f02f200740c181a51e5a00e40594073812e3d5201cc03909ca3d6402dc4811ead00e674e80cd00b601fc7aa803900e6105c20a8f511ea60f4411b40399eaa3a74019865500723ad2039c191006619f40398401056a05ac135833f05f20d347a64095807e3d3c00e80b7033e373a01fc01d007e03440668f551d3a01240cf8da6807f3d5c05984831ea2060c79680f5032200fc0bc8411012a1984039816d202612b47a940d9816e103401bc1731db500767ab801d01763d4406c8f11006e0dd401ec4811eb210dc128403782523a7401b8f551eae007405d8f511e9e038c019911d0cbe0eac057803c8253007480041038cd63b6a06cc01d1eae00dc7aa80b701b20efc1e28f4f1d3a11d40ab826481b33d5c01b8f55003a02ec7a890071eb2138c019898d024608dc7a98f59195619cc25740bb81763d5a00ecf57006e3d5406c8f4f02063d441f18483003a055c788410380660f6474e911d0cbe0eac07180af0405038e27190071eb103667ab83d11ea202ee24180b382aa3c4200ec483003a3c4201ec2371ea500de05b803d0b7a00da058cf5904723d4201ec03d1e9e02c47a9836f006602dc1d88f57016604a409181731db600fc205838f0752197c75a8e9d07ae144c7a884831e2102ce01984d521ae3d62058c429007a415c23b403d87b602dc01e80379ea23d5c216847f1eb100ce12680331eaa051401b8ef907c2038a054c13100ef040c23b403780663d540a280b11b8d00ce03b80330146051405b8077017606ac0a480a9016618bc1ab8e11006604ec06c8f510486209412d82591e96403c01b414980ee00cc0518e11016e05140198077017604ec74e80d50c5e0d5c06c8f51082e018412d88251e7a095c12c8148817701dc0a280b7035901de019818b1df201dc05d41499e9637247a440778066062c77c80771e2205247ab407780660514023818b010e384403b814081b300cc0a280d9008e0f4c103847c81b300cc05d82071df100ce06c80331e9e051405b84a51b9e3a7206cc1451c2205040d48898817702ec74e40979d3a00e61e28f5680673b6c0688145016e103401983b107660f047a88e9d044201ec1118f3d00363d2c12580970872199c7ad90bd04e63af2019cedb081a00fc0a6816f006600e40468f5306de0e3a01cce9d081a00fc073803901b2195c37b84bd0cb100ce0a68e9d1db60ea4019416f829a3a747a58edb045e103433287070a62025c0b78243048e3cf41048f5a829b3b6c11d801b00963cf4206821b04463d2c04b8669075605bc7ad8439029908ee76d8145016e01ec10dc3d9029b3d5c1d38f5081cf106c20c8f5b050e3d6206dc40d1b7d00ce32f8032817705347ab40b781b6037c74e8f570482039c05b80bd017614547a580df1d3a086c3b382430496091c79e823b1e91093674e8f5704830514252814d003a3be2073c0e7081e3d5211cc47f1ead00de74e80371e7908be31e803281b7036c76d421b81ce3d547ab83c501be3a7210bc4070405083e0828f4882eb05d4796420b8ece025c12182471e7a08261468f488407404c7a941ff8a96156c221859903e507de4b68632825b04b40fb41ed9a5612dc68241eb8be215ec7c641e980022d8a09fc13300cb00ac0a08f2480570ec403290a704aa3594015813f0415022614c808883b70064848412b82560e8a0e5cc0b0bf107260d7915c838707bc05c41c1866a476a061ca7d018506be0e780b8834317cc24382fc809f005402741638c0e445c2f48cce829743f459e414784de36da011c47908fa11cc01141198f0a11ea085c027002104160e1800103fd03f61268e0e80170d3c00540f99c0e1caa057c41508060f9a052c3ff0a5d027e430825280cb094c12a80bd1709010683f8e8c805b00b412a400f801e152c032400f801e027c032800f0ab6099c23b900108ba0104170409f80ca099c23c400f801e402410e8213041a00c404f80af0256029438f40af88fa029685386e70405027e10c81cc801f003c2ad806586a60dc2007c00f0062084c2b0821d043608640d780650bfa083409583a3041e081c0e440658656041422e84d5013e051c6b982a90626052c0e5400f842615842fe821d041a01942f083a3231e0914095845d0bfa084c08580a5001e0b82052c0a50c2e183204fc4d508ba027c86b8fa080cb084c122845d041a0874170847902561c7c020d0a7065e080a018c029006206a4829802900ca00c40d485410082145c23b40318052155c0148213006201960148065034a0b6c01440658aaa0d4c2a881e9066d00c610c8040805300c431780290abe069414e80f9015e06a410b88f7026203f4184830f065a0d2c2f2845b11c60d8c27481c1086e43cc0d282070aba04341d88225039e0194159851f05d101961758d6300ca3ac2057c031005215740d280f9015e44d410381190ae902be0d280f90c5e1a0410682330abe02bc09a40f988f211f42e98473072e06646324031805200c407c81a921e503e610e803080ef01dc445820d01e306a423c40318052153401880f10352)) (q (ReplayFast.packedGroup 6 0x18a42848721075a18342f2855f177a0e7c29482010e520fbc06d80b1207a0e7c03581a7079612744b540dba07a2fa406d81cf03aa089415c8ab481b740f40588be909da03144878b9881b318a46f440b18162152c15d40b1834e18a430685d3034a02c416f855f0aaa23c2058c0010a9603642aa80b1076218a430685d3034a069c47840d98abe2d4a06ac4951f490346261843f0d6103160868629029d02fe2aa8b24807300e430540b780022dba04bc0b7017e067c0628097096e02fc24f89a30bd6181c39d8759070a1af423e9015021a07f415381ba818b025c25b80bf016e03140cf81f8818b02fc06280b908c62bc436181cf021a034417483f90ec603362f58606818b025c25b80b7017e127c0cf899e812f033405b80bf0bd6181c3ac8fd90eae067c06a827f0e762134163831b0c0e1d647ec875704fe127c7ec884d008a0e142778737012e07f43c5899b11da0b3c20480c481ab127c4d640cd816e02fc0cf80cd093e26aa066c5eb0c0e1d6435e80b908c6073c06686c3021a0ba4068c49f03f9033605c82cd03c607d4523871e817f059c24d88850aae21ea05bc245016e125c05f849f1fdd02fe5788e9f1a2e17ac1c2873b1cf902ee1538f5e816f0914301835304ea08a4091847d092e179c1c2873b1cfa02e423180b3839e2d748688f5e816300045ae40afa2463d7a054c84d16c5029646d812c814329f436d8dc0801f17f4301855f0aaa003c307860c812f213400081d503f902561c5825c812707fc376408f80a637da046c33b0b6a4132043c55b1025016688b857b1f3a1d7c25e8fd71c0609c425f864d00b216a203bc39f1f6901ce19582108097012c05f406f820e016e2aa8061106601bc2a881c300b501be419806f0172073c868887480df15440e180730a821544409806f02c501ce0e18813064a18bc02d854105ea2802037c7590d7a01b460c8bf915720a7c0218541182101b60d7912280c31e842a881c300b6150488b875f0c9a1d6439b881305ea380c2d484e11ebe32ec65e919515b1016e4098c1915c233542a0822b0e66333a02bc107177a015c5d6405981ae10640fb40578aaa2eec88b875f0c9a15444098541176a15fc7eb8e150336207440c80b900863f1c0e781ef04e2112c22090d115520284823834680ab292402a870118b90156607881319920cd402a8adb053e44cc83486dd0afe1d6c66191170a96331a02accc9066a204c1218055198e00047eb8b510b0a15ec8688e190846385a02accc9066a3314000854b16a2330c16585ef219e13d43a78771099612ac656405389da15fc3b787710ee63f64260864d161a36cc1d985a8809317dc2bf833b2115010e2bf8fdc807f073c0e6403d8afe03dc82285a880770e543618055015100e63ac86bd05d20aca01bcaeb0b0e2ba201ac73b16c500ce2bd8dba803b17a41588526802f0cd47eb401387a2429a006c013001a010c1e88f4e80270034009825106fe00ea009c0131e9e005c74e800d00723d4c019842b086e3d547ac911d006e195426280a48027007477c80171d3a00d40068033016e0dd432390a704a210e47aa80c7082610dc7ad8f591eae004c1e284e300a6114c4c685a50b4e06747a582c50a821f0200bcf57001a00fc1e98375016e013403d8159007900367a88f5708fe3d640068feb1ea900367a88f5700ae003402c8ff91d3a0ef400e8ef9006a11fc7ac80391ea600cc02480d51e9e01bc32b86f700b61c2c796817b002d016e7a88f5700ae003402c8ff91d3a0ef4019801d1df200d406a806f0cae1bdc23f8f5900923d3c05b81ad0272005c01c8f53003a3be40bd817480b33d447ab847f1eb2003402b80391ea6107470884dd09ca3d541dc80531d3a05640a081a90075014e01c8f53003a3be4019803501aa00dc0378f4f0cbe0eac2278407002f024c76d400d80b63a740bc80571ea23d5c1de847f1eb2016400b813d033e3d440068fe91db63d5402980491e9d01667a88f5708fe3d6402d8e9d00ae007470880591ea23d5c1de803b00ae042400e8ef9006a05e401c8f531ea20dcc03080850066003476d8087030a3fa47968f5501de0354024806f1e9e19541bc82bf036a00ba006cfe9001901660cf805880b7015c00e8e1102b20166078814080af3d444318f10809300e47a9841d0066447406a86550cbe19d41ff83ab07ea11442bc90e71eb5010e00e907c807f007423e4039807e00e47ac403f9dbe00ee00e847880733d5c23f8038801b010c7a5803f1d3a003401d80590066145c03985370486091c1074043843e00ee01d803f803a3be402180ed1e22003405b81591b9d00ee01d8e9d00661c6a01dc03f1d3a007477c8f5501a200ec0478033016e09242a4806d0cae1bdc3918f53086210cc05840439eaa103c7aa80d1003a3be401d8033055d00367aa8f4f001a0efc7ab400d9eaa3d3c019801d1df21964332841f01a2010c00680da807f3a7479e803321563d2a01cd0131ea1004e1ba83d104a210dc7ac8413046e3d4c8538f551d3a035400e8ef9006a137401980b71c223d5c1e2806f0cbe12041d58f110a6614b42278013080e067c0814037a23a4644057401d8166007401f8076803b00fc7a78039003a02dc02d8f5909ca3d5406c80491d3a023401b40498092056c0008130807f00fc05d8f50807f015c7ab80b706ea) (ReplayFast.packedGroup 6 0x1a14017915303d100be3ac801b00d61b3403a87591fb201ac01780718e6e1a14366807b16c500be028807d0102021403f9189068601c40f281cf0df6142c36584eb005e3ccc0c38ee4805f17fc0808231005d01d6282808100fe020c3ea8df30f9e46241a18071020a3b740c38f2e80d700043ac806b00ea2d8c3ac86cd00f737cc42840758012020c39985410d9501ae36680011bf6201a00dc00900361d6488b88808083002404280831bde445a00dc6cd00020102004c0090036239425c87ca80831fcc6f988388037006c25c84bf1141006e02083f10035010600487b501020214259401b8da2006a018c0810106215418e887680370024020808101061e8c18e87a88013002446e80310013002400d404f809e23ca00dce010035013e25d88c0801302040428083009e0cac0288e210012095c02681851e6100260048383009b189c0354009801202d4195818310b90026004808100fe404c0268ed30346450c76580750f260d2476b8ed906da3b4203ac6271c6901ae8718e3480a3021403f80830bae01446cc804d1b45014684b85d6809f01fc041804f0bae446c344404f808200042af804f0fe61fe43e787fb00a2156c406405180fe020c223868d053e1b842d6404f809e01ac7108051107e20e403a86af02ee10f436f8dc110aa35c41d7854310924704365407580fe020c45b88490d1a01562a88854809f067c027806b00a2015424e883e80d7020404287d51be61b441f887df09661fb202ac0510a9620fc040807f0d9608f41cf8ef103123cea028c08100fe020c6f98e0b0d9e07540bb80510d1a155443540518ab6155447e404f80fe020c3c187790efe37cc3678177116e1a343c885510f2d01060018040809b37e4828404191ba00c625b88bc8037230c25b88a68033000407f80011e0e2d7200ad11908f9001e0a28003000e00540a28040802b151c2ae8551002a059400c8361003606942a8855d02ca00641b080cb058644d42db857100620a3c112403183ba0d4c3a6401b858618b40ed83a521da014411940198a8e15742a882c31caa45dc19281db22fa08cc1128215018e0a0c71e8300802b032c161862d00323c0c7ef8031002a28d200cc0cb0aa2006489a857104660094018401985860894181830706c2032c2a3855d0aa216dc10680cb003211d4018918f013100662f182f708ed001e110855d028a011c29180df00f6006411f8dcf2002000c2a8800702ca0874161801b039a01340278aa115da2c1c144838b1dfd013e3d8808902262ce2026ca8f13e2244c516401b809e0152003c55d044201ac03a801b000e16c421a8047009a21640628361008e013442c818f017d001e16180071caa3c0c6bb84571ba5001e02782c3000e00c200dc2210aba011c29182c300d6006411f8075009e087400d80cf06960322067c0fb0611006e161855d0a8e01ac026801b008e088431685b10b5e38cc42c85a3018b395419280bf839a0f3205dc0bb16b901462b882bd00a1012e02580ca81630884065406b81be01ea02bc04701c201ea02ac47d08ee2e34095402b88fa013444540038ab60004001903d005602fc02a8003207a00ac59480b116ba157c58e839f007a03448de402b800600ac0fe800300ad00ae2af802b00062d7428281450c5218342e980da8057157c0a280b1018a152c81e8555020e04cc0154055800201ac00180b1018a152c81e8b2703fa04cc02a802b873e12740158f2504c63c2a035c0030dde015e0d38b5c8007000c06c40558abe204a001c55b00aa000c058854b0abe15548538107073e11ac4e28057034e34f46ac8fb920b63fcc16c8fb480af12540d38d3c80ab0e1400180c5207a01542ad80571b5a2aca02bc00300aa40f42ad80b109da14141c280c500ae073c286872b07f20b9c5ca4057857218a4191855f0c1a174c2a5903d0c8604bc1d24055859202c42768385018a35fc17240038162031406c838500ae000c07c8b0c8007036400180cf0abe15542d280550a96429c03580b1099a0e7c23589aa819f02c40358e0f0ee2130425880570afe03642d286290c1a17942a5855f0aaa429c02a852b073e08046d985c70926370c7cb86631f29015e2af806b01b20e1405880cf00ae03f4068856e80af152c06c90a7000602c481e80570aaa11b44b140cf8aaa01ac06c83850162152c81e80ce8007000c03580d9070a02c42a5903d0abe15540d380cf819e13b458680fd0ade1c841d68db309c22f6a067c06f08ce2f62001c6290c1a174c2af812f0aaa157c03580d90006069c2a590a7016215fc14b83850b4a11742d58745019e3f645868054800718a406c85550abe069c058806b0afe0e1430685e501c60cb4310876f1fb247145868003020d038e314903d01b215542af8e79028606740d382c900d602c4062854b06ae0da4340818d02aa135407181cf043209e417783ec81c715fc2d28225040208d42cc8a2306823d1c7778f6b1eee0a548ef406b8abe01ac06c80b1018a152c81e90a701c6039c07880f508da26fa07ad03d0a96031403580d9214e038c07380f101620e7c24a8f9281e3467c660813309323c6c1318f0481cf067473580e3834e18a430685d305be155406dc1a511e101ae2aa903d01b20e140588be909da142439483ef0abe2ef40358be1092a35f2035c0b1207a2fa427680d9070a))) (q (q (ReplayFast.packedGroup 6 0x18440981110ede3f6435e82a7021a002423e8555070a2c340834061808a2ae443a8071102615fc28d87d30656008c004806f1c410126024807110250126022800900922aa48dc80450092070455c40498afe169428d802300920184195861b00df166472940618fae1c140044049801218a431387d303821f1a022c04900e2204c022800900de35b40ea82c705962e242fe82848093000403888130afe01142f78009163a2cb4024903d1679012614f88e6808b012403081070002002482f804480e3156c00440498012012404340618aaa0022022c0031679008e03080450c321844004808d0dc615cc409810700022cf45968b5916c62d2c03d8071163a008c728407180e20022011c2a30af60cd42f982d1209a008c70281a10ede064c0dc873723ca020c1f490a280f702342b9806100022d640228b3d165a0cd430c80090c221b8c0838813228201ea046c061001200045968a9916b2156c022806100022cf419a800910260a7c1ac86d91fa6433c03dc54b16a501860378009010e018403d8ae1008a0284633407b808a01ec62b8009010e01ec0308ad5018601ec2bf80090a96328203dc009010e01ec25d8061001202342a580c5018e03262bf80c2818f00244d88cba818b00244d88ad8811b018485c829f03aa1c0c3228b8880f70184022861500122b240ea854b0e0a317c44b914080c3018403d8c9d096a326a03dc061097612dc65540718bfa1854306406180c226c400440618c32002430886e3102601140308bad1952328c0468c5680c301840cf888480c3018425b802080c312dc5d782c9233e011462c805b8676072a00fc0d7003d01160018009906600040308009020e03343ac8fd900b602a45ac8b63039e208c02280cd0eb23f643ab8fd30ebe193439b80c5102601c48cf819f0399016e4198009020e03343ab8fd30ebe19343ac87371fb2018436b81d900b6057c0cf919f00e201ec40980c518c2460460940c5904615ec81f81eb02a1016e08380cd0eb23f6466a8823070a13bc35e87571e7217ac4778c18801320cc030805b0aa2204c00087f516c603144fd800916b103160d2800103862a645b1855110262cf414f8f9d16b101860628061020d03163b58833019a1d647ec8823070a13bc000815d0eae17ac47687d2815f3bb47af4081807e448a021c0af16b900762bf84ed05f2033400e8e150086396c7eb875f028e0f94326907b1b663f1c20b80d7010102fe2f082c71ce502d614f8f9d16c5012e2ed804b1bfd016603f8dca8013002402c40998012326202fc00900bd02260049088810b00241164083801230ba040c0090ea101fe00482c080fb00241fb407b824201d60d281cc80e3151c0b187571fa600040388b5916c62d4c73084cd169901c603880750c5605140ea81cd00f62b7444a8ab880f715c48e7832b17fe015c06540718dae00045ac911700e21d6203ac001039e151c038875902c501c67ec86bd015221348918c1280d707ec08d847880bb152c5b6405596e22be48a98d2080a3288425f8c1a809f299c25f8cde80632d6c25f89fe804300c469c80210abe32da018c031009e2bec02891531a4901460108cb7072a371c0d78021196e0ba41fc87630c0e17a429f8d2c809f015436b85eb0c0e1d6439b8fd90eae076412188e119d234cc04b8c2b04fe0e2420482cb01e500860108d390a9634b402883b1073e01067c9801380261732010c0211a6e46140108d3700a2182c3ac8fd90aa234948e08ce88043013c17c80210a823494020838b19d10086028860b0ebe19340108c8300ba2bec7e5844719d101760e185a50c060ec42b0404f80022dd43018bd7009e45740d78d24804300840d38e9480ab070c692402180aa34e400080510bd618243ac86bd16ea008469280b9039e448c61b4021801200045ba89b300ba043c08a80551a7201442f586090eb23f644708ce90dae47041c590b3070e074c69683050a8e1cf469b8447004237941a28273084a165a02ec0551a72000402885eb0c121d647ec8b751b1641240e785c9017234944108ce880ab01542a589b11a5a0e7c4d98051027e2f5a02ace871a3901460288d250936155469c405180aa01445eb4055893634e44d884951a39014617c804f00022dd42a58d2d09da0144586838508ee11f4234810d0c75014669687210e560fe4210404f821634e2020cbd7008234e418b8d3280830ec438289b10c4a347469b844d092a0cda018c00116e900be0008028804717cc6f5401b821a008a004c009116612dc46a40098012006c34287390eb6033200dc009003600bc0408083122e445c3ac86cd063a2142017c00900621ce43ad802e8063013c36580310082150448140318012006c02786cb0102020c018853b1206445c3ac86cd063a2122018c00900360d5c48f91170eb21b34018404f810a020c27a856c8037002400d802f8c0e17ac004401b803600bc3ac800100e2231c25b88ac805f015400087590d9a37cc2a88b6e8037006c017875900ba013c004802711f200240e1805c809f0c8c00480270e6e0214041856b12060144317804e80a301446c0405d80ba1f443ac86cd01061fb48a487d480bb01ac000805c80d71d64213808300fe093c0e786cd1be6002401380b91091017600480270eb2109c03f8083100e017405c8008805f00243ac873700d6) (ReplayFast.packedGroup 6 0x1260018030807700c4001800b0062156c640806f18fa013400489b118f2119c010400f87260e6422f400b8002002c018800f0aaa2daa007c001001600c402e800b0062156c5b88021001e023c03d400f80160cd4598400b8062003c010803b067617cc164800b005a01248d28627205e11a4027875d09de345a027c0310a960c82024c00f004200ec2f982c9001600b4276902f009e3a7a01dc0310ab600c42af8031007626c402480091a32135418980d48093002c01d800f006226c4010802d1d3e13541c2855f0a9600243798d1518b6035201dc00f001600c401d855b17a900ee018803b0a962f4201dc03b179a008401684c90eca03f201dc19f0059003e016800b00623a7c029803b001e027c2a78553033e14f4004812708ba2f345e890a7092a01da01dc021001600b4018819f00761f8c177854f062500ee01d82ef0fc500ee19d80310aa60024093853d238a0aea005c0310a96002c01d802103aa440402480451865012600580a10077015401d802100920b2419d81bc8093014c00580210062014404f403b80160084018803b00a60124007809f0a7a01465e8857f00d1012601080550592016a01dc051008a00840058031007601242a5800b00422f540648bd080a3002c0ea8021008a346414f87031ebd003e0298bce8017002c1ab82df201600c4007800b00a201541ab8bcd01ca01aa028c02100a213243f18ffa80a3002c1ab82df2016003c018400b80a2002c5798031004201bc57a804515f201ec2bf84ed0f4a2b8a037c54b0061002e0288049001601362af80308017002400580310ab60024010804d06762f545df82a117a501360048021009a2f545df8bd3088e17c41be406b8592072a026c2c903960152005c0211a3e2f3c66f85f30676002c2b88d210af60dda005c031005a0cac1ab8e21009a002a02ac06b00aa24e40ea899b006201144d7829f012a01ea035c08700610156121899b127200c42ad802d135a008401889af0af612ec4d4805513561cb429e806e80ab26b44d7857b006213bc3d2807a80a701244da80518aaa00c2024c9b1006101162ad80318062008201dc0491c8100c602985a5007601c401d8031019a1d6435e8051008a448c0e780b9230231ea022c03b00020114029403b8002015401880cd0eb23f64029806b010600ec5ad408380aa00c406687591fb2208c1c284ef0eae179c476406b80aa00c406687591fb2014c60d803ba16600ea02ac055006246046184061a3023d7a02ac05118fd014e018805303860154030800116d5018601880210bce0154066875f0c9a1d6439b806100022dc43dd8b5a80c307a402ac053048600c402880cd0eb21cdc35e8fd90eae00842f38055190223646978d210dae13bc41181d9070a339479c91810712102407983a080ab015461880510062008402a8bfd1f3a0a8c6168053006200847ce85e7019a1d5c7e986eb0ebe193481f8fe70336106412187590e6e1b5c0e987bb233622743544055806200842f38051019a1d7c32687590e6e460463d8c7f0f7631a2029c03100a20154035805300c22b3457b80210af6005c55e4061806201448a98c7b00c2347a029c0830042015401880cd0eb21af4035912318623e7401880cd0eb21af4035912305be015455e829f00a5020e0d7803080d70154018805100022d045b18a9d00c30a7c7ce802080ab01540008b7080ab00c416f8055035e00c406687590d7a448c619405380a22d048918bfc80a30144029802d00c20694689406180a23a6c029c02d034a00045ae8f5f00a200c406687591fb21d5c01085e71a2e0234246402f833a00ba028c0310042000402880b3017101460d2802c807715740044031804217c40008b73186a0b2c0188d231a6213bc01d86bb054e043431c847d009f11a41c283c8807700c46918d3109de17c40008b73186a0b2c47784690c720a9c36083d504fd00c669880310aa234d2018c54103da339c2ab80210012018c822839c805b00b409a8061136200c450784bf177d00c603080310126008401d804986761afa01dd029021a014a016c16700020acc2f5802d14ce02e42a881cf14da181c3ac875f0d7a0f74174810d0d8611f42a08009070a126c53490db14a900b665a803b039a079c25f802d1336228c035403b8aa20144066876307fa020c25f81811b8231a2016c001028a00b4004804f039a00ec024409f979e153c5ea404f826a01ec016c02d026a013c0db81130bd6128c01f8d8a809f013c0168a6f000227fc2a0815f14cd013e0168a6f094629bc534804f05f20e7c03084dd0bd618243af83e50eb21af47ec800113fe027c53384ed1042089c622827d037e08141ae8696813f1544536806314d5013e00089ff009e0122016c02d093a01441d881450a96027c0b88a6880a7189c0a7402d8126018402983b1000205142a5802d1362008474c846d17a1024e0288a3280a7014c4d8806080a7156c0008b2100a22d045b885550a962dac5b6802100a6363a046c4ef22a9021e2aa89aa810712fc672407b8abe0022038cc330aa230b2028c031000604d401081cd039e43440284031800200c2030d13f22fd013e0e48a0e8093059c02740458aa22daa011c3bf00130024011882a8013152c00440239136012402280230012000454c855b1026024c59e814b23b50126004855b0092)) (q (ReplayFast.packedGroup 6 0x640108325019a1d6435e8001003602ea010c00b00320d5c7794019804a002401081a5019a1d6435e82f9003a0d5c00081cd0146073c87b81a70032128c7748f650442086410f8ead001a43d47b980d300ce0372010c011004200962ab81a502f900860088557000e26d200ec0070042070c2f58025004e069469d86090eae3f4c362879b005200747348ff11d0500a600390d9015e2f62013c007038621ea012c0210022070c00381a700f2314c73640218042067401f8021034e03343ac86bd0002010a010c1c30002001c04b8021039e0094425880921a22412012c0011c9e00a2010c3230572000404580290c22173c2ed8261033207c200fc0cd0ec60ff46e0401d800e257200cc1bb224607f2003c031000e141400c8027019a1d647ec86bd02ce1c2401c801d003e073c288884d1bba02a41c288b50bfe02fc010401f857200e4045802e803b00740b38019019a1d647ec800708e211cc15c801f011601cc1d1401f839e1e2442688b4803b009400c800702ce00e40138505005d00660b3810b019a1d647ec80190bc20b1c16a801d015a2d8a00ec0cd0eb21af46a24019806e0074066801f09ba1d6439b8fd902f2025c00c88230af600cc32990a30832045a00fc7571fa61d6439b801d012e007c2bd803d0ca5007e00f8c70806f006406687591fb221340e7867116ce03343ac8fd910460e1408f8c28804304642f1401d803a001c0b380210a8e00dc63b8c6f222e1d5c7e98c71001613344f3403780720652010c00702ce007428288b918e6009c01c802e803b008400e8c28804300740108d0f0a8e22546834021803a00045b3401da22e1d5c7e987591fb2001c00e801f09de208c4268385039e07340528f5f0bce23b45ae401f99de468c611401da22e1d8c1fe801d1eda308a00ed1170eae3f4c3ac86cd0d7a3f640038823109a0e140e781cd014a00742cd85470016176423d87db021a30841538b60803b309401a8b6e8033308c63891811a15005e610912316c1001e00b8007000200640f08001019a1d6435e81a516c6020456140198002001c066875914fa2d8a003c017004e03343ac8fd9109a073c1a1801d000e007c00c81cd033a24ea00fc017019a1d647ec884d039e01d200ec037019a1d647ec8757000200745b78b170bce007c2778823070a23b4562401f806e2c4c00ec037003a2c5400f8ac2803b00dc066875f0c9a00842d4801d0eb23f643ab84ef104615ec1c28ac70bd623b2010c01d006e03343ac86bd1fb200ec153810d003e05fc58a401f803a005c01380cd0eb21af489181d9006e0a9c3668fd90eae0be428285e7008a012400f8020809303343ac87370af6420401ed0a3094e002a01dc017006e03343ac87371fb20d5c5638ac3109a466c6f08f9c803f084c00680dd0d0e1974077805e803b005c0138001006e2a8c00e8a9f0426003454b8b63004e03343af864d0eb21cdc17c8357207e466c00f8f9c806f005c01380cd0eb21cdc3668fd914fa00dc01d800116c602a4411857b0afa15e40eb81d110222e0c109800d167623d443f822b0d2e10241b7917100fe0fcc1698169063d00ee066875914fa02da01bc0cd0eb229f405b8017000203343af864d0b5616a406b875914fa1cdc7ec835716c602a44489146806b23ac6c284a90015005e01b8017006a00ec00c4037a2a600d601a8031159500d600b8035007603343b183fd002e00f458b901b002e00dc06687590ec60ff401e8ac700a200d40b386bd054e012417c8fd9009a1b5c0ec81d30fd62c5c02780590ebe193404480530b5211045774053802e2c5c2c08b1104260032028c33306b5013e14d8330809b0434278907d0a110126087819f12890116278863511dd00f6066876307fa0d7c00b8037019a1d5c7e99181158a007456082130bce0be4151829b008a412c30f833d0b0600f2022c0cd0ec60ff41ad8017006e03348c08ac505360a8c00e8ac104261d7c32682f9067a18742d48419007b01f40064037806e1ae434740378bce17b455a403580c22c0200bc547006a005c0054035808a29f401a4017896e00f45778abb006e005a022c759019900f601a9153156e151c44a8ace806b00048548045007a15742f38009071600d201ed181165d00ee0b38001215200ec0668b6f0ebe193400e803d0012012402280cd0ec60ff419a8ff700622a6a024ca9716561db4597403d808a00f40188b2e808b00c459f403d819a1d8c1fe83351fee153454f403b833e1e645b781fd0076179c01e8a9516320a0458d403d8bce2dbc3288a9703be2caa01dcb3b1692462c5944039833a02c43088325057209848a182690136183c065805706d2157414580a703e602ac2cc402196162c4c581801d1629004601d80210a2e004401d81cf000211f4086809700710046008803d000206945ae403d8042072400881a502c100ee05c8020806312dc005402180420042016c4cd00150086004849b004e002c3f38021004e40e4016800b0eae1c3425b8535133d00b60138ade804306740108027039a073c8ae8a52804302740138ad6801700c42aa8049009a00240058031005a008401d819f18f211342ad8c80804301240058021008a320201dc03b001601245cf897d02660134004849d0062152c032839f18f90086024800b18f600840378c7c80430084026803d0011) (q (ReplayFast.packedGroup 5 0x9c00883110016000c00b400b8002009c060801d200200ac321847c800b003c01380050016006401180110026000420980bd1f0a3aa41499001044608740a281591e0211e47b7800d0b3a3c5c07680d704de0c4404281971ef9003e013800500160064008801300020be418881c71e2e3aa410e8dc28017009c00880130002001c00d82910852002c7ca84a71f1d0016013801100810006013800701d600040a280270022006c007815902b6088c110821d002a3dcc78280d704a63c6c00d8011000e00147c986370a8a105c7bf883504ee3d9200ac01b004e0024008800f043a0034000815b02b2051400380150c6e151401480371ec63c5c09b8f00802b009c0048011001e087400682230002056c0ac8015028a0084009803704f6007a014c0270051007e01b8f171f2e3c047b782fb032e106c01c40158002009c0088007005e119400d800f0062056c10e8090801f003c756801f004a3e2c31f8f92801f008c00c80091d4e18fc75440018076003c26d8000801f134c01d8011004e094c00a80df001e002a00ac4d30016003c1498014801f00d4007403b804e001c075403981ae026201bcf7d00123dfa007c00f006e3ae40048ec0806f00640128fb8806b13142668e7e8007000c0924033800606c2000d1d3000100c600181b2805f26c4000402d80064352010c003069d006e000855f0002152c0098f911f3e0084755801b02b2120c78c401b80023e7c00880291f22008400d8eab1f12011c14982231dce156c10e822106aa3dc40068f4101d23e8a014c0110025009e2af8000803b155400040038006000200bcea51efe008400e8f7d214e3dea008c54b0001003e7db8fbd00423afa003c55b0003003c0038001001612dc0088335002d001e0188006801f00c400740178be244c401686228003005c0d28003000100261dc8008804b0eec0044021877a002200fc3c1001100761e1800880370ed40044019878a0022000c0010269005e0008cf28023000463a400f80023442003cc270003006c06687590d7a001c00082b300da054a003c0070aa2006a003c00b000e003c45781c3096e006443288b9003e1f72007c00b0036009405c81f503c60e8c0e781c3003a004406687590d7a000425b82dd001e00842ff802700da005c61187db1851009e00c800116de2cfc54d80b516cd008601385e2801f02e40e7801d002203343ac86bd0002003c05f8b6f00422d8a013c1cf0022006402540258172070c00081c502390086066875f07ca00242a08063019a1d6435e8001002d00762ab801b8016006406687571fa61d643668007000212dc6368c1f16be00d467f4019803a) (ReplayFast.packedGroup 1 0x50002009c0038003005e00b4019902f08ba006c004821d00621672004c009004a3ab2001c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31869 : (runProg 6 (evenMask 217) (s31869,get4 s31869 0) p31869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u107 := (R u43 Z2189 43)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4287,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z4945,Z917,Z917⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5516 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6368,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5043 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2196 43),(R Z5629 u109 109),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3427,(R Z6692 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R Z4690 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5297 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),(R (R Z5743 u102 102) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R (R Z7130 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R u46 Z670 46),Z4833,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1701 65),Z5409,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2831,(R (R Z5992 u28 28) u92 92),Z2831,Z2831⟩,⟨Z3998,(R (R Z7738 u28 28) u92 92),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4328 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4971 u93 93) u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1993 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6452,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4523 u102 102) u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1198,Z5206,Z1198,Z1198⟩,⟨Z2261,(R Z5658 u102 102),Z2261,Z2261⟩,⟨Z3517,(R Z6825 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z478,(R Z4730 u127 127),Z478,Z478⟩,⟨(R u126 Z1539 126),(R Z5319 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2631,(R Z5825 u109 109),Z2631,Z2631⟩,⟨Z3775,Z7258,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z798 80),(R Z4854 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u43 Z1779 43),Z5437,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2876 u127 127),Z6076,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4064,(R (R Z7760 u28 28) u92 92),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4376 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4990 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2033,(R (R Z5573 u93 93) u117 117),Z2033,Z2033⟩,⟨Z3325,(R Z6520 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4551 u102 102) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R Z5230 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5692 u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3568,(R Z6878 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4780 u117 117),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1566,(R Z5344 u109 109),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5846 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3824,(R (R Z7526 u28 28) u92 92),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),Z4889,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z5457 u102 102),Z1831,Z1831⟩,⟨Z2928,Z6168,Z2928,Z2928⟩,Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5010 u102 102),Z1124,Z1124⟩,⟨(R Z2079 u102 102),(R Z5594 u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3372,Z6600,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4645 u109 109) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,(R Z5257 u127 127),Z1296,Z1296⟩,⟨(R u46 Z2456 46),(R (R Z5727 u102 102) u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3619,(R (R Z6982 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z602,(R Z4805 u109 109),Z602,Z602⟩,⟨(R u80 Z1635 80),(R Z5368 u102 102),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2713 116),(R (R Z5865 u117 117) u127 127),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3863,(R (R Z7643 u28 28) u92 92),Z3863,Z3863⟩⟩,⟨⟨(R u84 Z892 84),Z4925,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1863 116),(R Z5493 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2963 121),Z6244,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4292,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R Z4952 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z1929 46),(R (R Z5521 u93 93) u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6392,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4484 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5048,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2207 43),(R Z5639 u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3443,Z6722,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R Z4694 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u92 92),(R Z5302 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5747 u102 102) u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3694,(R Z7141 u108 108),Z3694,Z3694⟩⟩,⟨⟨Z686,(R Z4838 u102 102),Z686,Z686⟩,⟨Z1718,(R Z5419 u93 93),Z1718,Z1718⟩,⟨Z2837,Z6012,Z2837,Z2837⟩,⟨(R Z4006 u102 102),(R (R Z7743 u28 28) u92 92),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4346,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z4975 u93 93) u117 117),Z1027,Z1027⟩,⟨(R u71 Z2007 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3303 126),Z6468,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4528 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z5210,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2299 46),(R (R Z5662 u102 102) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3524,(R (R Z6841 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u106 Z482 106),Z4739,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u126 Z1545 126),(R Z5326 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2637 u52 52),(R Z5829 u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,(R Z7283 u108 108),Z3782,Z3782⟩⟩,⟨⟨(R u80 Z804 80),(R Z4876 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1814,Z5441,Z1814,Z1814⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6100,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4071,(R (R Z7767 u28 28) u92 92),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4399 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z4996,Z1082,Z1082⟩,⟨Z2044,(R (R Z5577 u93 93) u117 117),Z2044,Z2044⟩,⟨Z3331,(R (R Z6544 u28 28) u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4628 u109 109),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),Z5235,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2407 43),(R Z5697 u127 127),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3579,(R Z6913 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z550,Z4787,Z550,Z550⟩,⟨Z1579,(R Z5351 u127 127),Z1579,Z1579⟩,⟨(R u116 Z2700 116),(R Z5851 u127 127),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3829,(R (R Z7568 u28 28) u92 92),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z854 65),(R Z4893 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1841 u52 52),(R Z5461 u102 102),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u57 Z2946 57),Z6188,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4440 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R Z5031 u109 109),Z1128,Z1128⟩,⟨Z2083,(R (R Z5600 u102 102) u109 109),Z2083,Z2083⟩,⟨Z3380,Z6628,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z370 71),Z4650,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5263 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3635,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z618,Z4810,Z618,Z618⟩,⟨(R Z1654 u92 92),(R Z5390 u109 109),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5869 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R Z7656 u108 108),Z3875,Z3875⟩⟩,⟨⟨Z899,Z4931,Z899,Z899⟩,⟨Z1874,(R Z5498 u127 127),Z1874,Z1874⟩,⟨(R u57 Z3020 57),Z6260,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4309 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z950 84),Z4959,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u46 Z1942 46),(R Z5527 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3197 126),(R (R Z6412 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z267,(R Z4498 u117 117),Z267,Z267⟩,⟨(R u71 Z1174 71),(R (R Z5053 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2214 43),(R Z5643 u117 117),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3491,Z6757,Z3491,Z3491⟩⟩,⟨⟨Z446,(R Z4709 u117 117),Z446,Z446⟩,⟨(R Z1392 u92 92),(R Z5306 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5752 u102 102) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R (R Z7217 u28 28) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z716 7),Z4844,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1740 106),(R Z5426 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2848,Z6036,Z2848,Z2848⟩,⟨Z4027,(R (R Z7749 u28 28) u92 92),Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z35,Z4360,Z35,Z35⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3315 u127 127),Z6484,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4535 u102 102),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1209 84),(R Z5218 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2313,(R (R Z5683 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3531,(R (R Z6847 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z487,Z4746,Z487,Z487⟩,⟨Z1555,(R (R Z5332 u93 93) u109 109),Z1555,Z1555⟩,⟨(R u116 Z2646 116),(R (R Z5833 u109 109) u117 117),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3787,Z7337,Z3787,Z3787⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4881 u109 109),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1818,Z5447,Z1818,Z1818⟩,⟨(R u116 Z2910 116),Z6124,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4080 u102 102),(R Z7793 u108 108),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4407 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z2053,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2053,Z2053⟩,⟨Z3339,(R (R Z6560 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4633 u109 109) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5243 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R Z5702 u117 117),Z2425,Z2425⟩,⟨Z3595,Z6924,Z3595,Z3595⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4793,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5357,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5856 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3835,(R (R Z7590 u28 28) u92 92),Z3835,Z3835⟩⟩,⟨⟨Z871,(R Z4897 u127 127),Z871,Z871⟩,⟨(R u116 Z1847 116),(R Z5483 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),Z6204,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4195⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4455 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5035 u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5604 u102 102) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3386,Z6652,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z395 1),(R Z4670 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5285 u109 109),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u57 Z2515 57),(R Z5735 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7018 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z625,(R (R Z4815 u93 93) u102 102),Z625,Z625⟩,⟨(R u1 Z1668 1),(R Z5394 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2813 126),Z5956,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3883,(R (R Z7692 u28 28) u92 92),Z3883,Z3883⟩⟩,⟨⟨(R u84 Z904 84),Z4935,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,(R Z5503 u117 117),Z1888,Z1888⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6276,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4963,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),Z6432,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z287,Z4508,Z287,Z287⟩,⟨Z1186,Z5196,Z1186,Z1186⟩,⟨(R u43 Z2249 43),(R Z5652 u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3501,Z6794,Z3501,Z3501⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4720 u117 117) u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5313 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R Z5820 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3752,(R (R Z7252 u28 28) u92 92),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z723 7),(R Z4848 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1758 106),(R (R Z5430 u93 93) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6056,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4042,(R (R Z7754 u28 28) u92 92),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4371 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),Z4985,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2022 71),(R Z5566 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,Z6504,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z319 71),(R Z4544 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),(R Z5223 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5687,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3550,Z6866,Z3550,Z3550⟩⟩,⟨⟨Z522,(R Z4776 u109 109),Z522,Z522⟩,⟨Z1559,(R Z5338 u93 93),Z1559,Z1559⟩,⟨Z2665,(R (R Z5837 u109 109) u127 127),Z2665,Z2665⟩,⟨Z3805,(R Z7366 u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z817 1),(R Z4885 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z5451,Z1823,Z1823⟩,⟨(R u116 Z2917 116),Z6144,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4093,(R Z7827 u108 108),Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4414 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5006 u102 102),Z1118,Z1118⟩,⟨Z2073,(R Z5590 u109 109),Z2073,Z2073⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),(R Z4637 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5251,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z5706 u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3614,Z6931,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z577 80),(R Z4799 u93 93),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5362 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2709 116),(R Z5861 u127 127),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3859,(R (R Z7594 u28 28) u92 92),Z3859,Z3859⟩⟩,⟨⟨Z884,Z4901,Z884,Z884⟩,⟨(R u116 Z1854 116),Z5488,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2959 121),(R Z6220 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4208⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4460,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1145 7),Z5039,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5625 u109 109),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3415,Z6672,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z404 1),(R Z4679 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1341,(R Z5289 u109 109),Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R (R Z5739 u102 102) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R (R Z7097 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨Z652,Z4826,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5402 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,Z5976,Z2826,Z2826⟩,⟨Z3983,(R Z7727 u108 108),Z3983,Z3983⟩⟩,⟨⟨Z908,Z4939,Z908,Z908⟩,⟨Z1897,(R Z5509 u93 93),Z1897,Z1897⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6352,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4288,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨Z1925,(R (R Z5517 u93 93) u117 117),Z1925,Z1925⟩,⟨Z3071,Z6376,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4468 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5044,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2198 43),(R (R Z5631 u109 109) u127 127),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3428,(R Z6700 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R Z4691 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5299 u117 117),Z1378,Z1378⟩,⟨(R Z2556 u117 117),(R Z5744 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R Z7132 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z679 80),(R Z4834 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),(R Z5411 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2833,Z5996,Z2833,Z2833⟩,⟨Z3999,(R (R Z7740 u28 28) u92 92),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4340 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4972 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1995 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6456 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4524 u102 102) u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1202,(R Z5207 u127 127),Z1202,Z1202⟩,⟨Z2262,(R (R Z5659 u102 102) u117 117),Z2262,Z2262⟩,⟨Z3519,(R Z6835 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u106 Z479 106),(R Z4732 u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u126 Z1541 126),Z5320,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R Z5826 u109 109),Z2632,Z2632⟩,⟨Z3776,(R Z7268 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4855 u102 102) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨(R (R Z2877 u117 117) u127 127),Z6080,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4067 u93 93),(R (R Z7762 u28 28) u92 92),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4390 u93 93) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z4991 u102 102),Z1076,Z1076⟩,⟨Z2036,(R Z5574 u93 93),Z2036,Z2036⟩,⟨Z3326,Z6524,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R Z4623 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1226 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,Z5693,Z2401,Z2401⟩,⟨Z3570,(R Z6880 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4782,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1568,Z5346,Z1568,Z1568⟩,⟨(R u116 Z2697 116),(R Z5847 u117 117),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3826,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z843 65),(R Z4890 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5458 u102 102),Z1833,Z1833⟩,⟨(R u57 Z2939 57),Z6172,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4426 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R (R Z5011 u102 102) u127 127),Z1125,Z1125⟩,⟨(R Z2080 u102 102),Z5595,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3373,Z6604,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4646 u109 109) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5260 u102 102) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2459,(R (R (R Z5728 u102 102) u109 109) u117 117),Z2459,Z2459⟩,⟨Z3620,(R (R Z6993 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z606,Z4807,Z606,Z606⟩,⟨(R u80 Z1640 80),(R (R Z5369 u102 102) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2735,Z5866,Z2735,Z2735⟩,⟨Z3864,(R (R Z7645 u28 28) u92 92),Z3864,Z3864⟩⟩,⟨⟨(R u84 Z894 84),(R Z4926 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1866 u108 108),Z5494,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6248,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4294,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z4954,Z943,Z943⟩,⟨Z1931,(R (R Z5524 u93 93) u109 109),Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6400,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4486,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5050 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2210 43),Z5640,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3446,(R Z6727 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u92 92),(R Z5303 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7154 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z689 80),(R Z4841 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1724,(R (R Z5420 u93 93) u102 102),Z1724,Z1724⟩,⟨Z2838,(R Z6016 u108 108),Z2838,Z2838⟩,⟨(R Z4017 u109 109),(R (R (R Z7744 u28 28) u92 92) u108 108),(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4350,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z4976 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3304 126),Z6472,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4530 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1206,(R Z5211 u102 102),Z1206,Z1206⟩,⟨(R u46 Z2300 46),(R Z5680 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3527,(R (R Z6843 u28 28) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u106 Z484 106),(R Z4740 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1546 126),(R Z5327 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2638 u52 52),(R Z5830 u109 109),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3783,(R Z7289 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4877 u109 109),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R Z1815 u107 107),(R Z5442 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6104,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4072,(R Z7778 u108 108),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4400 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z4997,Z1088,Z1088⟩,⟨Z2046,(R Z5578 u93 93),Z2046,Z2046⟩,⟨Z3333,(R (R Z6548 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z334,(R Z4630 u109 109),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5236 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2411,(R Z5698 u117 117),Z2411,Z2411⟩,⟨Z3589,Z6919,Z3589,Z3589⟩⟩,⟨⟨Z555,(R Z4788 u102 102),Z555,Z555⟩,⟨Z1584,(R Z5352 u102 102),Z1584,Z1584⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5852 u127 127),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3830,(R (R Z7578 u28 28) u92 92),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z856 65),(R Z4894 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u52 52),(R (R Z5463 u102 102) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2947 57),Z6192,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z141,Z4447,Z141,Z141⟩,⟨Z1129,(R (R Z5032 u109 109) u117 117),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5601 u102 102),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3382,Z6632,Z3382,Z3382⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨Z1322,(R (R Z5264 u102 102) u117 117),Z1322,Z1322⟩,⟨Z2507,(R Z5732 u102 102),Z2507,Z2507⟩,⟨Z3641,(R (R Z6998 u28 28) u92 92),Z3641,Z3641⟩⟩,⟨⟨Z620,(R Z4812 u127 127),Z620,Z620⟩,⟨Z1659,(R Z5391 u109 109),Z1659,Z1659⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5870 u117 117) u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3880,Z7659,Z3880,Z3880⟩⟩,⟨⟨(R u84 Z901 84),Z4932,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,(R Z5499 u117 117),Z1876,Z1876⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6264,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R Z4249 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4310 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),Z4960,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R (R Z5528 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3199 126),Z6416,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z268,(R Z4500 u117 117),Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5055 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2215 43),(R Z5646 u127 127),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3493,(R Z6760 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z452,(R Z4712 u117 117),Z452,Z452⟩,⟨Z1393,(R Z5307 u117 117),Z1393,Z1393⟩,⟨Z2596,(R Z5817 u109 109),Z2596,Z2596⟩,⟨Z3742,Z7235,Z3742,Z3742⟩⟩,⟨⟨(R u7 Z719 7),(R Z4845 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1746 106),(R (R Z5427 u93 93) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2849,Z6040,Z2849,Z2849⟩,⟨Z4030,(R (R (R Z7750 u28 28) u92 92) u108 108),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z4980 u102 102),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R (R Z5563 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z6492,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4539 u102 102) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,Z5219,Z1212,Z1212⟩,⟨(R Z2321 u61 61),(R Z5684 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,(R Z6852 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u43 Z503 43),(R Z4747 u117 117),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1556,(R Z5333 u93 93),Z1556,Z1556⟩,⟨(R u116 Z2647 116),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3789,(R (R Z7356 u28 28) u92 92),Z3789,Z3789⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z4882 u109 109) u127 127),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨(R u116 Z2911 116),Z6128,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4090 u109 109),(R Z7808 u108 108),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5001 u127 127),Z1105,Z1105⟩,⟨Z2055,(R (R Z5585 u93 93) u127 127),Z2055,Z2055⟩,⟨Z3341,(R (R Z6568 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4634 u109 109) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R Z5246 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),(R Z5703 u117 117),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4794,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5358,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2706 116),(R Z5857 u117 117),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3837,(R (R Z7591 u28 28) u92 92),Z3837,Z3837⟩⟩,⟨⟨Z873,(R Z4898 u117 117),Z873,Z873⟩,⟨Z1848,(R (R Z5484 u109 109) u117 117),Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6208,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4196⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4456 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5605 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3388,Z6656,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z396 1),(R Z4671 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5286 u109 109),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u57 Z2516 57),(R Z5736 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R (R Z7043 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4818 u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5395 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z5960,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3884,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3884,Z3884⟩⟩,⟨⟨(R u84 Z905 84),(R Z4936 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R (R Z5505 u117 117) u127 127),Z1893,Z1893⟩,⟨(R u57 Z3031 57),(R Z6280 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4965 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1987 7),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6436 u108 108),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z290,(R Z4510 u127 127),Z290,Z290⟩,⟨Z1191,(R Z5197 u102 102),Z1191,Z1191⟩,⟨(R u43 Z2250 43),(R (R Z5655 u102 102) u109 109),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3503,Z6795,Z3503,Z3503⟩⟩,⟨⟨(R u106 Z470 106),Z4722,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5314,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R Z5821 u109 109),Z2613,Z2613⟩,⟨Z3754,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4851 u102 102) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u102 102),Z5431,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6060,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4046 u127 127),(R (R (R Z7755 u28 28) u92 92) u108 108),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4372 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),Z4986,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z5567 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,Z6508,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R Z4546 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5688,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3563,(R Z6870 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z540 u79 79),Z4777,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1560,(R (R Z5339 u93 93) u127 127),Z1560,Z1560⟩,⟨(R u116 Z2693 116),(R Z5839 u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3806,(R Z7379 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z819 1),Z4886,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨Z2920,Z6148,Z2920,Z2920⟩,⟨Z4095,(R Z7829 u108 108),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5007 u102 102),Z1119,Z1119⟩,⟨Z2074,Z5591,Z2074,Z2074⟩,⟨Z3355,Z6584,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4640 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1276 121),Z5252,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R Z5707 u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3615,(R (R Z6961 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u80 Z583 80),Z4800,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5365 u102 102) u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5862 u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3860,(R (R Z7596 u28 28) u92 92),Z3860,Z3860⟩⟩,⟨⟨(R Z885 u20 20),(R Z4902 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 Z1856 116),Z5489,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2960 121),Z6224,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z189,Z4462,Z189,Z189⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5626 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3417,(R Z6676 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z405 1),Z4682,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R (R Z5291 u109 109) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z5740 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,Z7107,Z3658,Z3658⟩⟩,⟨⟨Z657,(R Z4827 u102 102),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5403,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,Z5980,Z2827,Z2827⟩,⟨Z3986,(R (R Z7733 u28 28) u92 92),Z3986,Z3986⟩⟩,⟨⟨Z909,Z4940,Z909,Z909⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5510 u93 93) u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3046 121),Z6356,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4271 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4290,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z4949,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1926 46),(R Z5519 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6380,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4470 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5046 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2204 43),Z5633,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3437,Z6708,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z424 65),(R Z4692 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5300,Z1384,Z1384⟩,⟨Z2560,(R Z5745 u102 102),Z2560,Z2560⟩,⟨Z3690,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u80 Z680 80),Z4835,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,(R Z5413 u117 117),Z1712,Z1712⟩,⟨Z2834,Z6004,Z2834,Z2834⟩,⟨Z4002,(R (R Z7741 u28 28) u92 92),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4973 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1996 7),(R (R Z5539 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),Z6460,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4525 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1203 u20 20),(R Z5208 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2296 46),(R Z5660 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3521,(R (R Z6839 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z480,Z4735,Z480,Z480⟩,⟨(R u126 Z1542 126),Z5321,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2634 u52 52),(R (R Z5827 u109 109) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,(R Z7274 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u80 Z800 80),(R Z4856 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1797,(R Z5439 u117 117),Z1797,Z1797⟩,⟨Z2878,Z6084,Z2878,Z2878⟩,⟨(R Z4068 u93 93),(R (R (R Z7763 u28 28) u92 92) u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4392 u93 93) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R Z4994 u109 109),Z1077,Z1077⟩,⟨Z2041,(R Z5575 u93 93),Z2041,Z2041⟩,⟨Z3327,Z6532,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z329 71),(R Z4624 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,(R Z5232 u93 93),Z1232,Z1232⟩,⟨(R u43 Z2402 43),(R Z5694 u117 117),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3572,(R (R Z6891 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z546,(R Z4783 u127 127),Z546,Z546⟩,⟨Z1569,Z5347,Z1569,Z1569⟩,⟨(R u116 Z2698 116),(R (R Z5849 u117 117) u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3827,(R (R Z7528 u28 28) u92 92),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z847 65),Z4891,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z5459 u102 102),Z1836,Z1836⟩,⟨(R u57 Z2941 57),Z6180,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4428 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R Z5029 u109 109),Z1126,Z1126⟩,⟨Z2081,Z5596,Z2081,Z2081⟩,⟨Z3375,(R Z6616 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4647 u109 109) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5261 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u80 Z2489 80),(R (R Z5729 u102 102) u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3632,(R (R Z6995 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z609,Z4808,Z609,Z609⟩,⟨(R u80 Z1642 80),(R Z5370 u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2738,(R Z5867 u127 127),Z2738,Z2738⟩,⟨Z3866,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3866,Z3866⟩⟩,⟨⟨Z895,(R Z4929 u109 109),Z895,Z895⟩,⟨Z1871,(R Z5495 u117 117),Z1871,Z1871⟩,⟨Z3018,Z6252,Z3018,Z3018⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4303,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z4955 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,(R Z5525 u93 93),Z1937,Z1937⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),Z6404,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5051 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2212 43),Z5641,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3488,(R (R Z6738 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z440,(R Z4706 u127 127),Z440,Z440⟩,⟨(R Z1390 u92 92),Z5304,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5750 u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3716,(R (R Z7178 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u80 Z692 80),Z4842,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1728,(R (R Z5423 u93 93) u109 109),Z1728,Z1728⟩,⟨Z2839,Z6020,Z2839,Z2839⟩,⟨(R Z4020 u109 109),(R (R Z7747 u28 28) u92 92),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4356 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R Z4977 u93 93),Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R (R Z5560 u93 93) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3305 126),Z6476,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4531 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),Z5215,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2304 46),(R Z5681 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3528,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u106 Z485 106),(R Z4743 u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1553,(R Z5328 u93 93),Z1553,Z1553⟩,⟨(R u116 Z2642 116),(R (R Z5831 u109 109) u127 127),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3784,(R (R Z7322 u28 28) u92 92),Z3784,Z3784⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z4879 u109 109) u117 117),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z1816 u107 107),(R Z5443 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6108,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4074,(R Z7783 u108 108),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4402 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4998 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,(R (R Z5580 u93 93) u127 127),Z2047,Z2047⟩,⟨Z3335,(R (R Z6552 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R Z4631 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5239 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2413 43),Z5699,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3591,Z6920,Z3591,Z3591⟩⟩,⟨⟨Z561,(R Z4791 u109 109),Z561,Z561⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5355 u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5853 u117 117),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3832,(R (R Z7588 u28 28) u92 92),Z3832,Z3832⟩⟩,⟨⟨Z859,Z4895,Z859,Z859⟩,⟨(R Z1843 u52 52),(R Z5481 u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6196 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4450,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5033 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5602 u102 102),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3384,Z6636,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z5266 u102 102),Z1331,Z1331⟩,⟨(R u57 Z2509 57),(R Z5733 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7005 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z621,(R Z4813 u93 93),Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5392 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5871 u117 117) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R Z7682 u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z902 84),(R Z4933 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z5500,Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z6268,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4314 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z4961,Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z5529 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),Z6424,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z269,Z4502,Z269,Z269⟩,⟨Z1177,Z5193,Z1177,Z1177⟩,⟨(R u43 Z2247 43),(R Z5647 u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3498,Z6761,Z3498,Z3498⟩⟩,⟨⟨Z454,(R Z4716 u117 117),Z454,Z454⟩,⟨Z1461,(R (R Z5309 u117 117) u127 127),Z1461,Z1461⟩,⟨(R u116 Z2599 116),(R Z5818 u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3743,(R (R Z7248 u28 28) u92 92),Z3743,Z3743⟩⟩,⟨⟨(R u7 Z720 7),Z4846,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1752 106),(R Z5428 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2850,Z6048,Z2850,Z2850⟩,⟨Z4038,(R (R Z7751 u28 28) u92 92),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4366 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R Z4983 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R (R Z5564 u93 93) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R (R Z6496 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4540 u102 102) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z5221 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5685 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3546,Z6858,Z3546,Z3546⟩⟩,⟨⟨(R u43 Z509 43),Z4768,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1557,(R Z5334 u93 93),Z1557,Z1557⟩,⟨(R u116 Z2649 116),(R Z5835 u109 109),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3801,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3801,Z3801⟩⟩,⟨⟨Z811,Z4883,Z811,Z811⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨Z2914,(R (R Z6132 u28 28) u92 92),Z2914,Z2914⟩,⟨(R Z4091 u109 109),(R Z7823 u108 108),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4411 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5004 u102 102) u109 109),Z1108,Z1108⟩,⟨Z2061,(R (R Z5586 u93 93) u127 127),Z2061,Z2061⟩,⟨Z3351,Z6572,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4635 u109 109) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R Z5247 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R Z5704 u117 117) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z573 80),Z4796,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5360,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5858 u117 117),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3854,(R (R Z7592 u28 28) u92 92),Z3854,Z3854⟩⟩,⟨⟨Z882,(R Z4899 u117 117),Z882,Z882⟩,⟨(R u116 Z1850 116),(R Z5485 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2957 121),Z6212,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4458,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2171 106),(R Z5606 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3390,(R Z6660 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R Z4672 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u122 122),(R Z5287 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2518 57),(R (R Z5737 u102 102) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7083,Z3651,Z3651⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4820 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5396 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z5964,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3886,(R (R Z7694 u28 28) u92 92),Z3886,Z3886⟩⟩,⟨⟨(R u84 Z906 84),Z4937,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,(R Z5507 u127 127),Z1894,Z1894⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6284,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,Z4265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4967 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1990 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,Z6440,Z3231,Z3231⟩⟩,⟨⟨Z294,(R (R Z4521 u102 102) u109 109),Z294,Z294⟩,⟨Z1196,(R Z5200 u109 109),Z1196,Z1196⟩,⟨(R u43 Z2251 43),(R Z5656 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3505,(R (R Z6808 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u106 Z473 106),Z4724,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5315,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2625,(R (R Z5822 u109 109) u127 127),Z2625,Z2625⟩,⟨Z3756,(R (R Z7254 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u80 Z796 80),(R Z4852 u102 102),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1765,(R Z5432 u102 102),Z1765,Z1765⟩,⟨(R Z2874 u117 117),(R (R Z6064 u28 28) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4048 u127 127),(R (R Z7756 u28 28) u92 92),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4374 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2024,(R (R Z5568 u93 93) u117 117),Z2024,Z2024⟩,⟨Z3322,Z6512,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),(R Z4547 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5227 u93 93) u109 109),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5689 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3564,(R Z6874 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4778,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1563,Z5340,Z1563,Z1563⟩,⟨(R u116 Z2694 116),Z5840,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3821,(R (R Z7491 u28 28) u92 92),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z823 1),Z4887,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z5453 u127 127),Z1827,Z1827⟩,⟨(R u116 Z2921 116),Z6152,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4098,(R Z7843 u108 108),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4418 u93 93) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5008 u102 102) u117 117),Z1121,Z1121⟩,⟨(R Z2077 u102 102),Z5592,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3357,(R Z6588 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),(R Z4643 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z5253,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R (R Z5725 u102 102) u109 109),Z2454,Z2454⟩,⟨Z3616,(R (R Z6972 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4801,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5366 u102 102),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5863 u117 117),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3861,(R Z7627 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R Z887 u20 20),(R Z4903 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1857,(R Z5490 u117 117),Z1857,Z1857⟩,⟨(R u121 Z2961 121),Z6232,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4212 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4465 u127 127),Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z5041 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5627 u109 109),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3422,Z6680,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5292,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R Z5741 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R (R Z7128 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u46 Z659 46),(R Z4830 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1698 65),Z5405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2828,Z5984,Z2828,Z2828⟩,⟨Z3990,(R (R Z7734 u28 28) u92 92),Z3990,Z3990⟩⟩,⟨⟨Z910,(R Z4941 u102 102),Z910,Z910⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5513 u93 93) u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z6360,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4284 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4291,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),(R Z4951 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,(R (R Z5520 u93 93) u127 127),Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6384,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4472 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5047 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2206 43),(R Z5634 u117 117),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3441,Z6720,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R Z4693 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,Z5301,Z1385,Z1385⟩,⟨Z2570,(R (R Z5746 u102 102) u127 127),Z2570,Z2570⟩,⟨Z3691,(R (R Z7134 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z683,(R Z4837 u127 127),Z683,Z683⟩,⟨Z1715,(R Z5416 u127 127),Z1715,Z1715⟩,⟨Z2836,Z6008,Z2836,Z2836⟩,⟨Z4004,(R (R Z7742 u28 28) u92 92),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4345,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z4974 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z5540 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),Z6464,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4527 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1204 u20 20),Z5209,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2297 46),(R Z5661 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3522,(R (R Z6840 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u106 Z481 106),(R Z4737 u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u126 Z1544 126),Z5324,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2635 u52 52),(R (R Z5828 u109 109) u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,Z7277,Z3780,Z3780⟩⟩,⟨⟨(R u80 Z803 80),(R Z4857 u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1813 u107 107),Z5440,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2888,Z6092,Z2888,Z2888⟩,⟨Z4070,(R (R (R Z7765 u28 28) u92 92) u108 108),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4396 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z4995,Z1079,Z1079⟩,⟨Z2042,(R (R Z5576 u93 93) u127 127),Z2042,Z2042⟩,⟨Z3328,(R (R Z6536 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z332 71),(R Z4627 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5234 u93 93) u127 127),Z1235,Z1235⟩,⟨Z2404,Z5696,Z2404,Z2404⟩,⟨Z3575,(R (R Z6907 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z548,(R Z4785 u93 93),Z548,Z548⟩,⟨Z1574,Z5349,Z1574,Z1574⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5850,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3828,Z7538,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z849 65),Z4892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),(R (R Z5460 u102 102) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2945 57),Z6184,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4438 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R Z5030 u109 109),Z1127,Z1127⟩,⟨(R Z2082 u102 102),(R Z5597 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3378,Z6620,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4648 u109 109) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5262 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u80 Z2500 80),(R (R Z5730 u102 102) u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3633,(R (R Z6996 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z615,(R Z4809 u117 117),Z615,Z615⟩,⟨(R u80 Z1646 80),(R (R Z5372 u102 102) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5868 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R (R Z7649 u28 28) u92 92),Z3868,Z3868⟩⟩,⟨⟨Z897,Z4930,Z897,Z897⟩,⟨Z1873,Z5496,Z1873,Z1873⟩,⟨(R u57 Z3019 57),(R (R Z6256 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z948 84),(R Z4958 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1939 46),(R Z5526 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3195 126),Z6408,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z247,Z4494,Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5052 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2213 43),(R Z5642 u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3489,(R (R Z6754 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z443,(R Z4707 u127 127),Z443,Z443⟩,⟨(R Z1391 u92 92),Z5305,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5751 u102 102) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3719,(R Z7184 u108 108),Z3719,Z3719⟩⟩,⟨⟨(R Z703 u110 110),Z4843,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1734 u42 42),(R Z5425 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2842,Z6028,Z2842,Z2842⟩,⟨Z4026,(R (R Z7748 u28 28) u92 92),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R (R Z4978 u93 93) u127 127),Z1041,Z1041⟩,⟨(R u71 Z2013 71),(R (R Z5561 u93 93) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z6480 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4532 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1208 u20 20),Z5216,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2310,(R Z5682 u109 109),Z2310,Z2310⟩,⟨Z3530,(R (R Z6845 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u106 Z486 106),Z4745,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1554,(R (R Z5329 u93 93) u102 102),Z1554,Z1554⟩,⟨(R u116 Z2645 116),(R (R Z5832 u109 109) u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3786,(R (R Z7333 u28 28) u92 92),Z3786,Z3786⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4880 u109 109),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1817 u107 107),(R Z5446 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2905 116),Z6120,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4076,(R Z7787 u108 108),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4406 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4999,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,(R (R Z5581 u93 93) u117 117),Z2052,Z2052⟩,⟨Z3337,(R (R (R Z6556 u28 28) u92 92) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z337 7),(R Z4632 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z5242,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2417,(R Z5701 u127 127),Z2417,Z2417⟩,⟨Z3594,(R (R Z6922 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4792,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5356,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2703 116),Z5855,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3833,(R (R Z7589 u28 28) u92 92),Z3833,Z3833⟩⟩,⟨⟨Z864,Z4896,Z864,Z864⟩,⟨Z1845,(R Z5482 u109 109),Z1845,Z1845⟩,⟨(R u121 Z2954 121),Z6200,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4191⟩⟩,⟨⟨⟨Z163,(R Z4453 u117 117),Z163,Z163⟩,⟨(R u7 Z1135 7),(R Z5034 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5603 u102 102),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3385,Z6644,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5267 u102 102) u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u57 Z2512 57),(R (R Z5734 u102 102) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7008,Z3644,Z3644⟩⟩,⟨⟨Z623,(R Z4814 u93 93),Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R Z5393 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2809 126),(R Z5872 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3882,(R (R Z7690 u28 28) u92 92),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z903 84),Z4934,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,(R Z5502 u127 127),Z1885,Z1885⟩,⟨(R u57 Z3029 57),Z6272,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R Z4962 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R Z5530 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),Z6428,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z270,Z4506,Z270,Z270⟩,⟨Z1182,(R Z5194 u93 93),Z1182,Z1182⟩,⟨(R u43 Z2248 43),(R (R Z5649 u117 117) u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3500,(R Z6775 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4719 u117 117) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1464,(R Z5311 u127 127),Z1464,Z1464⟩,⟨(R u116 Z2602 116),(R (R Z5819 u109 109) u117 117),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3750,(R (R Z7250 u28 28) u92 92),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z722 7),Z4847,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1753 106),(R Z5429 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2851,Z6052,Z2851,Z2851⟩,⟨Z4039,(R (R Z7753 u28 28) u92 92),Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4368 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z4984,Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z6500,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),(R Z4543 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R Z5222 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5686 u109 109) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3547,(R Z6859 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z514,Z4772,Z514,Z514⟩,⟨Z1558,(R Z5335 u93 93),Z1558,Z1558⟩,⟨Z2658,(R (R Z5836 u109 109) u127 127),Z2658,Z2658⟩,⟨Z3803,(R (R Z7359 u28 28) u92 92),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z814 1),Z4884,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5450 u117 117),Z1822,Z1822⟩,⟨(R u116 Z2916 116),Z6136,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4092 u109 109),Z7824,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4412 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5005 u102 102),Z1112,Z1112⟩,⟨Z2064,(R Z5587 u102 102),Z2064,Z2064⟩,⟨Z3352,Z6576,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4636 u109 109) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5250 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5705,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3613,(R Z6928 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z574,(R Z4798 u127 127),Z574,Z574⟩,⟨Z1606,Z5361,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z5859 u117 117) u127 127),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3858,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z883,(R (R Z4900 u117 117) u127 127),Z883,Z883⟩,⟨Z1851,(R (R Z5487 u109 109) u127 127),Z1851,Z1851⟩,⟨(R u121 Z2958 121),Z6216,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4204⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4459,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),(R Z5038 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5607 u102 102) u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3412,Z6664,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z401 1),Z4674,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5288 u109 109) u117 117),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u57 Z2524 57),(R Z5738 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3653,Z7084,Z3653,Z3653⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4825 u93 93) u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z5968,Z2825,Z2825⟩,⟨Z3982,Z7704,Z3982,Z3982⟩⟩,⟨⟨Z907,(R Z4938 u93 93),Z907,Z907⟩,⟨Z1895,(R Z5508 u127 127),Z1895,Z1895⟩,⟨(R u57 Z3033 57),Z6292,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4326 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4968 u93 93) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1992 7),(R (R Z5536 u93 93) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6448,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4522 u102 102) u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1197,Z5203,Z1197,Z1197⟩,⟨(R u43 Z2252 43),(R Z5657 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3506,Z6818,Z3506,Z3506⟩⟩,⟨⟨(R u106 Z476 106),(R Z4727 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5316 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2626,(R (R Z5824 u109 109) u117 117),Z2626,Z2626⟩,⟨Z3763,(R (R Z7256 u28 28) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u80 Z797 80),(R Z4853 u102 102),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u43 Z1773 43),(R Z5435 u109 109),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6068,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4062,(R (R (R Z7759 u28 28) u92 92) u108 108),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4375 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4988,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2030,(R Z5569 u93 93),Z2030,Z2030⟩,⟨Z3323,Z6516,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),(R Z4548 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z5228 u93 93),Z1224,Z1224⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5691,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3566,Z6875,Z3566,Z3566⟩⟩,⟨⟨(R Z543 u107 107),Z4779,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1564,(R Z5341 u102 102),Z1564,Z1564⟩,⟨(R u116 Z2695 116),(R Z5842 u127 127),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3823,(R (R Z7502 u28 28) u92 92),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z825 1),(R Z4888 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R (R Z5456 u102 102) u109 109),Z1829,Z1829⟩,⟨(R u116 Z2923 116),Z6160,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4420 u93 93) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z5009 u102 102),Z1123,Z1123⟩,⟨(R Z2078 u102 102),Z5593,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4644 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1288,Z5256,Z1288,Z1288⟩,⟨(R u46 Z2455 46),(R (R Z5726 u102 102) u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3617,Z6976,Z3617,Z3617⟩⟩,⟨⟨Z599,(R Z4802 u102 102),Z599,Z599⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5367 u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5864 u117 117),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3862,(R (R Z7633 u28 28) u92 92),Z3862,Z3862⟩⟩,⟨⟨(R u84 Z891 84),Z4922,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 Z1860 116),Z5491,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2962 121),Z6240,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5042,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2194 43),(R (R Z5628 u109 109) u117 117),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3425,Z6688,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5295,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7129 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u46 Z661 46),Z4832,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1700 65),(R Z5407 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,Z5988,Z2830,Z2830⟩,⟨(R Z3995 u93 93),(R (R (R Z7737 u28 28) u92 92) u108 108),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩,⟨⟨Z915,(R Z4944 u109 109),Z915,Z915⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5515 u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R (R Z6364 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4285⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31869 ok31869)
