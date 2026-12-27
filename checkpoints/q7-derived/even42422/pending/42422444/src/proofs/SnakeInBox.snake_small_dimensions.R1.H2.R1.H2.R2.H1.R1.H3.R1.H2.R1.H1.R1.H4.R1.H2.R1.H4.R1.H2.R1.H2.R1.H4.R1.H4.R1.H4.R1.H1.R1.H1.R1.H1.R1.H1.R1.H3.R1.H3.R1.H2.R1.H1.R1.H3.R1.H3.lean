import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144034161448697946) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 134702523695130) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 972868785957175334) (lf 3350935) (lf 3350935))) (node (node (lf 1400971) (lf 123151745466392) (lf 1400971) (lf 1400971)) (node (lf 9224227824150619963546) (lf 8486403096093294919738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 138001863278660) (lf 69825364451415) (lf 69825364451415)) (lf 3227975)) (node (node (lf 1677910037) (lf 1144030862041055272) (lf 1677910037) (lf 1677910037)) (node (lf 117111478853765) (lf 1026937269984608340) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007335) (lf 7453367386077380771848) (lf 15504007335) (lf 15504007335)) (lf 3473789)) (node (node (lf 12013887651) (lf 12214517814) (lf 12013887651) (lf 12013887651)) (node (lf 14832672909) (lf 1130511267736879112) (lf 14832672909) (lf 14832672909)) (node (lf 2040053) (lf 6051225692985136201750) (lf 2040053) (lf 2040053)) (lf 15436144742))) (node (node (node (lf 1335435) (lf 126450682626072) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 8633913996089433210934) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1103490771363348516) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 118759604551760) (lf 3260687) (lf 3260687))) (node (node (lf 1695879) (lf 954857684640038952) (lf 1695879) (lf 1695879)) (node (lf 140200686117051) (lf 9371981919621785370682) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338141) (lf 7305541231908302716936) (lf 6510338141) (lf 6510338141)) (lf 3359063)) (node (node (lf 120409073901723) (lf 1144039658134208552) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486430125394151096454) (lf 1035947767908483158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 972852293282758664) (lf 59930564976683) (lf 59930564976683)) (lf 105562176487448)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972615) (lf 1130494775330652172) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 891795196571336726) (lf 16712130743) (lf 16712130743)) (lf 1008906381149601846))) (node (node (node (lf 10000375941) (lf 15704342552) (lf 10000375941) (lf 10000375941)) (node (lf 105015642742935) (lf 8412670160794827784246) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 134701315325990) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 972885278631592004) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 954863182198259752) (lf 1812127763) (lf 1812127763)) (node (lf 12953575609) (lf 9371954901322555981888) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 675614716265152520) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 516127) (lf 139649520484396) (lf 516127) (lf 516127)) (node (lf 57729796874309) (lf 8634085152666482901082) (lf 57729796874309) (lf 57729796874309)) (node (lf 2089191) (lf 828755799320117260) (lf 2089191) (lf 2089191)) (lf 100064886702120)) (node (node (lf 1333122667058085924) (lf 125357748158536) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14698569875) (lf 1130494775867523092) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 891797395594592282) (lf 1040507) (lf 1040507)) (lf 1144016569262653498))) (node (node (node (lf 40134926082057) (lf 1116998268757737496) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 9371972910223507357750) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 16443179088) (lf 6510321755) (lf 6510321755)) (lf 3522871)) (node (node (lf 14228299922) (lf 1026926274868150312) (lf 14228299922) (lf 14228299922)) (node (lf 1613893) (lf 1035937872303800392) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 747672310303211528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424627)) (node (node (lf 794689) (lf 8633977040986658373676) (lf 794689) (lf 794689)) (node (lf 118760746303624) (lf 9150639028225121796196) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007251) (lf 7969687075554907602964) (lf 2007251) (lf 2007251)) (lf 12214919222)) (node (node (lf 1417261) (lf 15435874390) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1130494776001740822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455329837244) (lf 90166933454884) (lf 137455329837244) (lf 137455329837244)) (lf 1053958870366240852)))) (node (node (node (node (lf 548883) (lf 1117015862219309152) (lf 548883) (lf 548883)) (node (lf 1581229) (lf 136354877866086) (lf 1581229) (lf 1581229)) (node (lf 53332287348761) (lf 1130512368456482842) (lf 53332287348761) (lf 53332287348761)) (node (lf 3383707) (lf 891806191687614506) (lf 3383707) (lf 3383707))) (node (node (lf 9731940485) (lf 139646433148952) (lf 9731940485) (lf 9731940485)) (node (lf 12685107373) (lf 1008908577555529786) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195679) (lf 138001997496390) (lf 123710025195679) (lf 123710025195679)) (lf 3195211)) (node (node (lf 5972893719) (lf 126450683002920) (lf 5972893719) (lf 5972893719)) (node (lf 15369543813) (lf 8265123246295321624660) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 882780300735184904) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707)) (node (node (lf 55528357437477) (lf 126456051843126) (lf 55528357437477) (lf 55528357437477)) (node (lf 120959836651660) (lf 137997836746760) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523817079) (lf 828752501456273430) (lf 8523817079) (lf 8523817079)) (lf 16644104312))) (node (node (node (lf 1597603) (lf 94563771711512) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 864791189785149494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 137999715794980) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227927) (lf 122058139566174) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 13422362664) (lf 1140957193) (lf 1140957193)) (node (lf 105015911309471) (lf 8412616123096857378880) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288977) (lf 6124985639985762959368) (lf 6510288977) (lf 6510288977)) (lf 3227993)) (node (node (lf 981886983952621706) (lf 100067101294636) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1646665) (lf 1026943867054456918) (lf 1646665) (lf 1646665)) (node (lf 13355992207901063725098) (lf 7969660049559096819724) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 9328836632)) (node (node (lf 88859811120685952419553286) (lf 12885606464) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1513254010252492816) (lf 1130507969470382092) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1144050661371723958) (lf 972859989864153110) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1035927979182309430))) (node (node (node (lf 13221666949) (lf 954863182198259736) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 1008906378532274230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1130507971483648042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457321) (lf 108858631127110) (lf 3457321) (lf 3457321))) (node (node (lf 12013707411) (lf 1053942375476805672) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 9371999937318829768768) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 828747002958528520) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 4228112407) (lf 8264961094718503436332) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 9150621008329054142554) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114652879) (lf 76972793921548) (lf 17114652879) (lf 17114652879)) (lf 116557292929064)) (node (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 1130507970007253012) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 999883786651680794) (lf 2089211) (lf 2089211)) (lf 1008911878707740736))) (node (node (node (lf 79791760605869320014209030) (lf 981894675969933336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11585104751532957909018) (lf 7379562422871689527354) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794717) (lf 138003608961118) (lf 794717) (lf 794717)) (lf 3473723)) (node (node (lf 1237015) (lf 954873077803057192) (lf 1237015) (lf 1237015)) (node (lf 11953868501719538221060) (lf 8265123239698251857992) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 125909316706469) (lf 765686710423339016) (lf 125909316706469) (lf 125909316706469)) (lf 3408249)) (node (node (lf 2617548835) (lf 981879282807259180) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 137999045009434) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635)) (lf 12886040640)) (node (node (lf 1351139264859242508) (lf 123159932829786) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48934106587159) (lf 1130507970141470742) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884832141374) (lf 882806693175001126) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 123154362794070)))) (node (node (node (node (lf 1138821) (lf 1117021359777448042) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 139654620758136) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 134700510019610) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 104465953521726) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244535) (lf 8265123232001670463546) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 1130525565817438282) (lf 140202699612319) (lf 140202699612319)) (lf 3244369)) (node (node (lf 48929945329673) (lf 1117012562409111592) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687899719) (lf 8486511196778003169364) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 8191246156226359771144) (lf 66527500755017) (lf 66527500755017)) (lf 3539327)) (node (node (lf 94569074278532) (lf 105565599039546) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 134699302060040) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8191102048734865047574) (lf 8523800679) (lf 8523800679)) (lf 837769595577647158))) (node (node (node (lf 2483101701) (lf 12885426200) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 8486367065097252634678) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 1130496976098770982) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522841) (lf 891820483728162884) (lf 3522841) (lf 3522841))) (node (node (lf 5435957257) (lf 15033172008) (lf 5435957257) (lf 5435957257)) (node (lf 1144019871287689398) (lf 954868679890862144) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101313244) (lf 666607517010395144) (lf 15101313244) (lf 15101313244)) (lf 3473755)) (node (node (lf 221197) (lf 116559775957036) (lf 221197) (lf 221197)) (node (lf 40136939708425) (lf 1144037459110920278) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 6125012663782550487052) (lf 15772246187) (lf 15772246187)) (lf 125353386082328)) (node (node (lf 126455045701766) (lf 126456722931776) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 134699570298892) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 828753601236353050) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981886982677020730))) (node (node (node (lf 188423) (lf 1026920777309929496) (lf 188423) (lf 188423)) (node (lf 9076653868811560468630) (lf 1144014369366655030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1130525563669954602) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326251) (lf 111057654382666) (lf 3326251) (lf 3326251))) (node (node (lf 14161207443) (lf 900822184887795752) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 8265096218100487585864) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 693629116385280008) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 12819095707) (lf 8633913990591875072044) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 8486529217773582450784) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931)) (lf 128652189450280)) (node (node (lf 129204227498147) (lf 125358553464916) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726248130400518164) (lf 134700107169812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007725) (lf 747687705076613156) (lf 1007725) (lf 1007725)) (lf 981894679258415176))) (node (node (node (lf 109960827576454) (lf 1117002666804314136) (lf 109960827576454) (lf 109960827576454)) (node (lf 103916399648923) (lf 8265006138411358617658) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810651) (lf 1130512370872401982) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 1035937872303685672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907571876035) (lf 8412724213885960978504) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788124324) (lf 101164197216264) (lf 134155788124324) (lf 134155788124324)) (lf 3506553)) (node (node (lf 6644097059) (lf 8486529189186280128556) (lf 6644097059) (lf 6644097059)) (node (lf 14698504387) (lf 1130485978969063432) (lf 14698504387) (lf 14698504387)) (node (lf 2056371) (lf 972878684514615316) (lf 2056371) (lf 2056371)) (lf 14228217940)) (node (node (lf 103915460059301) (lf 136354072559706) (lf 103915460059301) (lf 103915460059301)) (node (lf 47834326425623) (lf 137998776270870) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114587327) (lf 972878685722574886) (lf 17114587327) (lf 17114587327)) (lf 126452897726550)))) (node (node (node (node (lf 1204359) (lf 116553870016536) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 8043618185729653817398) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 134702523777060) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 108863999836230) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 1144039658134208536) (lf 1695889) (lf 1695889)) (node (lf 69823216705583) (lf 8412724206189379584058) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918371161129118) (lf 118755511042136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424597)) (node (node (lf 6107389979) (lf 1117015860944044072) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848774) (lf 9371981933915436531796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 972852292208951304) (lf 66527500738601) (lf 66527500738601)) (lf 196615)) (node (node (lf 1026915284114751620) (lf 119859250413626) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 1130484879725854732) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 882787995705966614) (lf 7986798647) (lf 7986798647)) (lf 954863185889493046))) (node (node (node (lf 9463472261) (lf 14630469656) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669463) (lf 900819986804178998) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 1130512369261789222) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277089) (lf 909834883848290372) (lf 3277089) (lf 3277089))) (node (node (lf 1187977) (lf 16643981352) (lf 1187977) (lf 1187977)) (node (lf 1581121) (lf 1116998268757917760) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 5682272789415183171592) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 1279072873453092876) (lf 125355869110316) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 57730333745223) (lf 1117019159478976598) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 7969687071156861091852) (lf 7315693613) (lf 7315693613)) (lf 139647305891864)) (node (node (lf 22542605918217) (lf 116561655005256) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 1130485979774369812) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 7305793443383040573466) (lf 136905708437688) (lf 136905708437688)) (lf 1026922978950807610))) (node (node (node (lf 1237127) (lf 1144016568389681176) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 9150593966940080570422) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 134703329247300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359031) (lf 122052770775120) (lf 3359031) (lf 3359031))) (node (node (lf 1220629) (lf 1144016568389681192) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 9150539933640156676168) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 8191093033839028895752) (lf 59930430971973) (lf 59930430971973)) (lf 3285391)) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 119310502109321) (lf 9150639026026098540640) (lf 119310502109321) (lf 119310502109321)) (node (lf 111830139851395718072385586) (lf 8191029990041315360788) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837764092583575559)) (node (node (lf 1053936882281627786) (lf 139652204838996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510599237829) (lf 134700107366420) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056381) (lf 101166076264484) (lf 2056381) (lf 2056381)) (lf 1008922873824018516))) (node (node (node (lf 352267) (lf 1026937269984591896) (lf 352267) (lf 352267)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 134702925938750) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 86871553228934) (lf 1008922871206674472) (lf 86871553228934) (lf 86871553228934)) (node (lf 14295834821) (lf 9150611991234194735176) (lf 14295834821) (lf 14295834821)) (node (lf 13208400238713586335782) (lf 7305766411889671651336) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375485)) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 1130496974085505032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056518695862450) (lf 999880487445594132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15033491552)) (node (node (lf 11611185293) (lf 128657893703776) (lf 11611185293) (lf 11611185293)) (node (lf 103367511432038939215151126) (lf 1130493676758532122) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139)) (lf 1008926172627337306))))) (node (node (node (node (node (lf 286725) (lf 1026943869671735392) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 138001058578458) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 972878685991010346) (lf 3449251) (lf 3449251))) (node (node (lf 1663115) (lf 125351037157400) (lf 1663115) (lf 1663115)) (node (lf 9224218816401005428890) (lf 9371846811632964010042) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424664121374) (lf 1130525565414785092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260743)) (node (node (lf 13745439023113) (lf 119852807929896) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571875973) (lf 1035944469373567060) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 882780299124572168) (lf 16577781959) (lf 16577781959)) (lf 3506557)) (node (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (node (lf 14765605060) (lf 1103490769484300296) (lf 14765605060) (lf 14765605060)) (node (lf 2007269) (lf 6125012669280108625942) (lf 2007269) (lf 2007269)) (lf 15436177510))) (node (node (node (lf 1597579) (lf 139646432772120) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 9150422830154240180278) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1130512369127571492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 12348883024) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 12214255656) (lf 1695903) (lf 1695903)) (node (lf 106115691372703) (lf 9371999934020294885434) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 630578721601978376) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 120409073868947) (lf 1117019159478976552) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035937878814244998) (lf 1053962166686400598) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 58830516477995) (lf 999873891047030792) (lf 58830516477995) (lf 58830516477995)) (lf 109960223064088)) (node (node (lf 88858040197222780681601030) (lf 139650460008506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695943) (lf 1130496974353940492) (lf 1695943) (lf 1695943)) (node (lf 17114783975) (lf 999881586957221910) (lf 17114783975) (lf 17114783975)) (lf 1008906381418037302))) (node (node (node (lf 11074117765) (lf 16643981336) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 9150539923744552026166) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 137999850209318) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 999906876395864132) (lf 3309863) (lf 3309863))) (node (node (lf 5570224147) (lf 981884780365135912) (lf 5570224147) (lf 5570224147)) (node (lf 12953559225) (lf 8486529200181396406336) (lf 12953559225) (lf 12953559225)) (node (lf 15772459235) (lf 7969669054559328321544) (lf 15772459235) (lf 15772459235)) (lf 3424613)) (node (node (lf 2080595991) (lf 7379517379178834346028) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892559) (lf 972878683977744396) (lf 1892559) (lf 1892559)) (lf 102258474024967)) (node (node (lf 1333122667058069512) (lf 126457259802696) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 981901281160872082) (lf 1130496974890811412) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007723) (lf 84669375315994) (lf 1007723) (lf 1007723)) (lf 900825487650652224))) (node (node (node (lf 79790579942186610048679940) (lf 1144019866924613656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34638576115755) (lf 9371981917422762115126) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869909) (lf 16845832272) (lf 6241869909) (lf 6241869909)) (lf 3359035)) (node (node (lf 116558232961156) (lf 1035933474257109032) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042021443) (lf 1053952271081717832) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678058756990325784612) (lf 8191102041038283653128) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473779)) (node (node (lf 6510092313) (lf 8265096202707324796972) (lf 6510092313) (lf 6510092313)) (node (lf 118760746287240) (lf 9371999957110039068772) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007219) (lf 828752501322055700) (lf 2007219) (lf 2007219)) (lf 12214951990)) (node (node (lf 24741897609229) (lf 15704342614) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 1130496975025029142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 972867686445547556) (lf 2089087) (lf 2089087)) (lf 1117009265149542484)))) (node (node (node (node (lf 548899) (lf 1053967666459263076) (lf 548899) (lf 548899)) (node (lf 1417361) (lf 139653412798566) (lf 1417361) (lf 1417361)) (node (lf 66526426882121) (lf 1130514567479771162) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 972870984980430890) (lf 3178761) (lf 3178761))) (node (node (lf 11611021453) (lf 1008926169741606936) (lf 11611021453) (lf 11611021453)) (node (lf 12953559213) (lf 1026922976333447226) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862863) (lf 1130525565549002822) (lf 140202833862863) (lf 140202833862863)) (lf 3244363)) (node (node (lf 48929945346057) (lf 136347495612456) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182341) (lf 8634058127770183745620) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 7453376393276635529224) (lf 66527500755045) (lf 66527500755045)) (lf 3408255)) (node (node (lf 88255274378863047984037892) (lf 128655075131446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14765555852) (lf 1130522262853320712) (lf 14765555852) (lf 14765555852)) (node (lf 8121147495) (lf 8191093041535610290198) (lf 8121147495) (lf 8121147495)) (lf 16644137080))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107957927) (lf 8043645207327418089526) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 891817185193279550) (lf 3277079) (lf 3277079))) (node (node (lf 139277) (lf 14227767336) (lf 139277) (lf 139277)) (node (lf 140200551866551) (lf 8486403099391829803072) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 828743704423596040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067)) (node (node (lf 981886983751221386) (lf 102266124582956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 44535120453701) (lf 1035951066443415638) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 5682272791614206427148) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 119856096296984)) (node (node (lf 88859811120685952352403462) (lf 119859653066816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513262256791076880) (lf 1103489670241091596) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2039929) (lf 999881587628425238) (lf 2039929) (lf 2039929)) (lf 1053942377691824182))) (node (node (node (lf 13221798021) (lf 100061329932312) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 1026920777310191670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 1130512369530224682) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522857) (lf 8191327255104513048646) (lf 3522857) (lf 3522857))) (node (node (lf 14161191059) (lf 1116992771199516712) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 9372062987713613070400) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7231817306008113594376) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 6375596055) (lf 8412535047308448284716) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 9371981937213971415130) (lf 57730333810761) (lf 57730333810761)) (node (lf 139653682086094) (lf 972854492306014220) (lf 139653682086094) (lf 139653682086094)) (lf 9060401192)) (node (node (lf 90067113590792198824411146) (lf 14227783764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632900) (lf 1103489670777962516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056427) (lf 6272640672762163413028) (lf 2056427) (lf 2056427)) (lf 1035933476472012864))) (node (node (node (lf 110510650499205) (lf 1008916274136809496) (lf 110510650499205) (lf 110510650499205)) (node (lf 11585104749883086422042) (lf 7822284280641524072506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761941) (lf 16443179112) (lf 761941) (lf 761941)) (lf 3522875)) (node (node (lf 47832447000599) (lf 109956934729768) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940565910847266820) (lf 8486484168583169130568) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 134155788370116) (lf 855785093397463048) (lf 134155788370116) (lf 134155788370116)) (lf 3424633)) (node (node (lf 2885984291) (lf 1026915279752052780) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 1130480481410842632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 747678908983590932) (lf 2023603) (lf 2023603)) (lf 13422878792)) (node (node (lf 11611234469) (lf 125358956118106) (lf 11611234469) (lf 11611234469)) (node (lf 52232775721031) (lf 1103489670912180246) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902398014) (lf 891813892429758502) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 123151745466379)))) (node (node (node (node (lf 1204357) (lf 327704) (lf 1204357) (lf 1204357)) (node (lf 3691405347) (lf 7379535399074901999670) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 137999044902938) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 891820490707484740) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 1053965465221333016) (lf 1187979) (lf 1187979)) (node (lf 69823350956091) (lf 8412697184591615311930) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479630) (lf 138002266128458) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342673)) (node (node (lf 5972893705) (lf 1144034160575987752) (lf 5972893705) (lf 5972893705)) (node (lf 98530627489893313900199942) (lf 9150593983432754987092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 891787499989942280) (lf 66527500754985) (lf 66527500754985)) (lf 9059893259)) (node (node (lf 125355869642914) (lf 109963645616186) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 74775045931016) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 747680008495218710) (lf 8523800663) (lf 8523800663)) (lf 864791193073483830))) (node (node (node (lf 4630585349) (lf 13422362648) (lf 4630585349) (lf 4630585349)) (node (lf 135802505339063) (lf 8633941017687197483062) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671304) (lf 134702523793446) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195163) (lf 7969885260326791331908) (lf 3195163) (lf 3195163))) (node (node (lf 663569) (lf 15301640232) (lf 663569) (lf 663569)) (node (lf 1144019871287689374) (lf 9150539929242110165056) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101313240) (lf 7969660047360073564168) (lf 15101313240) (lf 15101313240)) (lf 3490139)) (node (node (lf 1812111373) (lf 11543429164) (lf 1812111373) (lf 1812111373)) (node (lf 48933703852103) (lf 1035953265466703958) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126029114627145898) (lf 828747003226963980) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 126452897726488)) (node (node (lf 1035927981061849222) (lf 128655746220096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 137998105182220) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988130267224) (lf 828755800259641370) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1008908577555300359))) (node (node (node (lf 319495) (lf 1116992771199516696) (lf 319495) (lf 319495)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 138000118644778) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 972888577166475338) (lf 3375405) (lf 3375405))) (node (node (lf 12013756563) (lf 954865381221548072) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 8412670170690432434248) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 828752500516749320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 14966579355) (lf 7379562415175108132908) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125765) (lf 8634103170363527299168) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007715) (lf 828744804740546580) (lf 1007715) (lf 1007715)) (lf 136348770959400)) (node (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311307530437) (lf 137998642053140) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 7010528450110397169700) (lf 893021) (lf 893021)) (lf 1008916276754251848))) (node (node (node (lf 109960827576452) (lf 1144024264971190296) (lf 109960827576452) (lf 109960827576452)) (node (lf 103916399583387) (lf 8412580091001303466042) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305045) (lf 1130514569895690302) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 1117002666804314152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14295802051) (lf 9150593976835685220424) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 1130488177992351752) (lf 15772246211) (lf 15772246211)) (node (lf 1859795) (lf 101165002719252) (lf 1859795) (lf 1859795)) (lf 1106006)) (node (node (lf 95119232770189) (lf 139652607492186) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1130525562327777302) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443547838) (lf 999900283486847014) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 128652189450326)))) (node (node (node (node (lf 1335431) (lf 5771690008) (lf 1335431) (lf 1335431)) (node (lf 12550824099) (lf 8264979114614571089974) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 138001058660388) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 972886383511928902) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 1144040757645852696) (lf 1302667) (lf 1302667)) (node (lf 96111964126363120197550110) (lf 9371954898024021098554) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621381278) (lf 138003205652568) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473749)) (node (node (lf 85232590957989897410068490) (lf 1144037459110920232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 9371999948313946046548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139051561) (lf 999873890375827464) (lf 57731139051561) (lf 57731139051561)) (lf 1105944)) (node (node (lf 125355869642884) (lf 123157785346106) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1130485979237498892) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 891795194960723990) (lf 7986667575) (lf 7986667575)) (lf 100064618528822))) (node (node (node (lf 10000343173) (lf 15033171992) (lf 10000343173) (lf 10000343173)) (node (lf 105015642841255) (lf 8486403093894271664182) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554312) (lf 1130514568285077542) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309861) (lf 972885277557784644) (lf 3309861) (lf 3309861))) (node (node (lf 1204243) (lf 17046683688) (lf 1204243) (lf 1204243)) (node (lf 21475369022) (lf 1144019866924793920) (lf 21475369022) (lf 21475369022)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 1144040757645852758) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 7305649320498383061004) (lf 1925351) (lf 1925351)) (lf 1105960)) (node (node (lf 57727112241189) (lf 13422477384) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916739) (lf 1130488178797658132) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 882790194729222170) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1053944576446644282))) (node (node (node (lf 1368199) (lf 954868679756480536) (lf 1368199) (lf 1368199)) (node (lf 16644513974) (lf 9371954895824997842998) (lf 16644513974) (lf 16644513974)) (node (lf 9224362949183415074970) (lf 134703463465030) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408183) (lf 999917871512141912) (lf 3408183) (lf 3408183))) (node (node (lf 5704458261) (lf 900825483422728232) (lf 5704458261) (lf 5704458261)) (node (lf 15235342531) (lf 981894675970048072) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 738665112659066888) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 999903581552459926) (lf 7822320301741961707564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118760746303684) (lf 9372063005305799114848) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023669) (lf 675621314945531924) (lf 2023669) (lf 2023669)) (lf 837764098019508268)) (node (node (lf 1053944578930204810) (lf 14630469718) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311307415701) (lf 137998642249748) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 101166076461092) (lf 2007261) (lf 2007261)) (lf 1008922874092453972))) (node (node (node (lf 614411) (lf 1053958868151468056) (lf 614411) (lf 614411)) (node (lf 102816351084699) (lf 7822320309438543102010) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 138001460822078) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)) (node (node (lf 100065692762246) (lf 1026937269984591912) (lf 100065692762246) (lf 100065692762246)) (node (lf 15369576645) (lf 9150620998433449492552) (lf 15369576645) (lf 15369576645)) (node (lf 108203214755541699262988326) (lf 855758701360300040) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391869)) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 14832722117) (lf 134702523547656) (lf 14832722117) (lf 14832722117)) (node (lf 991349) (lf 81370840432660) (lf 991349) (lf 991349)) (lf 15033524320)) (node (node (lf 12684992653) (lf 136354475212896) (lf 12684992653) (lf 12684992653)) (node (lf 1777753) (lf 1130494776270176282) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 891803992664358950) (lf 3227907) (lf 3227907)) (lf 1026940571136852058))))) (node (node (node (node (node (lf 548869) (lf 1035951068658057312) (lf 548869) (lf 548869)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 1130507970409906202) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 101166479114282) (lf 3514795) (lf 3514795))) (node (node (lf 1155085) (lf 128649974693912) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 9371900854828492554298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195727) (lf 1130514570432561222) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 48929945346069) (lf 123151745466408) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369674949) (lf 1053958868151484500) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 7969876220142187741192) (lf 16577781927) (lf 16577781927)) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 123157516910646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13557596300) (lf 1130512367248523272) (lf 13557596300) (lf 13557596300)) (node (lf 2007253) (lf 828747003898052630) (lf 2007253) (lf 2007253)) (lf 15704580202))) (node (node (node (lf 1335443) (lf 11543085080) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103971162662587912732344344) (lf 1130514568150859812) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 999917876880851032) (lf 3326223) (lf 3326223))) (node (node (lf 927828394321723526) (lf 12482723880) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 140200686117047) (lf 9372062984415078187066) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510338137) (lf 5534689829625983565832) (lf 6510338137) (lf 6510338137)) (lf 3490135)) (node (node (lf 837756402512576650) (lf 1144040757645852712) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1035941177416278150) (lf 1117012562409111638) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355992207901063921738) (lf 6051198665889813790732) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 116557292929048)) (node (node (lf 88859811084653856798556166) (lf 109964048269376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827023) (lf 134702523580428) (lf 1827023) (lf 1827023)) (node (lf 17114783927) (lf 82470352060438) (lf 17114783927) (lf 17114783927)) (lf 1026920779927552054))) (node (node (node (lf 13221601413) (lf 17046683672) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322647) (lf 9371900852629469298742) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961290) (lf 134702523826218) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326247) (lf 972886377069412422) (lf 3326247) (lf 3326247))) (node (node (lf 10134659219) (lf 1026920777309929512) (lf 10134659219) (lf 10134659219)) (node (lf 106115624304824) (lf 9371972915721065496640) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 4228112411) (lf 819749695953223724) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 9371954915616207143002) (lf 57730333745221) (lf 57730333745221)) (node (lf 2089167) (lf 891789697402585100) (lf 2089167) (lf 2089167)) (lf 105562176487464)) (node (node (lf 1400875) (lf 128656283091016) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 134702523645972) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 8191327230915257237530) (lf 1007707) (lf 1007707)) (lf 954868683179196480))) (node (node (node (lf 79791760533807327459983364) (lf 954873077803057176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576050203) (lf 9371999931821271629878) (lf 34638576050203) (lf 34638576050203)) (node (lf 761947) (lf 134704671424600) (lf 761947) (lf 761947)) (lf 3391803)) (node (node (lf 116558232961156) (lf 1116998268757737512) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042054213) (lf 1117002666804428872) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 747672311913824264) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3252619)) (node (node (lf 10625756967207314849808) (lf 8412670155297269645356) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1663051) (lf 9372063007504822370404) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 738671709728833556) (lf 2056439) (lf 2056439)) (lf 12483387450)) (node (node (lf 59926403964941) (lf 16643981398) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834291348) (lf 134702523662358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975096895) (lf 828755801064947750) (lf 69826975096895) (lf 69826975096895)) (lf 119855827861590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018061242564708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581201) (lf 136355146301546) (lf 1581201) (lf 1581201)) (node (lf 48934106505241) (lf 137999044706330) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 891817192172601406) (lf 3211529) (lf 3211529))) (node (node (lf 11610988677) (lf 1144034160575987736) (lf 11610988677) (lf 11610988677)) (node (lf 105565801365676) (lf 1053944574500323386) (lf 105565801365676) (lf 105565801365676)) (node (lf 140202833862815) (lf 138001997692998) (lf 140202833862815) (lf 140202833862815)) (lf 3178833)) (node (node (lf 1677893641) (lf 139646433148968) (lf 1677893641) (lf 1677893641)) (node (lf 8412670170696942895236) (lf 9371927890719907987540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 891787498379329544) (lf 57731273498697) (lf 57731273498697)) (lf 3441023)) (node (node (lf 125905692565667) (lf 136351656640566) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1130525561388253192) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 738672809240461334) (lf 8121147479) (lf 8121147479)) (lf 17046757502))) (node (node (node (lf 872488965) (lf 12214255640) (lf 872488965) (lf 872488965)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 134701181108260) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293463) (lf 891817186803892286) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 704552) (lf 5435957261) (lf 5435957261)) (node (lf 140200551866527) (lf 9150485886046581620800) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025212121) (lf 7010429355525432049672) (lf 123710025212121) (lf 123710025212121)) (lf 3391835)) (node (node (lf 8043618172539877081226) (lf 105564659515436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933166964805) (lf 1053965465221333078) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442827) (lf 675616915288408076) (lf 15772442827) (lf 15772442827)) (lf 123154362794008)) (node (node (lf 127005875298467) (lf 123158187999296) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1103490769752735756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872496543863466164312) (lf 6125057707475405668378) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 954865384912748602))) (node (node (node (lf 1105927) (lf 981884780365135896) (lf 1105927) (lf 1105927)) (node (lf 9076626847213796245654) (lf 1035927976699150390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1130514568553513002) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195179) (lf 972886378143219782) (lf 3195179) (lf 3195179))) (node (node (lf 10403111059) (lf 1144014369366392872) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 954873077937373256) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7305604282303086018568) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 6375858207) (lf 8486322023603420708908) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 9371999951612480929882) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007735) (lf 999876090070286348) (lf 1007735) (lf 1007735)) (lf 119856096297000)) (node (node (lf 90068884532267569981440010) (lf 119860995244116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 1130512368053829652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056411) (lf 828753601907441700) (lf 2056411) (lf 2056411)) (lf 954873081494143048))) (node (node (node (lf 79174032212100) (lf 1026930672914726936) (lf 79174032212100) (lf 79174032212100)) (node (lf 105016045559963) (lf 864793388808405050) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305051) (lf 16845832296) (lf 15101305051) (lf 15101305051)) (lf 3244351)) (node (node (lf 47832446984211) (lf 1008916274136809512) (lf 47832446984211) (lf 47832446984211)) (node (lf 13490495683) (lf 9150566955237920948296) (lf 13490495683) (lf 13490495683)) (node (lf 134155788370084) (lf 882806691161735176) (lf 134155788370084) (lf 134155788370084)) (lf 3449251)) (node (node (lf 2886000675) (lf 8265123224305089069100) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 1130484879457419272) (lf 14698537163) (lf 14698537163)) (node (lf 2056419) (lf 891813891221798932) (lf 2056419) (lf 2056419)) (lf 13422911560)) (node (node (lf 12684992683) (lf 126458467762266) (lf 12684992683) (lf 12684992683)) (node (lf 48934106488855) (lf 1130512368188047382) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783967) (lf 909828290939273254) (lf 17114783967) (lf 17114783967)) (lf 123154631229526)))) (node (node (node (node (lf 1335429) (lf 105557411561496) (lf 1335429) (lf 1335429)) (node (lf 12550856883) (lf 7822257256844736544822) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332377) (lf 1130494776941264932) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 107764488208452) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 1117015860944044056) (lf 1187975) (lf 1187975)) (node (lf 69823350956087) (lf 8634058113476532584506) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 138003608223824) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375445)) (node (node (lf 10330573011789929414664) (lf 1026943867054456872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217785703672605851654) (lf 8634103163766457532500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 909801896888844296) (lf 57731273269289) (lf 57731273269289)) (lf 102263909990407)) (node (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 137997836943368) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 972878684648833046) (lf 8523800631) (lf 8523800631)) (lf 900819990092513334))) (node (node (node (lf 1409392645) (lf 14227767320) (lf 1409392645) (lf 1409392645)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 138001058676774) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490077) (lf 891820485338775620) (lf 3490077) (lf 3490077))) (node (node (lf 9731940489) (lf 15435874344) (lf 9731940489) (lf 9731940489)) (node (lf 1144019871287656606) (lf 9371900858127027437632) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101296856) (lf 8191020976244990836744) (lf 15101296856) (lf 15101296856)) (lf 3277151)) (node (node (lf 172045) (lf 119858310889516) (lf 172045) (lf 172045)) (node (lf 57729796874311) (lf 1053967664244621398) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742821) (lf 7010456379322219577356) (lf 7315742821) (lf 7315742821)) (lf 136348502523928)) (node (node (lf 126456052375686) (lf 136352327729216) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107603027) (lf 1103503963892465676) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 891813891624452122) (lf 136905775325369) (lf 136905775325369)) (lf 1008908580441292858))) (node (node (node (lf 581639) (lf 864793387331960856) (lf 581639) (lf 581639)) (node (lf 12886417590) (lf 9371927874227233570870) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675210) (lf 134702926594110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391789) (lf 999917870841004112) (lf 3391789) (lf 3391789))) (node (node (lf 14161240211) (lf 102260353220648) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 8486457146985404858440) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 12819095703) (lf 864785692227010604) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 9371972933313251541088) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 675621313334919188) (lf 1007699) (lf 1007699)) (lf 11543830572)) (node (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311307530389) (lf 972858891627593748) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711434936395595868) (lf 855785095276511268) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 116557561380948))) (node (node (node (lf 106507) (lf 116554004594712) (lf 106507) (lf 106507)) (node (lf 105015911276715) (lf 8486367067296275890234) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 138001460625470) (lf 1843421) (lf 1843421)) (lf 3522881)) (node (node (lf 100615985488019) (lf 1144024264971190312) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369543875) (lf 9371954905720602493000) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 11476967587) (lf 9371972904725949218860) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 1130493675550572552) (lf 15772377291) (lf 15772377291)) (node (lf 1859763) (lf 891794095449096212) (lf 1859763) (lf 1859763)) (lf 1138774)) (node (node (lf 103915460059277) (lf 125359358771296) (lf 103915460059277) (lf 103915460059277)) (node (lf 65426780905495) (lf 134700241584150) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 101166210678822) (lf 3162371) (lf 3162371)) (lf 136348502523990)))) (node (node (node (node (lf 1597575) (lf 123151745089560) (lf 1597575) (lf 1597575)) (node (lf 12550824083) (lf 8412553067204515938358) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 1130507971080994852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 999907981276201030) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 11543085096) (lf 1695883) (lf 1695883)) (node (lf 106115691405495) (lf 8634103149472806371386) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144036915530023070) (lf 138003608305758) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490133)) (node (node (lf 102815008776339) (lf 1035953265466703912) (lf 102815008776339) (lf 102815008776339)) (node (lf 127007083520195) (lf 1008926169741606998) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500509225) (lf 74773770665992) (lf 66527500509225) (lf 66527500509225)) (lf 196619)) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 1103466580496564236) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 7969885235038023893014) (lf 17114800375) (lf 17114800375)) (lf 100064886964278))) (node (node (node (lf 11074084997) (lf 15301640216) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841239) (lf 9371846809433940754486) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 137999850012710) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 999906875724660804) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 837769590141796392) (lf 1543675923) (lf 1543675923)) (node (lf 106115691421881) (lf 9371927879724791709760) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806307) (lf 7231799291609604079624) (lf 6778806307) (lf 6778806307)) (lf 3514795)) (node (node (lf 253979) (lf 128654404042796) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 1144050653250650198) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089195) (lf 828753600296828940) (lf 2089195) (lf 2089195)) (lf 1138728)) (node (node (lf 57727112241161) (lf 119860189937736) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 136905573990584) (lf 882790196339834906) (lf 136905573990584) (lf 136905573990584)) (lf 1053944576715079738))) (node (node (node (lf 1630343) (lf 105558888153112) (lf 1630343) (lf 1630343)) (node (lf 136352328261814) (lf 8486529194683838267446) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 138001998348358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424567)) (node (node (lf 10000416900) (lf 105558888153128) (lf 10000416900) (lf 10000416900)) (node (lf 14161633475) (lf 1008916274136924232) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 828753600028393480) (lf 59930162274341) (lf 59930162274341)) (lf 3359091)) (node (node (lf 532505) (lf 900814489246040108) (lf 532505) (lf 532505)) (node (lf 972888033719779464) (lf 9150621013826612281444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056437) (lf 6051225691885624573972) (lf 2056437) (lf 2056437)) (lf 981879286095626284)) (node (node (lf 8633913990596238000266) (lf 15033172054) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834406084) (lf 1130488178931875862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 891802891542118436) (lf 2007229) (lf 2007229)) (lf 1026937272601968724))) (node (node (node (lf 1155211) (lf 1117009263874179096) (lf 1155211) (lf 1155211)) (node (lf 9224227824150620029098) (lf 8043681238323460374586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1103490773510832196) (lf 69825498701915) (lf 69825498701915)) (lf 3162439)) (node (node (lf 100066162565254) (lf 1053958868151468072) (lf 100066162565254) (lf 100066162565254)) (node (lf 13490495621) (lf 9371981927318366765128) (lf 13490495621) (lf 13490495621)) (node (lf 13208400238713586106406) (lf 855758702970912776) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3416479)) (node (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (node (lf 13624713357) (lf 138001058430984) (lf 13624713357) (lf 13624713357)) (node (lf 958565) (lf 8191327227616722354196) (lf 958565) (lf 958565)) (lf 15301927012)) (node (node (lf 103915460010125) (lf 139653010145376) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348821) (lf 765696606900404250) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 91266445082662) (lf 3252619) (lf 3252619)) (lf 1053962168901124186))))) (node (node (node (node (node (lf 286739) (lf 1053965467436007520) (lf 286739) (lf 286739)) (node (lf 12953428113) (lf 128658296356966) (lf 12953428113) (lf 12953428113)) (node (lf 66526963769431) (lf 1103490770692259866) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 891806190077001770) (lf 3547567) (lf 3547567))) (node (node (lf 9887652990688889487364) (lf 136347495612440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953559227) (lf 981886979388653626) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862875) (lf 134703462613062) (lf 140202833862875) (lf 140202833862875)) (lf 3162443)) (node (node (lf 1677910025) (lf 125351037157416) (lf 1677910025) (lf 1677910025)) (node (lf 14295801989) (lf 1117009263874195540) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 8191237149027105013768) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (node (lf 14765605004) (lf 1130514566271811592) (lf 14765605004) (lf 14765605004)) (node (lf 2023543) (lf 6272631657866327261206) (lf 2023543) (lf 2023543)) (lf 15704612970))) (node (node (node (lf 1597587) (lf 900814488306286616) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 7822284278442500816950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297449857048) (lf 134701180911652) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162391) (lf 118759604682840) (lf 3162391) (lf 3162391))) (node (node (lf 1187857) (lf 12885426216) (lf 1187857) (lf 1187857)) (node (lf 140200686117023) (lf 7822320312737077985344) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510338129) (lf 6051198663690790535176) (lf 6510338129) (lf 6510338129)) (lf 3178841)) (node (node (lf 981871590588432522) (lf 1144042956669141032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035941177349128326) (lf 1144034160575987798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992207901063921706) (lf 7010429357724455305228) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 9060401176)) (node (node (lf 88859811120682653817520134) (lf 116561118134336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396644407632502259728) (lf 138001058463756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 8191327228716233981974) (lf 16577781943) (lf 16577781943)) (lf 1035927978913873974))) (node (node (node (lf 11074183301) (lf 900819985864507416) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 981884780365398070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 138001058709546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375401) (lf 999907975236288582) (lf 3375401) (lf 3375401))) (node (node (lf 10403094675) (lf 1035927976698888232) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 9371981922920320254016) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 675614717875765256) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 6375596059) (lf 8043600165833586163756) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 9371972930014716657754) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114685671) (lf 891789699013197836) (lf 17114685671) (lf 17114685671)) (lf 109960223064104)) (node (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 138001058529300) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 972862188887408666) (lf 1007675) (lf 1007675)) (lf 105562176667712))) (node (node (node (lf 79791760605864921497911300) (lf 109956934729752) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751532957909034) (lf 9372062982216054931510) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321749) (lf 138003206307928) (lf 6510321749) (lf 6510321749)) (lf 3440955)) (node (node (lf 14228299908) (lf 1144019866924613672) (lf 14228299908) (lf 14228299908)) (node (lf 55531042021381) (lf 1144024264971305032) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 828755799051681800) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375481)) (node (node (lf 1335331) (lf 8634031084182186917932) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 9372063010803357253738) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651)) (lf 12886007872)) (node (node (lf 1351139264859291684) (lf 17046683734) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 48934106587207) (lf 138001058545686) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884832141406) (lf 855785095410728998) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 119856096297046)))) (node (node (node (node (lf 1106053) (lf 1144039659006836836) (lf 1106053) (lf 1106053)) (node (lf 12886311056) (lf 139653681234026) (lf 12886311056) (lf 12886311056)) (node (lf 66526426882073) (lf 1130525562596212762) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 972881985465417790) (lf 3227913) (lf 3227913))) (node (node (lf 774698310208405636) (lf 1026943867054456856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564735) (lf 1144016568389910586) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 138002265931850) (lf 140202699612367) (lf 140202699612367)) (lf 3211601)) (node (node (lf 5972893717) (lf 1008926169741606952) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 8412724220483030745172) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 7969885227341442498568) (lf 57731273498665) (lf 57731273498665)) (lf 3506559)) (node (node (lf 125905692565637) (lf 139650191573046) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 74774643277832) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447)) (lf 17046790270))) (node (node (node (lf 1409359877) (lf 12482723864) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 137999715991588) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490073) (lf 104460584615998) (lf 3490073) (lf 3490073))) (node (node (lf 139273) (lf 14630469672) (lf 139273) (lf 139273)) (node (lf 140200551833759) (lf 9371846814931498893376) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095064) (lf 7305577260705321746440) (lf 123709958095064) (lf 123709958095064)) (lf 3440987)) (node (node (lf 221205) (lf 109962706092076) (lf 221205) (lf 221205)) (node (lf 57729259987013) (lf 1117015860944044118) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772442795) (lf 6051225687487578062860) (lf 15772442795) (lf 15772442795)) (lf 123154631229464)) (node (node (lf 100066766635142) (lf 125357211287616) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791027728) (lf 1130512367516958732) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1693419988264583272) (lf 7010501423015074758682) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 102263910219834))) (node (node (node (lf 73735) (lf 1008906378532012056) (lf 73735) (lf 73735)) (node (lf 9076653869361651826838) (lf 1116992771199778870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 138000118448170) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 999907975907491910) (lf 3244331) (lf 3244331))) (node (node (lf 12013723795) (lf 864793387331960872) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 8043735289215570313288) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 693629114774667272) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 10671579287) (lf 8264979109117012951084) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 9372063002007264231514) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947)) (lf 123154362794024)) (node (node (lf 102815948431523) (lf 123159530176596) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974708232082422267924) (lf 1130514567077117972) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056379) (lf 747687703466000420) (lf 2056379) (lf 2056379)) (lf 109960223178824))) (node (node (node (lf 900799099506311300) (lf 1035937872303685656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916399648939) (lf 8043645209526441345082) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 1130511271360757822) (lf 14832853205) (lf 14832853205)) (lf 3277119)) (node (node (lf 84022336846697872777953286) (lf 1026930672914726952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111478853827) (lf 9371927884122838220872) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 891813890416492552) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473785)) (node (node (lf 3422871587) (lf 9371927868729675431980) (lf 3422871587) (lf 3422871587)) (node (lf 15772278987) (lf 1103464381204840456) (lf 15772278987) (lf 15772278987)) (node (lf 2056403) (lf 101165002522644) (lf 2056403) (lf 2056403)) (lf 14228185172)) (node (node (lf 11611234445) (lf 128657491050586) (lf 11611234445) (lf 11611234445)) (node (lf 52232641470535) (lf 1130514567211335702) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783935) (lf 101166210482214) (lf 17114783935) (lf 17114783935)) (lf 125353654517846)))) (node (node (node (node (lf 1597573) (lf 109955994943512) (lf 1597573) (lf 1597573)) (node (lf 12282388643) (lf 837769592020877366) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1130496975964553252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 107764488405060) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 1144037459110920216) (lf 1302673) (lf 1302673)) (node (lf 69823216705591) (lf 9371927876426256826426) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479582) (lf 16845176912) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391829)) (node (node (lf 1269787) (lf 1035951066443415592) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 9371972926716181774420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 909801898499457032) (lf 66527500738633) (lf 66527500738633)) (lf 9060024344)) (node (node (lf 125355399856260) (lf 12482953274) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1103463281961631756) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 999900282413105174) (lf 7986798679) (lf 7986798679)) (lf 900819990360948790))) (node (node (node (lf 4630683653) (lf 704536) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669479) (lf 7822320307239519846454) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 1130507971215212582) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244321) (lf 909834882237677636) (lf 3244321) (lf 3244321))) (node (node (lf 1187981) (lf 15704342568) (lf 1187981) (lf 1187981)) (node (lf 1144019321196298398) (lf 1026926274868330560) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859683) (lf 666607518621007880) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 761877) (lf 123156845821996) (lf 761877) (lf 761877)) (node (lf 44535120453641) (lf 1144039658134208598) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 7305604284502109274124) (lf 7315742765) (lf 7315742765)) (lf 139647037456408)) (node (node (lf 1035927981061849222) (lf 139650862661696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1130525561656688652) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 999900282681540634) (lf 136905708437720) (lf 136905708437720)) (lf 1026922976333217799))) (node (node (node (lf 1122439) (lf 1053944574500093976) (lf 1122439) (lf 1122439)) (node (lf 136352328261814) (lf 8412724203990356328502) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 138001461477438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522861) (lf 118754235842640) (lf 3522861) (lf 3522861))) (node (node (lf 7748434236364146507923) (lf 981886979388424232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 8634031099575349706824) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520133) (lf 738665111048454152) (lf 59930162520133) (lf 59930162520133)) (lf 3457387)) (node (node (lf 14966579351) (lf 8043645201829859950636) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125705) (lf 9150621011627589025888) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091)) (lf 11543863340)) (node (node (lf 837764100167843978) (lf 136353669906516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117112149942421) (lf 1103503964429336596) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 891813892295540772) (lf 2056413) (lf 2056413)) (lf 981901276328181844))) (node (node (node (lf 221195) (lf 1008922871206674456) (lf 221195) (lf 221195)) (node (lf 105015911276699) (lf 8633941019886220738618) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810645) (lf 1130525565012131902) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 116554004594728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377182403) (lf 8486529204579442917448) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238713586335814) (lf 101164197412872) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3219847)) (node (node (lf 12013838499) (lf 9150638997438796218412) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 1130494775062216712) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 891794097059708948) (lf 1728691) (lf 1728691)) (lf 14630871130)) (node (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (node (lf 103367511432038939215151174) (lf 137998776467478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 891803991053746214) (lf 3187075) (lf 3187075)) (lf 139647305891926)))) (node (node (node (node (lf 1204363) (lf 125351036780568) (lf 1204363) (lf 1204363)) (node (lf 837769598262853778) (lf 8486340043499488362550) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287234073) (lf 1103489671851704356) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 108864000032838) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 819749693805658152) (lf 1302663) (lf 1302663)) (node (lf 106115691405471) (lf 9371972912422530613306) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 120407194820755) (lf 1117018059967332392) (lf 120407194820755) (lf 120407194820755)) (node (lf 927851487757353094) (lf 1026940568519524438) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 8191327221019652587528) (lf 1925227) (lf 1925227)) (lf 1138712)) (node (node (lf 30239724216359) (lf 128655343566906) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695947) (lf 1130488178260787212) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 8191246163922941165590) (lf 16712130791) (lf 16712130791)) (lf 981884783653765174))) (node (node (node (lf 13221568645) (lf 15435874328) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 954863182332723254) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 1130525563401519142) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227943) (lf 107759119499332) (lf 3227943) (lf 3227943))) (node (node (lf 1812111379) (lf 864791188308672552) (lf 1812111379) (lf 1812111379)) (node (lf 12953575613) (lf 8486511185782886891584) (lf 12953575613) (lf 12953575613)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 253975) (lf 136350985551916) (lf 253975) (lf 253975)) (node (lf 48933703852101) (lf 8412724223781565628506) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925327) (lf 7305658327697637818380) (lf 1925327) (lf 1925327)) (lf 100064618266664)) (node (node (lf 57727112224777) (lf 123158724870216) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569923) (lf 1130493676355878932) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 891797393983979546) (lf 2056315) (lf 2056315)) (lf 1116994971498381370))) (node (node (node (lf 1122313) (lf 1035933474257109016) (lf 1122313) (lf 1122313)) (node (lf 16644571321) (lf 8634103147273783115830) (lf 16644571321) (lf 16644571321)) (node (lf 1810525) (lf 138002266783818) (lf 1810525) (lf 1810525)) (lf 3473719)) (node (node (lf 116558232961156) (lf 1008911876090232872) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 1026930672914841672) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 7305658325498614562824) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391859)) (node (node (lf 794649) (lf 8486403088396713525292) (lf 794649) (lf 794649)) (node (lf 110514207752328) (lf 9371981942711529554020) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267)) (lf 1116987274916986924)) (node (node (lf 1053944578863022218) (lf 15301640278) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9003002018649834406036) (lf 1130493676490096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 891802893152731172) (lf 1810621) (lf 1810621)) (lf 1035944471588290644))) (node (node (node (lf 1269899) (lf 119852807929880) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 8412616119798322495546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 1130514570298343492) (lf 69825498701911) (lf 69825498701911)) (lf 3211591)) (node (node (lf 819742003734659206) (lf 1117009263874179112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377215173) (lf 1008922871206690900) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007367) (lf 7305793433487435923464) (lf 15504007367) (lf 15504007367)) (lf 3441021)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 14832722061) (lf 1130507969201946632) (lf 14832722061) (lf 14832722061)) (node (lf 958549) (lf 972858890352525332) (lf 958549) (lf 958549)) (lf 15301959780)) (node (node (lf 846771849111306380) (lf 126459138850916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106603593) (lf 1130496975293464602) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 8191327237512327004198) (lf 3318163) (lf 3318163)) (lf 1117012563684425818))))))
set_option maxRecDepth 524288 in
private def p28393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e47c34f8f81fa08d46014f8d859e0c7a7c3cbf91eff011c06e4f7d816e07e41074f1d80fa02dc0fc8f1c8463300c7bf8bf901b208c45b98057007a3c7c5cc46018c021a4a118cf7d01fa17242e585cf133e283c4d988410526040c602823117b93dfe7be80fd1eea17242e585cf133e283c4d98c03052630141178bfb0376304a7bec0fd1eea172c6018253141a3df47bf8c129efb3e1c7be8b729f1305ec0ef4f7d9efa3ac27c3c5cb021a21027bec0d90bae15742e5856f00960f8c73ec84101b6275254ac5af151b175437486fd0df5192636d864881fb3df407e85c90b963e1c14b8a0e94cb01b4519c0130255215e04b809f1e751eee02c80c501f503f642b8a3317ba299460781570b9e172c3dd80fc94cb17342e585cf152a3e2473e4a3390ae172c2e787bd1efa28cc53285cd033604a409580970026031c5dc81351736082404745b18af60ed420d84630b611816302869c90af173c2e58a2110ae03ac5464f7d8b9e3df42e5899e9f1717242e782c105613e262408a8c9f0f172c4c54f7d8b963df44c54f858b1216ba7c0c70b0d5b1bf43564f7d9efa16fc7c28edd1f021c2a7c2c5cd0b9627bc7c1c48113c53e0637e86651ed13dfe2ae856d0b9614642768a009efb172c2e48a0e8dd71bb43754f7b980a066c5f44f798336300a7bbc6a50d7a1c3a34bc6fd0d2d3dd62e588b695930de46394a7783be3122519c2b90b96173c5198f751cf929962e585cf14ee28ce2e485cb14660a4414b8ac8946717242e58a65052628ca7bac295144117ae2c9847f0bd53dce0a882b69ee3142c739419b829e066a7b7c07f1ed717342e78f6a9edb01fc2e685cf005e2f247b5c0c702553da6108829704d11c1e38487071dd1125e24b8b729e6f0e641cb8f369ecf17242e7815504620ada7a9c0b51ea53c1604b809b1e092e667b38b99025e2e7a7b3c13502622eea7b2c13f027a2f727b1c5cd0b9631347558c4a9ec31b9431f4f5f8dca183a7aec05901f93d6e2e685cb170e3aac5c24f3798763aac61c40f380a2024479b80f28cc71c243314e758ab2175473a86dc8c1318242f54f598af618247744f178ab23c5c35f4f359e6a18fa7abc3a11e893d5630d86f50c2d3d4e03e8039011d3d4634286018122180431245fd8c3e02422fbc0910c36187c2fb85fd0c161a04799cf3300cd3d3e04883150c3e3d3637286809e97014c02a8c389e93059c0ef4f4782da069218dc2cd07e60c6a7a2c5cd0b9212727a1c02503bd066e03f819a9e833aac6454f3f98123aac605400180c600040774f3d80da00ec01e8bbe9e7700ec0364f398dca18a279bc6291e6b1b9430f4f33800a0c52798c07700f22ffa797c07d1e093cb637a86269e0f014401880af020e018c0488f070c153cae02d822f035d3c662e785c9058208bc158463d9e3218f2794c14301dd3c9e37a867c9e4b1bdc30e4f238ae2159402c805b049a3c0a790c097041d3c7e05a806c9e3b010c0474f1b81de018c3138f198dea182a78bc7090db93c562e785cb1e2702040ed4e9181063a42788c03900d93c2638586d38dfa1b4a2ffc643012217fc311419b8b9e17347844193832600540cd4f0f8b9e1734786c07f02510d661ac8e7a9e1705b40d14f09819a04b2783c6f50c353c16020808e9e07173c2e4809f056d3c062e785c91dff025c15b4efd82e606ba77dce6b0b593be602e82cf06453bde00b802903213bd62f486098e0e182437cc6f90ba93bce2eb856f0aba0bfc1ee4ef18b9e173403f812c9cdb16247364eef8b9e172c2e4854b01460aca330c58505f211dc1ee46078c0e19820bfc17d02fe15e22dbc581085a16da2d8c3cd0d3a16c4302c6050de13bb62c285e09dd7162c28885ac9dd3162476d4ee78bee1a341d44ee58b2e0c441fb4ee382b20aca770c5a10b02094c2dd4edf82f200aa76ec5950bd5196638486588d7312ac34b86fd0d713b6e2e085ea9db315ec2d84ed788e2178276ac0eb044d1b8637085588d331bb434c462f8c0a18ba355c7090d553b4e35587090dcd3b462c085b68c07180c32e82269d9f1a54350c7090d413b362e7827f0502086c0ec4ecb9d8e15e2764c20d01493b1e012802709a53b160c181d89d8703ac1fc4ec188ee0c141c14ebf88e20dd41c14ebd8b0613aa75dc57f07fe0ecc1e54eb982ee05d47524eb79d4a3ad6040817503b107c60ba81f103ad3ace150827e9d63015c757c0b900d93ab606480dc9d57020c1cd82d706f13aa606280dc9d4f3a9c68c83351a1d3a9e74e8d1d06723432141c5cf05120a0a752c5cf05053a8e04b809909293a862e48e9f8516178274ec34b0666344a74dc05d063d3a663418e978db218aa74ac5d50d861bb437f417982ee05e42bc4e9380ba0e6c18f4e91873a0de2747c59d09253a3602e85b70b3e0c9a745c3a501493a2606583c29d0f11d41c34e85871e0eaa741c05700d9037e06280de9d0311d41c545bd8b0216f273fc5810b3a16ea73ec5c90b96173c5514e7b80ae02e40374e798cfa39de37a868c892f2e1c2218b8c8927125c05184929ceb1c2437c4e738af616bc2708e718dd21b0637e86c09cdf11d42f04e6d8b5e17a4735c6e71cd31c243834e678af6163420785b09ccb03540934e638af6163c2d84e6187760ef40154e5f8b8e084414882669cbb11842e2847b076e11122d6c57b0b59) (q (ReplayFast.packedGroup 6 0x29ba000c1b7062e00040d382211f1630d2000c0010442056408380af02763e2c63487eb1836190430786e50c6e05942538c628fd703b45d38c028c83013c0dc803100c50c5e32083170001190618b80ed036e041c09d804f17f630dc7cf86410c522e84372866d1f5e30c410185f584ca0a6a18bc0ed036e041c2e7831717f630dc3208ba11f5e30c413285f510a919060768fb08beb04bc5e082091e0906de2e485cf0572069c11082b1036e0c5e11183170c4e0c7c016803117523c7460e431f81da3014060807701d2056c08380af0146027c04d804f0bae17342e485cb00ca182c37a85f5001a0b1c1bc849318e612d416582cd18de31c41a9831e8c4f026c2e585cf02ce05b453b431798ea0ca4051809f066e0d0c6388f8d18dd06de15c85cf0b92069c11082b1020e30dc148829510b1069e08380af01da04ec027800117f63e7c31386f50c16069c60a803100c606fc62141a781da2fec78e8fa08003041c05780ed027606dc0008bf91f4e2ffc1008bc9037a304a000c107015e04ec051804f0b92172c0dc816900021adc32181a6836f013c083813b1f3e18ac36c86410c4e1bd430580af014617242e58317036e06e40de8fc8862f013c083813b1f3e18ac36c8641014617242e5816d04023ee20dbc0630006069e7db81a681db026c2e685cb0b9e054c46180ed1ed630fa076cbb902a6028c2e485cb1f5606dc18b80ed07260e642a5850719110c5e2eb807900f63d8c1f984b1189e129c3f540ed836e3eac5dc815302a204ec0278b9b189202bc18b80ed01210c5e7d580a30bae17242e585cf0a96141c2588c4f1896129c1f98b3105322a22076cbb901da0c5a5cdcbb9020e02bc0db80ed1772054409d80a3013e026c02785cd0b96173c0958025004e02ec1bc80ef0c561b6431086830122080c0d88c7309e6141c18d8c70836f3eac0768bb902a6054409d804f18ee31440578079040606dc04883178c3e1b943148fc0836f054c051809b0b9a172c2e78fc517363242076cbb91186054c0a8813b0146027c04d804f0b9a172c1108f6f187e31dc7d580af020e314403c82031f7630ac018816b1f4a3c1c031860b0dea19f42fa8fc519223aac1bc8c8b00520b1c16881b7001a320c27980ed06620c5a7e2c0a30b92172c1ca8c8b1f7f141c2a54fa59ede054c11088c3187e3eec61581bf19393dbe461809b0b9a172c2e78fa51ed73dbc7b58c309edf230c7b78f371772041c0a88c37015e04ec02780790406024430d86f50c16310c032834f18793dbe0178f6f17813cde2e685cb1e6d3e96110809f013617342e78fa5035d3eee04f8efc9f23141c61181bf19193cce19883149773066c0a98bf31f7a05445f488c317c23eac5f18203015e04ec02780790122187c37286810c361bd43058bb91e653db627981b09e67028c02785c90b96152c28384f317da2fdc19e8f329773066c0a98bf31f7a05445f488c317c23eac5f18203015e04ec02780790122186c37a868d013e2ee45ef81730362141c5fb8bed17e20cf478dc4a707592ee60cd81bf17ed2e6e1bc80270255230e0cd809b0b9a173c4618fbf17722e6a5e4c04f00021adc32181a3000e000c78d48c39792054c09d809b009e172c2e78fbb1eda081405788c3020e000435b86431e16068c7a4cf4918a1000602786130c5a0002461cfbb1792066c0a885710aca067412885c911863e444664f359e6a06a27c8cbc9033605442b88565033a09440a985d7090211f42588a4891873eec5e4819b02a215c42b2819d04a217344614f6d9792054409d809b009e17342e78f6d015e041c031860b0dea189c7c84fbb837206f45e480a3009e3f247dd86d91f8929562e685c90b9e29541498a189f9330bc7e3cfa718a53f163158fc18276026c02785cd0b9e041c7c8cf9101dd2f260a88fc104462f247e1c1bd18f53f060cd8fbf1736026c2e685cf177304ac0cd80c7026a2ee27dfc19b02a62fcc7de815117d20814057813b009e3efc048861b0dea182c7b78bb9005e043403181b91e3a2f7a7dfc07900ea2f8c7d78b9a9f7b17342e5839707322fbc7558bec9793054404d804f0b9a172c2e782231eda02bc08380630c161bd430d8627179208046248f6b9f4a077a5e4c151020e02bc0a98c770276013c2e685cb1ed62f2405e80f107e631c47558c7300f60e5c0484f6b81363daa7ddc20102da17242e586411f7306ac7dbc4f30a953dce2e485cf1ee53c9600680911e4a17e27dac0c51f653e9e0ba8fa681f7016407d4fb380b2055c07c467b8dca19ea7d8c13117f51a1633886849f5f01f42e585cf03de076a7aacf5501213eb60ba81909cef02441d68e770c353eae0408f889f5302dc1074ba782623c745d34fa78b96173c04081eb03b93e96012812a9e5705cc7954fa38b56096a7d0c131174118667af86189f3f03040774f9d84ca072a7cdc461076e11ec2234f9988f62d527cbc5c90b9e0544159464980f2072a0e0cf85038219243774f858af63e12094c07f0b9a173c1078097025128ce03f85cd0b9e28ca7cac29305753e4e2ec85cb0b9e077c0ff4f898b96173c7c44f91817604aa7bac70b0ccb1bf43324bbb8462172c420819b021a041c7b78bb8846308c45dd8f751f1f015c01d8eae9eeb2dcc2e58f7517ba041c4204f87841206427bac231177603147ba8f8f17f6) (ReplayFast.packedGroup 6 0x323c0588147009e0e4c048861f0dca1a0430e86f70c9a016404e8c8181320e8c64283371cee32040e54e77809e059c005816d062a3db461d4c818bae078460d808f008a0e0a60dc5d7070d3056221814700ee295460d8c151ec529562e585cf191e31341c980811f12077c18b816702ea2952637c5d7118530766398f6718bd306e2e780810b96077c01485cd073e0de252ac04f0b92172c6428c8f187630941d180b1072608140dc8a54982b0e6422180770002175c2e685cb062e2f06041839f06f22ee6168838b016e029218bc04f0b96173c6268c8f015e02047c481df066e30ec0ba8205184a03b604881b90062187c7af806680c72cc46444001815e000407680a3062e018c5988c088c1f2fb46258c710182099408d40638146000418b806302b21fac0ab8fab1662312c63882650c1d18967d58c4680c7000418b8bb901da3eac798813b0146013c0318bc10d26055433887eb0c4a02425f3cbf308862fba3f5c7eb04062f7e5988c708fd73eac5988c4a8c1f0c5c07680011f563cc4051804f0b92172c2a58b31191a2fb46258c89069e04c408387eb175e193c78e86e51f22183a3f5c12f02622f345d78f1d1e0a1fac6114bc1800203b40ad8f19062e028c5988c5c8c1f183c0344bb981462ede5988c8b07263222031c3170002028c5988c8b191a018c6444ba18b9a172c6388c771d56110c6394a7f825e2f0a515c10301e11fae0b587ea853706d4107822105720a6a2fbc5cd0b92173c54b8a8f08860fcc5f744eb82622eda18bc30f00023eac07680a30136017c2eb855d0b9a15b42e585cf062e0e641ca8391192a313c6068c97191e056419e837918ea0b44132835f09d632041c58a7f09b63c7461443178146172c2e4854b09e600040768fab1e6204ec04d804f062e17dc64b833717420ea22fbc04f0136028c09d80011f5603b479885c90b96152c2798317067a2e842e68bb90bee0eb424f8a2b0d021b9430f80910406124c6284a2b809e17342e48315059a124c51545f7867a0c5c05185cb0b92152c27980ed00023eac798813b189e303410185f7037e30a40988f1d17652ee6027809b014604ec0008fab01da3cc42e485cb0a9613cc18b833d17420a3c04f847902b63c6c62782030bee06fc6148c63046a3bf25d0c5cd0b961a4434986e50ce21a04312831501220b1c166820306f23132564cf3117fe303435ac2030cfb129c73b4317800203b418b8c051e32300a18bc0a30b9617242a584f302760c5c63d8c9702aa056419b8bf71742327218fcee70cf90c5e19e80a30b9617242a584f3009e1734564847902b21ad463a831f062a0c5c33e431f800a002c18f4ac980022b2463b8f1918d12b2619e80a30b9617242a584f30276013c564815517722e860608ba09593028c04d85cd0b9631d425383ad0d221b943408315058e0b345644bb9800203b40ad8f1917cd2e9e7af86909743013c08383f301e23a6418c4b318b92172c7df4a7784060994004800b02360da40e645f7809e17da515c0a30136013c2e685cb19223aac1bc8c8b058e0b44598490f87e603ca42ac1071f3d1ad663b815717d1120e30d80908003000405780ed17f601dc53b813b009e28ac61f8f370122186c37a868d188630f4031c4a7069e0eb2000ca77014617242e5854b09e628ac076804f0002303c03b80af0906018c05185cb0b92152c2e6856d0aca142464a8eab071e3242241c00114562152031c13b0122187c372863f0136172c2e781a51e8e3d22000ca77014617242e5854b09e603b409d809b009e17342e7890f000202bc03181a903be00a40b38379034a01ec60541a99e622ffc0b681a480c717342e5839707323cfa000c077121e000453b80a30b92172c2a584f30276026c02785cd0ada15942e780af0a120c3c7558ba102ce001c001816d03be3d8c1cb84430122186c30e861f0c421bd437b86e50db2182c319863f0d6a018c08d81a9052e057c2414ba1834a0e4c55ec397191d243e0008a2b01da06e40de8c130146172c2e4854b0bae17342b685650b9e142461784b1192e3aac7d384a71926314c22182651521000653b80a30b92172c2a584f3121e055451580010276013c7bd862718ee01dc0578abd1f86069255ec5cd0b960e5c1cc8c731d5631c253bc90f02aa000453b820504023dec55e8c4894ef243c0aa80ed17f630dc1018a7718612e6e7a08c9096633ccc6414abd9f5e04c45d44a779f5e3e82487c00101da2f745158bf30136028c2e685cb0b9e29dc5f181df00520de45f7844317c205d45ef81b90bae2fc425885ff894e243a0d2c5ff034929de0008a2b17e63ef45f08abd01da2f7403b813b0146013c2e485cb0402152c2798a77034a190c35b8623012202c45f84a2b8002055c5f08a2b14ef06f45fb4a2b8002055c5f08abd02b22fa410280a3009e17242e58a7714552af604d85cb0b9e059c0b681df17c529de0ab8001015e03b45ee807717c205645f482050276013c32186b70c46024405185cd0ada15942e485cb0a9614245f88eab071e2fba537c2091e292956048861f0dca18fc515cfb703491b7e37e86df0ab1230e7d78386917b17242e788cd10b30a4c45e4855837a32723f5c1e1039518de048861b062f1bd4249868d093e0eb20dbc5cd0b92173c52a8291052a2a5a0d3c5cd0b92173c5158abd052e))) (q (q (ReplayFast.packedGroup 6 0x18cc32686891f791d360a2814718ed0c5e03b804f0e9a024418b88550406315a42ac0051f560c5c623467f8bae129c258867e8e9b0c5c19b83a5000a3eac30d86f50d1a0eb4634839f066e311c62b80ed0b9a17242e78fb104ca11fc54b4317873e0e940028fab01da01dc02785d709620c5c048867f094e31dc1018c508cff17342e485cb0b9e2a445a28b4103920a646244317800a0cdc02d804f0c36187c37a86e50d1a18a418b84f3036a088411a8f1b10aa2fca18bc61f0dca1a0430e86f70c663204773831718e500160008005071a19fc7b78f57157919fe1c683911e8a2e6a002cf0b0cfe173c00280010b920acc07685d70b9a3d14258874d187e129c3fc8bb88e9b173c00085c905660b0414780ed0aba17342b285bf177216e4400874d0ffe06f42bd8e6c9e1700142e780010b923e4233fc0010b9200142e782b3058219fc6314f079e6a024233fc005027a0e8c2e780010b920acc1608c5d000a173c00085c905660b0461a83a5000a173c00085c905660b0433f8c6898bf0804785467f800a0e7c04e85cf0002172415982c100ee3c1c1008fbb18be0b3433f8c809f77172c2e784f50412076c629467f81da01dc33f4f07866e013c33e4005800a31d400280010b9a1724783838d093a2af61c685cd0b963dbc7558abd19293c1e0a28077000a3eec0008f6f00ba2ebc61e8c4f040a05b47834fbd94ee0daa7ddc145000a01dc027839f0746323c61e8c89059a0814048861f0dca1a046218315067a325a621c4f5192d30be34683ac80171bdc3444005800a00042e685c9001612725fbc0810149002e1d2800580ee2fdc0028b9b001631dc61b8c71028e01740008baf18f631241a782010d692e6e2e685cb07260e3c5cd400b800a051407680770002013c2e685c90b96173c7b7854b00ba3aac2798baf001630bc61f8c4318620d3c101826501222a5c30d86f5150e1a3423f83ac985f05140768077009e0814048861d0dee1a2435a834f06d6324a35ac04f0bed002e0a28077009e002c61f8c43069e1ad46184baf8b96173c0408c1503b5002e005814500ee013c1028091034a18740de81b90dee324c61786330c9a29dc7e3400597ee00141d18c708c2f3c741c3400597ee03b40278145071a027403b85cb0b9e0e7c1d18c8518720814048861b0c3a1bd437b86170c661934344836b000a29dc6258faf03b62ebc0f0808697ef0c3c7b78bf7186e0e440768077073e31cc166867f190213d463d467f8cfe3ee637b868906d53ec6027861d0c3e1bdc37286330d020c5c1894bf7873e05141c88077009e175c5fb8091040608144618c3097ef0e7c0508337072203b4000804f0c3a187c37b86e50c661a0418b83131dce3ec45f0cbf709ea30fc1f98be097ef32741f98bf69f6f02847d8c0f914ff051404e80770b96173c01280bb018a077c08d826514fd0c5e0a280ed00ee0024166811b04ca0c5a7d2c2c7059a323c7d0c5cd0b963e7e04183789f230acc1608c629f13016c0524f7b97663ebc6274f6f8ada15942e485cb1e653db61a183a69ed7020c2e685cb06f20b4400e80a5016e3a027a4c56d0aca17242e5854b1eae14227a3c5cd0b92000424c849f191b018c59883ad069e323278ac14500ee3c52783c04f0b92172c2a584f31e0e325a799c5090a9503b679980ec9e8300047a24bc984462f2279bcf37190a3cfe1c78c889e6f0e541c88c8e9e6717342e48001074a127278ac0c1044603ca73ccf1918c5320e02780910c361bd434683370751295601680868633323c2eb85c90b9e12c42538a9a81db17342e5831901da020c755839f06f2322c16382d119060cc452a8c94983b3d7c3274a55872202c42e485cb0a9613cc1d48e791dcd03b618c8c9501da3074628813d0b92172c2a584f3063232441c780b100ee000402785cf1d3231dc15b8a551902322c5988c3f193a08040b68f07837a0692640c38f009e0b346404e998b92172c2a584f3071e02c403b804f0406024430e861f0dee1b94319864d0d0218fc53b8ee719162cc461f8e9919393b9e0278c81866e0c5260ec5cb0002173c04081db03be006c60ac20b014903b618c8c91192a03b463b85cf000217241598319058231a252ac22119220e3c0588077009e1a0434186e50db2187c3158091040230fc120885517cd03b618c83a319160cdc04e838f016201dc027814501da314410185f781223b9c30d40ed809e172c2e78f8903be30fc0ba820501da30aa18cc0010bae17342e585f70632020c52a43198b9217dc08c8319088600042eb85cf18e6323c1598bb909622f0625387b497733b241608f228bef046418c84430bae173c1d1839f190a30745f385f707e611f42588a88863300042eb85cd0b960c64041839f14ab0de400e8bb8863329541018bc10886051c08c8077009e17242e58be7191e02c41c980910c36187430f86f50dee1b94346864d0d0218fc60a854b09e60c646428b311876088c0b681aa982b323c1c9809d0142320252ac443028e01dc2e685cb14aa305473bc083073e00741bc4bc180b2046400085d70b9a172c60a8203178239da77ec0b7071539de221814700ee013c2e485cb191e02c41c980910c36187c37a86e50d1a1a0431f8e770a9613cc18c8c85166230ec6498e99837a3d1a18cc3930162013c19b83ad08f60c6273bc0770886) (ReplayFast.packedGroup 6 0x1934319861b0dea1a341d28099041e078407b826518ea31dc6388c7b06370cd478d40f78396001c0b6811b1876110c61f40f3874a026402c800101e6088418d80f716e50c6e04c805900020c6c5bf80f780da004c07b431b8132016400080f7002629fc036849681e70ae41d18f4b074a0e3404c8059063617d45fd8c0d181e03cc604431b87463d2c1d2838d0132016461b8c7518ee31c4079c00102da06ac27a8f1b172a0ca403840bb8c3a1bdc3198c49189a2ffc62884431f6d000607980bb00020c6a002c3a51edd000600085c90b9e0adc117800518050da67cb8f730582093218dc0bb000a00042b885650b92173c15982b705823de41264299871a0e545ef4129888210fc73a40f380023c3a05dc00500021ad4002800106d202ec00081b701e604a47b782991eae2e6a094c0050002016c5988f891d92302410581288533172c2e480bb0a9613cc18d80af000a000402785710aca3dbc02e8f57175e3b243ae81a704a2066c5fd8c13040a06f40d440f3861e0e4419b8f6f1e8203ca0dbc5d70cf903ce002875d1f56016c0578001009e3e24764820b02522b2460740bb863602bc00280010b9a17242e7809d071a0e7c1d2875d0bf206dc6068379191e066c096807b17e202ec1f98b27150e0a6407945f9800a0e943ae83a3071a028404e80af0002013c2e685cf0fd6302403c8203033604b40488bed0176031c30f8bcd0dca040c31480ef0bf2088c61c41b7800a0e943ae839f071a027418d80af000217342e485cf036e29f46058c9100f2080c0cd812d17de02ec1f98b27150e03ce14b80f2836f2c747d58005074a1d741c680a1013a02bc000804f0b9a173c344819b025a009405d80c7036213cc64081b70d06080c36c8c5117c62f0c31583f314551a2658e8fab000a0e943ae838d015e2ffc1018688963b00141d2875d073e0e3404e80af000217342e78b23187629f46058c91040a01e458e4b23800a0e943ae838d013a00042e685cb0b9e2c8c0cd812d004a077c5a08203168b08146184b41859a01ec19b80af009e06dc048861f0dca1a045f08312964700141d2875d071a02bc5fd8205036e13d4609431b800a000418d86b59e1e301218dc00500020da4057831b000a000459186b516623c3c6044a9780fa0e1a35ac5cb0b9a02bc18d8f6f1d562c8c54b820300f20014000804f1e921d745cd80910c361bd43468b4119260d3c35a4b41815e3a141d4834f094e3272591c0af06362a5c1018079000a013c1c883371e821d742fb43699e1e303218dc005074a1d741d1839f071a028404e8a97040601e4000804f0b9a173c048861f0dca18a418d85f906d230341bc819b025a2fc405d80c707e628ac5e945f9800a000402785cd0b9e30240cd812d17da009405d80c7179a040c0778221035d0da60028001009e17342e78689181632440cd812d17de02ec06383f314562f3a18dca9700f2080c00283a50eba0e3402780910c3a1bdc2fc83a3073e02741b48b23187a0c6c647436980f200145dd8001009e17342e78c0918723214096816d06d202ec063800d005e2f32591c005074a1d741cf838d013a00042e685cf0d12302c6488c3b163b066c0968bef0176243e111890e952f00140008a971f563c3c5ff4a97963a00140008a971ede01741878baf1ec6313c6188c5300f60e3c102834f1eae1d7435a4a97963a001404e839f074a0e8c54b87eb14fa1d74102831a963b02a40588f7a863701ec1c68005009e024430f86e50d021a2460683791886066c18d8bf08fd7001400085cd0b96173c60487eb18952a5e00280010b9a172c2e78bfb0fd630c253ec005000217342e585cf181631343f5cf4302591d760a4814d17e6066c607468980f6320a312cc4d1f4e30920dbc04f00f63d446404005815e00120d3c1b7034d07261328223143103b604882cd062d0016000800501da0e340e4806303920e341ca83990b9a172464a8c8f1ed612620e4c38d0b9a17241c8838f173612645988f6b190903b609e80ed0392001403183a3191103b60e480051cf207240028fab00ee03b402785c90b96152c62784f318ea3e9464b8203067a3d3a1bcc3a5192903b60e480051f5603b40278077073e323c63a8c4f059a080c04883179f7218720e4c13d062e00140e483791e323d046344379862e189400085c90b9e0acc0e480ed0bae17342e58479096221545dc82090ffa071c3ae43178392001403b804f062e1fac048861b0dea1a341bc8b311e8e322a1bcc077009e072400283170fd6024430d86f50d1a072400284a719190c5e0e48379066e0c3c0028fab1e8231dc076805f0b9a172c2e78c511d32099418b8c9086f30cdc0028fab01da01dc02783788cfb01f4041838686f311e433f867c862f1ec453e837905da0d7a0e4c005062e3c640e483a318b918960028f190c49072618b80051e320e946348317000a00042e485cf056e09041d285d7096204f47d580ed00ee013c2e685cb157a1a24048885503922d345a0847f164521562e685c90b9e2a5c548847f150d1a261cf8317000a00042e485cf056e090409e804f0c3e1b94314868917de041c06083f301e11a2630e86f70d1203b403b8854957b175c25885cd17c6129c1f98b1c90ab0b341b54317800a3eac0768077009e0e941cf83a30e9a0c5c6388c4b190a080c048861d0dee)) (q (ReplayFast.packedGroup 6 0x7840ed81450122187437b864d1f3a000c0b5808701760a6e61481f9176507260e583a50b9e014402a871517da055c7c440bb8406076c0a280bb0122186c37a868d02c23a120d3c1db1f56069c62741a9800a072c0ed8fab1e62172c2e48007074a152c27981450236016c2ae856d0572082407984ed035209940e480bb062e098e05980ab1765076e1ca8f3e8393173c02a87430f6e1d640c48c228177080c05c814500b6024431086d90cde17d411080bb035d06a60e58fab189e3cdc0d3cc53189602cc0d2c33500aa0b3418f8314823700045bc85f917122e145ca8203071e015416680ed866a3d3a003c0051f563cc43a6800718e631dc2218c77072e3eac0e58c750c5631c433f805501d9001e0028fab000e31341328c910bae17342e784b1191e0c642538a9109022a22003c74d000a3eac79881a50172072c0ed8263053606a410781e10236318c05980910c3a1bdc32686330c361bd43468c690886001c625831b18a5046e05c820f03c23eac14d81db0bae12c43a681c90122186c30e86f50dee1a34319864d034e32546278443000f09947ce80070235069e0d38c9d19160cd41d441a78e9a3eac22181a7046a183c42a8265157906a67d5829b04c6072c0ed81c903510a6e1018c51189e110c33f4263871a0e545db41c98bae12c47d580b3192a072462741db8bae12c42e780551896322c6448265094e1eca0e5c3a3166106a607980b90e9a3eac798855d0b9a15b42e780910c3a1bdc326820909da06a464a8c4f1852110c132816b1526235c0c481ca835315b42ae84ed0122188436c866f0c3e1b94340861d0dee1934319861b0dea1a342eb84b11f5617340d482630886076c2ff42639f56016c6288c9d04ca29dc14d84f30a0e322c19a831483b717342e7844303b609940b581cb03122a4a0edc5cd18a6129c78d851b167d06a62e685cf182e30ac132844304c506960008b7904ca0de2099c057007a01ba094cf3b173103de310809080db00e402b8f1e800b00140368c0517f608140298c0b00f604ec051809b0b92172c2e7854b18263034279838f01ee3e9c7d781df17f22e7c0b381bb025103de6058c0d071e028c2e485cb0a9613cc6098f6f17f600045b9813b026602b407b8b9e82670814029800116e606a40dd80f317f104a605681a480db175c461806c81e700f4758406d81e601b400280a30b92172c2a584f318f631d461b8c7300022dfc0948133175203de01c8097013e175c07b4133871e189c029800116fe01dc09d8097013e02b40d281bb02663cf20dbc857173101b60948077000a04ec051809b0ae215942e485cb0a9613cc0368c3b1926014c10281b704a22fbc060822303b605b40d586430c7e1adc372862d0cda03bc0ae85f483b7172c2e78c4d0c4a076c0dd8209117a22fa0dbcc8f061e04ec051809f02ae1ad46488b9b0122186c37a868d1e360ca41a08f8d18fd01b62eb88c30ae215940368251000a04a403b8097013e00042eb80f3183606dc132836716ee00e407b4367812e027c000836704463c445b8436782da014c05185c90b96152c279813b0bae17342e78a21143206ac1c183670c86011435b8623012217e41aa8e7a836f025c04f80011e222de2036c0050b96025c04f809b0b9e06dc7d781df002a01b4000852182622daa1bcc5d7096200042e685cf092e2e345c48263894e2a420dbc00502ae175c2588097013e06dc78883868393099434141b78002125c5c68b7904ca2152094c00501463dba002cc6f000902ee00a806c810f3d540434005817604a460280050eb904a63a680059eae001207bc38306aa01ba05dc5710aca02ec128800101ee30146058b7317fe015c05c8129074606da094cbfb17ba088c11885230a422da42e685bf0b92173c0028c09181e0fcc5288a17148e1794131812881ef02ec07b837900ba0e8c7ab85d7039202e434443798ae2159412880f31e6217347b7800506f231cc61b8c7118ee2fa41f98443148e240c0d0854316410de60028f6f04ca0e347a585d7096218a45f38379018230ec6428c910d6a243a314c5cd0b9e286442a8c3f04462fca1bcc38d0b9e110c5f38c3f06f2030411180b31436024430f86e50c52057c07741c98ae2159412880010b9a173c5bb8b7116fe125c0e440f78ae2159412880010bae2de46248c4d18622f8c02b80b9044603dc1d18689952e029207bcbe30b9a00146258c5107e6110c52340bb80b203cc00080f716e6303405c80b3017606de0db80a481ef03dc02c80010d123dbc7ab87eb171a02e4052801100022e3402c806c8fd7175c7ab84b1061e016400085cf0fd6125c5d08443017209946478bc101491fae2eb8f570962016400085cd10aa09945bf8c750172129c3fc80a48d1303dc07983a5017618ac35a868901660de235ac0b3191d1a2613285d709621a0e22188548c5702cc63a45f9800202cc5c44073807e01ca07bc00116f202e402c80f70883029400f80f881ef3134627838f1862014c0008b7901e63cc41d283a301ee02440568ba3062f00e478f40f7989a312c1668bff18a2110c1c78f31062d03ce0798203040230da079cb45189102ee1d18f4b074a0e3479880910c36187430f86210dea1bdc37286d90d1a18cc31f866f017603cc07b8c0d181e129c1d5443f888631a207bc38d07463d2c048861d0dee) (ReplayFast.packedGroup 6 0x4c0c847438bbe0e0a38ac471087d1c2616783531d35156627c860f0ab11c167cf82d11d01122e03f848b090e0294381c019024d1c060a780cd024911462288324833315e40bc802b098a0662077c149044603ba37fc1251e1a03541f241cd840205b4132822303991bf60aa80f8825b134409646fb804e0324065811b0def13fc28185788c7b0b6c16c85788a4711d41c141cd8a4607320d1c1690c8218f40d146f580823aa2376c35700dd1b9602c815501491b8e16185e08dc30d3403286dd8c2a17d41d646db89863af236cc4610ab91b5e0fd8e6e8da307ec2f046cf856a085475246cd82b23a2a365c2c906251b1629f80a48d871a14186423d848a08f42bc46bd87420c6a35dc4c308b11ade1d08e9a8d6b07f42f046b38cc61be2354c2cf1d350ebe5d383ae8d4b16042f046a3843a037234ec2cf0235193e23b85e08a47148c32746938be20ad2344c1551eb91a1e167830c8d0b0b5416985788d0700ec7414681818a215c07c467f818a03e2291cf610a45093e1948438848f091c2b5824e80a7014c78346098b82182233cc0b11ed919de1c98f1a8ceb081478a46718b823d62337c5c11cd919b62c08e8c80c704fc031466b80ea295224bc5c71ed1000600084968cbb011c0c846578b823b7232ac34d1d3919462e78eb280cf013c0334065809e0192034c04f00d114a62e185288a57170c29545278b86149a292c5c30a4911262e28448888b171422244e38afa138a272c57d09c9068e02981a28627015418941ab80a606aa078c05101e103be02880ee86d701ec1b543cf8afe0f3a1e8c57f07a10f362bf83cc839b01e40e645af8af616ba2f3c5c10bcd099e2e382668897171422544478b8a111a135c5c704d509a62e382688b6715ec2d943cb8afe0f2a2f4c5c10bd1139e2be84e689bf15f426f44e18afa1382326c0591e75192e37686e08c871bb4366463f8dda1a8a31dc6ed0cb918e637686c28b771bf42dd46378dfa1952006c6e5001918d637286a889071bd424146338dea1a1a318c6770ce918b633b866a8c5719dc32b46298cee192a313c6770c61189635e86ba8c471af435946218d7a1a9230fc6bd0d39187635e86348c371b6c36b460f8db61b3a2ffc6db0d8914ce38485328bf71c2436845f98e121b2a2fac6710d2517ce35b863a8bd71b6431c45e58dee19e22eac7050ba916fe38185d48b771bec2ea45b98e0217522aec6ff0ba9156637185588a671b742ac400d8bf60032291c05318bd148606080511e5113c62e28f9a89df17042f544ed8b3e16da275c0811d8907c604081f088bb160c27641af80b606ba0d9c05b036506c602d81b0836b016c0da41df8102077a0ebc08103ad076604081d883bb02040ee427f8b9e09fa22dc5c90be50f7e2c283de88af173422b44598b9614ca22ac5cd08b110fe2e6845a87cb173422a432180ba0c8207fc05901fd01c602b8070811f01f404740f980b203e21f1c58309e10f862c184ee87bb16141f243ab8b0a0f821bcc58507b90da62c283e280df015c03743678b0216e2193c5810b750a162e782848503173c140427d8b9e09f2192c07f1cc9049e03f8126824b01fc092412b80fe04aa191c5cd08b90c7e02e832286370174192400586ca00120a2c08102890c660008f5a862f167c768431585ae3a4a14dc03d1cf50a660008b8c84c700045c5423180022e220edc001170d072e0008b84839300045c041b780022de20d4c00116ed069e0008b74834b00045b8419b80022db20b5c00116fd059e0008b94825b133c01541298d1a0eaa08dc05d064d021e1d28494800b000c2b88565000a066c1b44005800617242e78005056229bc002808700063e2c0948090810f046c00185c90b9e001415b81b7010d046e00180051f16024408d812980723c0c780806f000617242e782b70146175c7b783550705046e00180051f16300c00285d70006046c7c585c90b9e0adc0ac82b1188e12c410484eb0b9a172442a81c712de25b423f89688237000c2e485cf056e05647c5843e800b046c0018005025a02e47918128825b000c791831682370244002c2210009021e00085210461001663785cf0006172416082b3012e3d9c7b2809b000a083c04f8f110bb203cc0ff400580022ddc5bc82010009018e05e810101dd000e0318003010e00045bf8a3300b63aba043c06300b6000c08d80b9010d046e031800300022e1c0a0807b1f56016c03f85cd0b92172c2e781cb023613cc2a581b10146009409641458b96173c0ef409180022df2031c00300c600040488b7e817712a41d340638006018c048c0b900ae021e03f85cd0b9e2992031c19b00fe00045bb8b8716e208140a08223000b01ec02980010b96173c5c485f9071e024430f86e50c7e00140d5816702da077c5bc4005800217242e584f30a960e8c5ca84f51709000e001800500022dcc02d80b91e22306a003c09701321272001c007000a17242e583a50396152c279800318e60a6463a862b18e2069463d4003800a172400381cb1f563cc42e681450006313464786b5190a324c101805507220cd431b4003828a00142e485cb000e0e942a584f303963eac798811b017206a410781a704ca0724001820303c2072c0ed80b90b92172c2a584f300b602cc055826300c60a6c01c82cd02d601bc7ce83290ca21a1418a40038406)))) (q (q (q (ReplayFast.packedGroup 6 0x155c1e384e483e307c435d476386ea0e223afc4c11d791d6e59085248ea71afc2fd852485e30bc4181802a8ea314e40c481e88e7306846fa46b3841206560ca87390f7e15ec3c8875b0f7218b43da87af0d661ba42dd85c10b861f0429e87bc8d67119c23087ad17d21ec20f2c57b083a11a43d941e388d6036c5f841958c5a0654041807d08ee0e1a0cac1e50d661f8c40484670ebe1d8c5f0809b010601f40088081004201fc1c384710ffe04643a888110d7614f44068195056e06bc3a9818903c61e0a3abc4670afe1ca61088297175d1ace35987ed02be1ca2395c59f06cd1ace04e809b0d6612543b18bf917c201fc3ab872b01d6361408c815f0ff11cbe1668f248e571cac23d872e8eaf01fc6db875702321caa3abc0eb1b2d1ace5fc8367013a026c041807f0ad2167424d832283cb1acc0f287a30c5b11d433e41e597c22fe43ab86b30f322fa40f28bff0ff107962bd807d0102008403f8465023208442e38db31a6636140f285d50c5a09a411181af1b611e6633e87570d6611d422f82110b1e15ec2e3808301021f6c23887f9076a04643a888070d76116440184b70a7239d23a8c2110a6e2fca3a0c61f07951ace3ab857b0b8e11a43a086b3179e1e6437c8be90d561e7c08c84f10f391ace3a084690eae15ec2e38bf90ea214e42dd86e90d66398c20387d48d672fe43ab87410af611a42e387510a7216ec37485d50c5a08445f486b304d2046473184070fcd1ace5f48bf90eae1d0435987a502321ea23d2cbe917f21d5c3a086b30f4a1ea629e88008f4b0a5c1478be917f21d5c3a086b308d215ec2e387510a721be4355849f013a026c041808109e21fdc24a845b0ace1162359c57b08d2171c3a885390df21aac108858f0d662fa43d287fd17a613c43f947a58b8e14e437c85fb038e1e5e25d85268d67171c29c86f9010601fc3f081c709761acc299811907621c543eb47518b1e11a42bd85c7010601f4040807f0ea216ec3748ed9080e1e5c3f986bb0fdd1e5e0e38db3026235023a8c08300fa020429b87510d761f8423b830507111d4624f809d013601fc3ee880b17d214f43fd8499101e046423e8db68e8311a43ab857b0b8e2fe420987410ea2163c76c86e90dce16ec73485370a72202c29e880f0f4a17a23a8c41308d215ec5e785bb0dd23b642c6879c8e83020c04086bb082611a42bd85c70e821d4404180810d761eac0e38e050a3a144c3cb87a9181713045ddc2fb1d791d4673186e9177616ea3a0c469082615ec2e387510b761ba473187408ea3020c04086bb0a6e1d42604c07d00220204010819703fd301621483788f5f398c20387ae8f73020c04085370a721ef435d87b8980711b42f04bff88e619f25fec1311a492f8e2bd82970cdd1e963d28297101d078e5fe81e317c636ba5fecd2b1a62088c69a4bfb8b0617825fcc73904b52fce0e386b297df12ec27047839ba6361c1118dca8eef0ed41e64739804206bc5f087390ec600440498e830e3e2fa43b2873d0eee04643c180eb0ee91e0e03f8d8319720684030878309da1db25f4c08300fe11bc5f4473997de1ce43b14bef8e3e036c3b847398ee21d9400f801101ba2f8439c871f00fe1ddc3ba811901d6353a5dcc59b1da91ce600f801101ba026c041807f08e2115421f847907622fbc24382b717e61ce414b8bb897e72fb43ba4bef97de1cbc5f687ec97e30ecc20183cc97df057c38f4bed88d6166c075840301b60fe476783cc97d30ee421f4be7802200840c84be39b5a088c6c04be18136007c07f46b38b8e020403f826b17fa1aca334c61b0cd12f7e2dc85ff09bd200640082970f3d2f760ff80110042065a42bc8570a4d2f4e08c87fc97771d5c29b8786975f171c5d74bb980fa01fc5dc8bba8c07180c3864227844e181e30386f2979f020c04085370a722f3c3d5466b88fa111a30cc02d00ca18643354bcf8d761e925e6c605079925be4b7855c97872c741e54bc18af616b437486c10b76154c2704bbb9abe04d469a4bb9825e04c46934bb782f606c25d9c349037e136c4774baf8a6e071c37c866304cd2ea60c081830af12e8e0b981b09743054413c8124973f16442f44b9b87460c6a383c7070dcd2e6673885ae972b12ec2724b8d97ee029403f8ea4971715ec5468e6297133e042234b8784aa0c9a5c2c04701c52e065d383a88c9330743244b7f809600aa5bec5a70af12c8e1cd8b2296f30a7410a827c96ef0a3c1624b75897213825b9c3b307fa0f325b8c5f90d7d2db6312870e96d71a643864b698a3216b25a6c47306f1039e063812481c3039c00980e0968b15cc75e4b4187721982598c3b906f12c9e2158ac896470b5c1904b2189be18e436a4b1d8c3e16fa564c46f07720f7a55ec3b906d12a5e2e585e0952311c42c4837515220f92549c3b9060a0da2548c4790bcd2a2634c83ca950f16e453fc61b0a55194e2fd865294fb0c141f04a7783a60a0a537c3fb095d199e34c866694cb11c41ba83e494ab131c0154a338b123b643738a2b9cd2179a510c47d0891286630f86f11db125be34c83cc92d3162476c490f898e1314015490387720f9246bc2890bc1112e231844a918709b42f048bd88021eca42bc61b0b712156261845c8fd72a342d647b783a609f23d9ca8d1db11d7627886af0dd63b623acc4bb0a55112e1da844a8e9b) (ReplayFast.packedGroup 6 0x2016643834318f9200619d88009007017402b8ea71a41200619b833d1cad19760fb865c834706e40d147078e0e3e123ffcccd0f8f0a2409247778b3a3b423a4c5cd0939120e00e800f0b0a160c1864129890604a20edc00503b51ae6231877682e31d240b845338a660d341a78e4c8a6739141a88e4882e305c402e8057195e35d41a7805d1aed05c60b883370f8d05c602b86b9196105be0b8816f0a651fe62d687f78a661b9a3f9c6050b591fc61978d028fbf12ec29a84e08fb3130422e47cf840a2f223e5c3311c7d1f1e19e8d7a8f870cc470a47ad826a04bc69b424f849e0d34194832708722f8438d47938b12179a3a2c1fb041d093e193824f083a10143fa424f80ba093c02b87451a1d093e1938057066a0cdc199824f1a411d861498ee88e970b341b54703813e1c0a3a4c019001e03723a2c329064e10e2390c79b19dd1ae602e8057196e0cd465743278e8a1c840838745064e1ae4390876100b6016400c800f0f86043421680e31ab635440de88068e8b0c9c35c87210ec2016402b8019001e1d143e1842d01c61f7a3a2c3270d721c843b0805d00b6015c00c800f0f86040421680e3196e32a4657880909ea15044074327813e1ae439083270142017402d8059175e1d2c24d87ad0e921f1c07587930e8a14242ba85f104a11f1e02e805900ae331c19a8cbe8f5b017402c834f066e041c6d047458e8a201c03081630e92201402e80570f591d1602e80570e8a1f1c3e580610f5b14541888d128e431ae439681610e411ae635c871a8f4f016402b8b788f370cdc1a18e128d731d8400c800f0f8a1e6c21680e30d721e9c02d8059020e04346a847a780b6015c00c800f01c61eb465446b98f8a1d843cd842d00ba015c1af82e10f9e1cec2da87d90d721cec0dd8019001e038c02e805700361fc43d68caf194e0b0427a8197195a1fcc11187a68fe3006400780e300b2015c3efc7ad19491ae602c80570d72331a3ecc019001e038c02c81bd0d7204346ad46b98032003c07186b900b6015c6b5810319c91ae63fc8019001e038c02b801b0d721fcc0cb87f7020606e46b246b98d721fe23e7c76107f60d9c2c3859f0e961f6440087cf09ea38a23e7c7a70fbe20143f88467076603ac40147c58b42094c1b3479b8ec20c9c02c80570ed61f3c3e28337066a331c3fc80590f8a0cdc02b8335198e0cac68485b5003a003c3cd87f3061a0f6c3fbc101196d1e6e02b87c5066a016c19b8ce50fee0684188879a8fef016402b8cc700b633943d38223058233f23e2c05d00b6015c3e28cdf1a261fdc0dd87ff19a91fde02b805d00b21fdc65f47c580ba01641a780610f8a36825d7c05d00ae1e54727834f1a211f3e193805706ce1d2c3ec8795866e0cd4691476180ba016402b8761175e2f3c77083611da21c8c3ca874b0f9e03ac6d34bcf97e61d8412a8bce97e716847684baf8ec20c9c5d7805d00ae347c19b8e4a97c3017402c8337020e36725e9c3b307951d8602e805706c21f4a35cc76103421e02193c3270d722ebe3a58ed08fa72ebc3e987e9083e1f3a3e9c409081a1f4a5d7c72d0e461014393474b8142027c5d743278d72395402c8da300ba0c9c1f68e46864f1ae41938bd317c2094c3a5879b03420c5c3f84be18f8e1fa40b1872697a7016402d80571bfe338c6c8810b0e4d0c9e35c832700b2017402d8e251c3a365c6f983ed1da2167c2d087f10f3606843a543278142027c1934bcf8142027c7128327864e2ebe2ce849a8e8f33cc0848cba8d73028404f86b909361d1a5bcc8111956016402b8b21820232ea408c107021a354a407c7cb02c62012406ccc1020232c2405c5cd1dad1d1e38d880d0032003c3a380dd10151d1e02d8059020e1d1c6c8480b80b2015c405474780ba01646d58d9f067a06f43a3480d8e361ae42168809813e028424d8019001e038c02c80571012202e66281011969202602c8107021a3562403c74f02c61d12400c05b00b2015c00c800f19c6364408180e31ad11f6602e8e1c8f430aec31887108f271e840b187928f871f4c39181630f851eae083810d1aa91d263f481630f8d1ae63fd805d00b21ae43a482530f561d1c3ec87f91b361ff619e8da48fb3016402b87f919811f263f9830c8f8b094c3fc47ab8e92003c00d8f870ff91d263a4815d02c21cb23a4c7c902be1c8235cc7fb07f610b435c473f8f5a1c6a392c7ab0ea91ae602e805706be0b8439f82530d721c943ec81630f891ae63bc84670e921c9c1d986b907951d260b187668e7f0b84400874b0e9e1d2439f87f90b36119c1d9880387f23b3c1e548018ffa1ffe007801b1f0e09523fec05b00ae1ff43ff8dcf037a335a3ffc05b00ae06ec0df8ce08ffb016c02b8d1d1bfa06e46f047fb8b3a0d9a399c7330e460c4439347f98e2e1fde3a580eb0e7d1fce02e805b0fdf130428447ed8ae615dc0c247e783be076410a87e3851209fa3f0c14f01f11f76164832d06251efe01c87be86b300fc1ac47db82fe06ba3ebc2df0af11f5600a80dc8f8308040d547bf816a01ba3dec5b90c3614923dcc7051d0d1ed61438b788f630d9429247af907a036c4e847ad81b61dba3d5c77d03121cea220c05908811ea637486c109bd1e962e782870bc11e8e2c585ac8f3f00ec73d479d885a19823ccc4bb09bd1e462d282a508b51e0e2c485ac878f)) (q (ReplayFast.packedGroup 6 0x311e0b089f48b63036c2d84c43802e065a358cc0d0d62269a53fc45b0ab61782358c9ab135e112c25d8a7f0d611dce18884f683db1dcc2e6847108ae15840f64c3f85ca3aea61ec61f0de21e0a61dc2fd071530e61848c37831e0f82615c2fb06bd1dce615877298631bac7c24c2b88e212c2611c57b0afe275a4cfc5bb0dd23e123b9c77308e217346158c2306ca07144cf4c2b8ee60db40418779151130a627a8702984b17042dd86e90f051dae00e876a8feb10442098af88efb104c1fe87f48ee71dcc3be801503bd308e2c181ed83da17825ebc59d08b52f460b089a68efb07bc23887730b9a07b43be4a87880e21d23bec5e103be00940728a87026a1df23b9c1ef08e20db42e681c501060a242f087731513082c6114a8797ae129c5e8477d9762129c5da477386ca0e2c17085830b021dbc3be8bcf17c21e143b984bb0a560ecc54486d4933f27d44cf8a8713f1308e09080a4983b3dd42f44a878afa2a1a60dc5c3150f14d425d8a86982f16243d94a8d951a16ca5f6c4a917da129471e4c138b12163c4c74c0d936614d44d7499f8b8e170c4cf41718afe1e143c485c302e21eca603c4110826271a602c5c10b86283a5f6c3c9094a35e25f5c4070f652f86209841510852f3e3be85350f09069628581a48e73144c39c46fb87461bea3e4c5750f911f9619e87e48ec711c43b14b9587662fb2510c461144119de05986768cdf15ec33747c788e630120bec17d0f8d0dae1c7836a8da3054c3684b7382a6093a3f0c53517291a4e06687e08ca30a5432b452f82b21a4a095c46716e5018e028806281430a1c328409f8b9a173c09580270b963c340518f9f02a2000a000c09f00ae01740e585cd01421724000849d053111460a9845089d714bc2754bad85a20da25d0c4570aee3a925c1c3a10e112dbe2b5827c900b18147334803885212ba400c173035d1ff610a82488fe316342d647e988560c5a3e9c50f031214e45ba47cf804a004c0cb47c984fe0a1414484ea8e8b02dc3a247c7845606ca3e0c5a7049a1ea62ba85088f4f041c3e7474f8aee093239bc3a502b217c424c473582da1f02399c81119e51cc623983de8e5b0cdc32445338a663a9a32ac5331a3a19546904533900214ca393c3b908ad1c5e0a980e68e2715e434284cd00551c0e2c48efb0bcd0dae165836a856f0adc15a82871d4905ee0bd81d88da30e742298498891705cc0d94483808a023a130c4030812103c58941a58b1612e43d485ae82e3104c20087e8803b1b4400e826102e2069419b848300b21c5a241c4830702122a241c3290662120c38941a582e2007402c80570e5a015c00e805916de1b440d282610e06122a368c01d04c21c9c368472d826a327a368c057003a01640b88b830da2327a393c059066e1ff238bc1351a591c4e02c8057034a1782241c05909062faa368c7c7025e32e2245c0590fe20cc419b8d98803b09842458331066e0cf400e8e3e8bd711dc1b4448b803a098402b8be0864f0ca421b40ef87620f2a026c463076a0f2a00ec0ef0652007424f8439003a127c0b8810104c22f3c193401d82e20404077804d04c20ca400e800f0e5a122c2da842b0f921cca245c17102020ca40778735086e03bc1fd826106521c9c182873307e60fd439885170b5a1b9c73485e70a821cda127c453024d067e0c883e082cb11c409340f7826a04bc69c40ef9006098204ac475096901360b880d90f4e1b4402b8cf104c20e440b88059197602f402d8cdd013e02540268713027e02cc127872d0e9e3ce4077806301e233ac11083f319ea067c07b85eb02ca0ae409782b5091633220cfc05700b633740cf87168e9f015c02c8cbb027e016c66e804d003217f41028201025e33ac5d08ce68da3098419e83371c45052e0a583f301e11926324834306923922324ce31069e38d2127c49f049d09863e98171021a02bc04f809500ba016c00c800f026a04bc3688df71a8a36fc047812503c2098478e81ef1bba381c320816904021922381c3810bc11b460b8809f00321f4c1a186d1024e04d4381805d00ae072c3a78bad1dad1ffe23883868e9f1c0c3e9874f013e0064093847100ba015c0e5837d100a17823a7c09f0032049c238805d00ae072c194838309061782368c12f00ba015c0e58c070f5a36d46dc83810da11c0e0b8805d00ae072c2ee85df0e9e12c409787030f5a1b446da47038e061f1c2298e868e9f30343a7817100ba1eb42ef85dd00ba015c0e586e30ffd303e0978dbe8e9f1f4c02e87c717063514127805b00ba34fc2ef85dd00ae072c04a86e30e9e083c0dc81f71a7530363e98171021a017470c824f0e592e0e09a81708f8f027c04a8019001e1f1c04747ff812a1d12127c4a7049d1f4e3e981710ffe015c02e8b83039639ba3ffc05d00ae04d4650809f012a017402b8019001e04bc3ff808e8fa71f4c0b84bff9d7a2fe62b9836897e70c143af47d380ae017402c8cbf06521f4c6878439064e343408084a70e592f863f28d09065634725d0cba119911fc602c8057197a0cac66047e5866a1fc2000c4790142027c02c8057003a00642e681a51f423bc41f980010fc92f3e1f987268da3025437186d1041d2f2630285b2975f32ac6b683371add2de61888df8901f163476c4809866e3882403c34d1c31200e02e805710023a9c40183331a39) (ReplayFast.packedGroup 6 0x166c18884fd17ae1894156826d170a029405b87ad116d13f65068eeb0a221bbc30784fd034222da3aacc8b1db11a6623584710b9e160c2f0854116462db41b6837101060d943aa85370b8615fc2ae85b90d32186c29284b7097e27844e18ebb05c23af23aaca890a821d5449d8929125e24cc25f8311190624fc5eb8625055a09b45c280a5016e22743d6c7ad0a2a35da641c59919061444645c6ef0c1e13da537c0ef181a29ba626c4b90b163dc2537ca890a821ef452aca07131624f45008193116e06d40c489b38a1e06846e847bd88d615fc2a083650efa1e043de477d8a6a14dc49c4773882627da3a9c433062d03be23884b101dd07a625f877281df03bc23881e90b061e943be462587c611741848a5483d303bc2388c0d06ca24c44ea89d10c4a14dc0f44625831222aa0f4c4bb0ea607a2310cc4d161d112e31286210c3e164c1d9847f0895066623885cf033103be23884b10b9e3034238808316da29bc0cc846b0b061e942bf8365180a03bc4d2892d136614dc2df85b90c3e186c63889b10ebe0b8464540ef980a173c606847101de020c5b68a6f08d6160c2bf837106ca1f840b089fb13f21de429b85bf0b72187c30d8c7113ee1f6418b859f0ebe0fec1708309079600ac1d88178991b1684640c4331da12f0e200841715b903be04185cf181a11c45b68a6f033211ac2c187a50afe2f0c07787e102c227e44df8537082e309428e88b08fc3058449b40ef980a160c2bf85cf128227f450789c90a6e104c2df855d0fc2187c37582151dd6282c26085a71d7a15e417080ee83330bec1c58ebd1ea615d4615805d03312f0e235857f06ca30144db892d136626b429b84130b72309430d8c711362302c4d2851d114d06662c182fb07163af41f185730ace010c0cc47e78afe2f0a3f0c57f131e27f42c784670fcd07a625d85350fc20b841c580850a4a194c0f44a6f981a11ac2bf847106da020c6028c81127a283c50085390b761c2c646898b14de28342c087a503da26ca537c46b0afe30142ae86eb0f0a11c453789b30f4a1584647845694df262c15c8e6314de1ac2646c78508e232344d98c17191f04847644c8d82c212c44fc4c8b9d7626a2644c5810f49321e1b287809907105c7314c8188d611c41b28c8319023014235857f0b9e281449c89af0a6e0a1c3528a030b121ecc20d883c99070d946418c7e990b05840ae883a990711ac640c57f0f0131fe0ae883c98fb10bc76847bd8b8627fc25f87bc963b162c58e47d785ba1f5a63ac40108262ca20cfc029002e067a638c4bf0a49305e1438215053a09fa0cfc2df05a2067a606c0e508d22f44072845f0962273a5e8c46b01c91e8e28587a2979f10044ee4b6d8782048c22b40a18ad6028258ec50b0b5d2a2615586cf8b4a116a1e8cb1d07a10dfe1ad803f06c105c61cf854a81cb05c407286cf06f60dfc0518f9f05be3af21bfc1711cee0dfa367ca8901c90dfe041839f182903960728171041239dc144808316da0dfc0ff87cf179e2f4436780a302a23e7c75c8c428d9f049c3674bd184fa0a0410d8c71032d2f3e1448b6f055a151460a4b6f96de116a5b6c4b116d92e8629a85ba8893045c2244671939a27444d3897f139e275c4ea89d908fa14d414a867096db2db414480e5174205445e74ba185122e8413e4b6d851203945b68bcf9d4a2e862b188d696db173c14486a501ca05c41048127004e08747cf827d0a8a0a3c3be857f0d622e844fa89fd13f627a44ee85350b122db25d0c1610afe26ac4d489b7181a31d20b8c47102e22a262c188d682e311c425881708f1b170c25d85350f133a542704171841205c43becbd1139d05c604180e506da0a242388ba1024205c43bc8c1482e3173c14484710d4a308c0b88c0515121e345e787890efa305a544c0e50512020c1b6847115122e820b8c5cf051211c4352836d010629fc2a08c15096205c23c0c5c3097614d43de41718ede2f3c3c487810b1605c263dc6e90d5a397248ec51d0a22247263bc4770b0a235e2e788d696db120430444ab96da12aa63ac5c50b761c2c2774bad810600ac06e8bac98e7028c15a4b1f88fe2c7a638c013002e049c0518f9e98df0a2c3524c6986d2318e06380dc98bf15ec2be8a0298bb11dc17c8c4f018e0da2623cc47135d314e4da816113f531462e684770b0a235a627c47705f203741b44beb8b1a2faa626c40716011d6629a8758924f14644934bed84be30620f6c595052a17a2072c0e503da2fb2625cf9f05be0b4475e4c49830605d422e4c31873e3e7a5f6c39f03be00a47cf4b6998621c324cfc14f019a049a3f3c4130f6519562e0899e8a6710044f140e5873e0392225c3cb07ee0cac25542758a661952072c1ed04123e7c16f82d101ca07bc0f5870507c22fb42ed8275038a0d94611844b0d6109d67cf82dd05be2da42e78eab0fce09d462547e7839e1f8c3f3856b035e3cca5b4c59d16d12fb67cf82d103de0e2a5b4c5cf0af209d422d4a7f8b9e0ab453f444b8896308c0e28c488d6326cc0b089f88897306c4d740e583da3e7c16882df0412173c0e2811704f609e40f781eb0e0a0f846268027002e039416882df05ba0d94611838b0bb615e42c3844b18921ac2225c9d513de27e445b8a01141a112c5f68ed316d131367cf82df05ba16045eb8c4b8af2167c2a54c499836))) (q (q (ReplayFast.packedGroup 6 0x16b47388bee81df166c075847b01dd360636983650eb103be07784469713164c1db848117123b6a6bccbd71ab212526b5c4330eed35a612a87fa9acb11f423f887e993b170c64e4971897e25c26afc1a109f135661d28bd681df03bc1fc47d7873e1f5c7cf4d5581e60d7a3c6c57d0f19354602080e29a9f3af402581909953173c6544d419db239ac2f4475d8b1a1d7269fc0d101f534ee2dd8d398e16190a69bc36505c20e0a355c6ab088d34d621985bc8c87164c3214d3388f20a3c5eb4d3185e23af2671cce3087d2b862c88ae09a5b026424d4d2b8b761c2c2f34cad854232b2693c5c10b862d9a3f9c58d0fe63aea45ec58d11793496170875e96fb151424a4b0b8b0613045be466b876a19aa391c5c50b862c2a00ec01d0e45301e10d827c97872f0c6038cb910fa09845834bc39a4e2f0c6924d2795fe2c4c2058ad09a4b2bcc1ff8b2e9a3f16242c7858b14c5343e07c8246880b10144f24cf58b8a170c4f74ce78b1e16344c04ce3873a126a66bccd7106610244dd4cd7883e101441b4cd599aa27cc23d89e699ab11fc23e89da9993332441d840f13b933262108407106d2a362bd8a8c998b09fc1408081043532f603f8081050132e62108407083a219a65accb5081e108c56e4cb590d6102c440421b843608740154cad8502020465640a18142325a656c2a11d9932a613e84eb89d615e264bc2a108b531a62b483d31da131763d085e896df12043c94b2d8a122c7e1d18e9a82f305e40c84893842a0aac13f46af842a0aac13e40ef8c7e1aba072c0e501de0662358cb2d081e224a077c0e508de12c407280ef17321ac2461c5390349218e239842b095d03be07280ef033111161db84448e2711f458f41999cee11dc1cf8f9f0052009c00b82dd175903be07780e50b0a0ee4237845703321674461419981ca0ee423784570b0a03bc2e785e104e21e745b6808310c6167c0cc83070ed61c4a431c36d0a951d560af886283332dbc63440ef81ca066407284770b0a235c62e89fb01de170c49f853713e211841b2875518be1be43558e5d13c9323e2d384cd0af1321e05b808e98ef120423e8b2e98bb039463b80e501de06642bd85c306ca1d543be8c1b0f0215ec60d86f90d5627ac4fa8e5d13bd306e234846513d12e662c284770f491ece2bd87b291b7145c46d47eb8b16163459d475b8af61faa30ec34b068a0ce471845bf8aea09f2224c3fb0b65066623b84b081df03942c2846f0f4a03ba09cce710b5903be077875b01c903be0cc80e501de0ee4237830506f20fec3af84571732174c1b284b108d227dc60d84bf089103be0cc80e501de170c2bd85bf0c3a0c141dc846f06d2036422b81170271306e4fb8eeb137d04e609c8085071503be07781989187173c461845a81df14dc07283050ebe0ee4237837907f6115c5cc80ef127624bc25f858b1dd61444377860f09ee0c444994a7f810a3a020ccc0e503321d6e23784b118a506660778a7f01ca11bc2e984691836066407283b908de115c5cc84af077211bc1bc82e109760d944df85170eb506661dc846f08ae2e6425884bb126e26fc28b8c5d13fa15044fb858b0332277262ec3fb09761e0c37486c109c231460c488b0983712c44fa4a7f81de1df453f4b9985f231745b7c36900820e2a53fc57b0b860d942ae86eb0f0220f473389de927b11a44fd469988d226b2077cc5101cb1a644ea80ef01ca1d5449e40e5992e039249ec69901de273423289d10afa321a3dec5810b9e08542d0857881cb1a64077836501ca24f453f85830f4a082423a8b6f139a276449889cf13a614dc3de4a7f81ca24f434c80ef06ca27344eb89d913a214d425d87ad139e11f453f47bd88fa1ef2584c46508d22c225b7c4c11d7a0e7c17a8f9e8c47188c5884a7f8a4a3c243c94a55842a0a12338c53517321e62311c4071605112637486d30a4903963d6869913ae03bc4e68365139e03942a089d308922dbc4e84449963a1ba43568e5d139503960778699139a273c230844901ca1d52224c699139e03bc4e689d908fa275c2c484611846170c1b289d10a6a182460d86710b7e0a3c0e282150c46112414247bd98e23c24647469981de1a645b787bd0d322a242a08a7f14a9327e29c85ba927b03bc53f893c992b1e643a0c7410d8d1ef634c80ef0f7a2dbe53f87548f7b1a643de8a7f81de39dc0418289192a151453f8c14927b0a1c1508b6f073e24f47cf4c7b98f616b264ece950f3122de28988b68823104417283ca992f160446b8c9588be0392649c4750f49324623a88d6991f16442f34c8b89022ca2641c1891ce52f4628c89128d3303bc5e887550d3124f601481d88d331a640778bd108d615fc1b289ef180a283c500893d076a14e437c86ab1f061112606c02503b129be2098a569317036c42247ad88ea12c234cc46b0afe0d943c085c308d615fc077836501ca1eb437c86ab0eaa11ac4f58a05076a1a6422247ad8efa1d560cf8c308d3312044ef464388fe179a27ec437095d0666188851108161d52077c4fd01de11c4544854116da30340418365126227544e9897f0a6e12fc2cc85250daa18e4321869913a206644dc89cb062213dc28a88aa8d3315044e987d3115513f607784710a822db41b68371181a173c0418a6f0b0606642f08b230d322a242a089c513c61e144c58a0707fe) (ReplayFast.packedGroup 6 0xe543974447876e111a7d5c08100fe085414147a98ad61ea27d3c2ab14a93e96041808108b103b61ed830c815b015405680ec9f37020403f8f9a9f3b020403f828905013e6e14382809f2f177c17d838b1e3a0f8a7a7c4c1098a046c7a74f918052009c10f4bf988ee0c145fc4f8d804e0efc79bc7151e6e0f9209cc1390f31073e1448f89039e301a7c4c02b024633127c1c36d090a0f9235dc08101061aea61bc30b186d3e06263818d14f93dee23485ba9ef30cdc6104be18b0216145f089ca9eeb176c1c54be197c227727b9c8b113ea062449b4f719e4e1a9a7b7c585139d3db60e987b49ed7106c4e54f69823226f27b3c4b917bd3b160588ec4993b14d464e47f595e21fd456946878b06161434348978836220a446ce9909292206440888d112d3d962d382509ec7071c1354d5f8b32357a654c27b08a232a27adc2af01f10b7616e844f1f3d3d66687802a9eaf1614703c249049a055470380f88e2f1c5438b83e49eab0f642194f5388ee0c141bc4607852e163c2898efb0c0e3e12733c1531ccd3bee0d08efa80a3013c0288055197d3d462c285cd08de17823c9c47d0f253d3e17d8c2b01e60f8a7a5c46d024d3d2659282d100053d1e2c4867084cf0a5c10882669c1b15fc41a4ac7818e032c22b4a759c1a13d46f34a178ad2285a518cac714ea0a5c5184ee98b32068477443dd88ee0f726b0c57f08d616ea694cd29026235827a2c18914053d0e01e81788e8f00c403242378e8e044c0838d9481e306d40d8823702fd030606080f09e83343c06e4eed88e63bb215fc2bf0bc13cfe1f684249e7b00b40324f3b8b1e163451c4269842209a279bc15302493cd60ab8f5c9e6700f475e81969e6320ec41b847f10890b5e1cd82d702351d56798875515813cc60b0815d112d02ee19980ba9e530dd438a4f2588da121c22b46058c0a203a791c38f07513c7e0d68190900711cc4014c3d8766100461e83cc978315f45e0854f0a9a1e2278dc47707153c6623285ba9dcf100477389689e2b016466280cd0055180e2ca86030cad1f761cc87dc9e230e5416683129e1f0f24174472788de1c9a785cdf10446383a3bcc77902be1c6a784ce271c3613d46f84f07838e14aa781c47108ad030e08c84f0817b030c05e83cc9e0311bc3d24efb84220892778c3b307ed3bbe2038a329dd70bfc75e4bcd979a16b2774c211052208926c9c0eb1b253b9e374869717a51ede14487b697f32fe41f04edd85fe1d7a76ac50703613b3e23a8b289b6b14d46da47978a6a1e5a6c8c4771b213b362e48bfa961311ac58447998a6a1e62551c5c115452cc62378b309d8b0d0c01980649d8700f476f4c9f8afa327a1e8c57f07a13a762368e9c9d7300ec0374eb3891a12c2757c5c90bc13aa62a280a49d4f0db41f242a7854e029274ec48709610e2603e808307113a6603f8083087d3a56119857885ef131417b8ebc9d2715d42b3824a8a0b14142bc4e8d8b4e1422565c4c7031a11720efc53b03bd299e5338aca9bc7378c69081b91c0139e64e7804d13d107fe0ef81fe847308e42bc4b21838e079a408c811164232aa551c5c70b862a8a73bc5c7134539d617b83bb06d139c603f80811d4932ce0418cb29cdb0ecc56d4e6782b209fa732c093041d38c628e85111249384e24d84549bf300fc73d4dcf898611746e78d5780963af26a7cdcb041d330e04c820e9973067c7cf41778aea05dc6a7474d804a1d32659c2d1005530962bd8c2498ef31dc65981071aad31de080810d19852d0e6fc893e964b3e8400146fd849a1bf41244aa598ee2c9423f8b4294cf2a941488a6682eb130c22c817503ad2bf61b88382844f16241138968944715a459648f58b4e35042bc485d94462172467c293142522fe57e851311e921664678859117d32d665c8cb49c0f0934702c0d10af137fe04b82b29bf326840e38a0c9bbb393c3ca8e589ba70cd41a78cee83af075c22c4dcf898611647d6845c9a83085c6a04dcb8132152a6a0c2190055233e14a8297119d29e67778002946b16246a0485d94f20a5c51a485b90b621726dfc3b709023b926cfc5111151359623c8860942f15dc124488b85260a5450b48819aca222c2408880911b223423d888894d701240714a2794d60a5c5134a23852a0a4c511463b8c761c32687c0c9019615e25b4c21904912d5e0a9849a95670c4470e4ab1923206845ab487b84be343a3f5c5af1f0a1faa430cb690f2517be2f7857890bb2184559485b90b6100442d841b10b914ce299887a90b72ac4207885a8833372c6df841908062b9255ccd9f1d0d218655c840310c12c166cf838690eb105c211887490f72c14207887a9b972c1c43e840d15b136fe43883ff110d36e61b0837f1d0536de12f824682530e3c0944db5897614926d5c4811b5536ce0758d949b5f162438585e8963717042e18b1a9b5b0a5415d4dab876e3b0a6d3c25506cd368e2d08c7c8d571aac37c4d838b26360c2f34d9f873a1c126cec59f18f92ca621784b4911f2ca4207888e9b2f101c210888297d715ec5f54d9185f20e0a48dc5191235361617983689b073ddc1fc4c838a6a06246c14673897614d433945f7816617da5f7c53517dd1d76203875c81df0edc07746738a32320a31bc6370ce525de29c853512ed245e2858519122d360e28c8bee92cf14e429a896697df)) (q (ReplayFast.packedGroup 6 0x82412f86b3019a04bc60046d18c82082408686b28d871904018838d06522e0403246b38b02097c5e2468781621b82308c61117c11906009820b04121902308c5810b0a18441fe840713ad18462c086111edd19d61d1811a8c932ce428c89088c8f100456f46419d061482308c40113f514862c0825f16f50fd60228686879f176c2c1858500960e1c168830c8013002418941bf8376376c6fa81b919ed06ee0df81bd0376334a0dfcdcd037e337216ac28302a209f20bec177032505be0be816e839b0a4c14a8a1a82fb057c0ae88de82df20740b08814827f034c092413b852a233a03aca45150a0a4455a4053951e29441488aba80a3014476885cb0b02014c2f0847508e23a3a029c53f00a23b442b4853d0bbe12d4747849b02a63ca2028c0510a7614fc23c876b0b960fec02986db027e10ac25686a502de170409d85e70e161c44318817d00ea1f1416a81cd13250b567ca89a4839b160446b8efd041d01d603a883282fb2b3456f817d193e25740d5c1fb1d0105f62318ebf15b501d623c85e70e1a18fc38586c102fa1f3456a8ad3146e36ac5678489182a01d20bec3b31b0603ac4be416f8a7a272209fc0530a7a3afc249413b8b262b8203ac95b0fa623a2029c53f0ed614f4359805302a6029405b80750da21e9a03ac05302a61acc29f853d0e6e1272029cdf90a7e1acc17083fb00a214ec23c853d00a610ac0be8737093a055c0ac813b10de2194439886710d2165c03a413b8a7a27241fd813f02760d9c408858701b2179c3858697009a39b41e7413b87f604fc2da813b0bce1c2c34b804d15b60ecc6c18101079d04fe56a8acd159e165c1db85e71b061c440758631146e1f142d08251042a2a9c7ca8a7a80a714f40298492827716442ca8ad515d628ec02687c504a2085434f8aab0e7a2a0203ac5e716d60132029cf550d8501463248df90a761af402881cd0c9204ec029833d066a04fc0a98ccf00ea0f6c0b740758a761af4028813b00a60cd419e81cd00ea16d467840758a761af40288075027e056409d8053067a0cd467d864902a6333c0be8ce109ea088c4c4853b02fa094410c8a6b02df04bc658413f8a7e14ec35e8051039a1924359876b014a14f4410413b80ea14ec35e805102760cf419a8cc0827701d429d86bd00a204ec19b8cc680eb14ec35e8051039a1924359853f0ed614f40ab88210149014e3b5853f0a761af402881cd0c921acc09d83370a7a014c67e86cd02b2082c05b881b194620640248135196d014e29d86bd00a204ec19b8649039a014c1118ce505aa33da029c53b0d7a014409d833719ee14ec35e8051039a1dac29f86490d6604ec19b813f01662e4c5c7839100aa14f416a8ce5040a014c66881531036029460a80b71946206403a80490bfa32dc79c806280a7081402a80770cea17f418883f107ea3d8402981ab02d205bc32381c282771dac29d86bd00a2073432486b30b0234740578e2316ae3a2c366815702a638bc6d28dc3020e303c2908e970c2204c46a4813b1efa378432082d51bf9303e1108223036a37f25abc53b0d7a01440e6853f0c9214f404b820b016e206c6a48819009204d46bd4821800e1cdc24d46498a761af402880df0fca0ce471f83311a390ce619b832b1a11073613a80b900de00fc0e68339065e0cd471d41cd839a38fc1968e56839b0cac1998e4080a301443b5853f01be09d468986490d6614f40e68c1510361acc05280b71a8e206402481351aed206e215849a903320646e78375000d206618682d11d0e1e9e3ff84988d67004401186bb0d660c320e6c05101be344c32482750a7616040ab815902a636846e08e1f05aa07346fd42d58b9616040be83d301e107360e681311a8d0736716851f02763df46ef8f2103de38240dc81cc8277172c1c086e280a3037c02841298682391206fc0b900e101463b5853f056e14ec29e827501be34341a080b319fe0b54249849f0856001c24e817d0d9a04ec0ab815319be33e40288ccd040a01dc0948ca1026a0384657412986fa04a468542d585aa1cde3b584891d1602dc1ba8e8685ab14f429f82d516ae1b0e1ba843f18d210ca16ac4ad08e2124a06fc53f0a7614f42e585810c920d3c05780df0bc20f64256817d1bee06f423884990e6e04ec0ab8e2b0f4e366a06fc53f069e192429e80df05aa0f6c24d8d7502a6303a16ac5df0d86206c18682d505a20e1c22c81f51031206e02480451aea04d46a24819861a0b4464383868d8714f442a81f71b9e0dd4249417d8b9605f206fc34f0c9214ec2e5842b01be37dc0becba310aa05f40d9801500520c320bec5810b420d9c0d8817d002a1b0a06fc42b069e19241fd853b08f214f40de8819021a041c6ba8d9b0092037a40cc8211032206c41185910766179c7bb8ee49a53346c19e8e468e7b18c47ca43cd876610041e643b5876a036c1e642b7856e16ac03e801f002201fc316871f01ba1dec21080f70e7a1dfc7d88faf08751cf615b85190e7903de07b8d289f7310a425a4fb785fe2d143e34fb188ee0c141c44ef58b123bd27d7c08300fa0bec1c24e13813a026c041807f1c2535761438e708f0315f43c0478b867a192215bc78b056e3ebc3b44bfd97fa35727d7c15d0e3d1ace04e809b17d210ac24a42b78f8a1acc04d87c5010201fc7cd82a1056e15ac16083668e5f) (ReplayFast.packedGroup 6 0x307e487818f07c50986130883898331a5c35c4c0f9086036c4eb44979322125c4bd4c01852209a25cfce69173d2fde2bf89a697db1efc6fc838a9703023406e4b4f840a080c6f246c384be2e0230cc6190d852c862b585710aee2ea40ef43f7876e12041fb4463954a2d3a1dac4630769112e1ff844a817702cc05d441188ce104219cc3350671288e1b88f8c941f14dc590474b8ae6288a1cac3950e95157e2af8a0e97c3172c63746cb87221b2a476c08311d92f7623b8d84979b11b47c14bcb81523cf23eec3eb0fb9240e23789029773015c7614bb58a6a3252511c3bf14452ece2c98daa95fb11c457e441990ca10625d8c287195919ae231866a842f085c647491d8a2e2472577c08918752ba656d8aef08fe2ba2582c28719892a9e0238ede828703740708049166103060a180c09457114c748474f8ad21d3a390c7211c31283e2b385750ada2a9a3cec79d0ad216da506c51b0b360c4425c81a109f5281e2cc8efa93f306c45d184c708b9210638189f902be21023fbc7f70f4528062cf87ef10021f624f7c3630d3a0d824f1c42d1681112e233844a93ab08445dc40d1885603e406280d10e611aae23281190d55271618a83828cab15ec32a48b78972357a402c40f1b651fc623580db100a0f32381c7030f591e1622880f08e0728ac506847908ea12d41fd878508ea12d41fd83a51456283423c84870a8227bc4f18703140e275445b84630fe21ba434b86ad17a611143c3c2e106ca148a3c2ca33141d1c0e2398a2b141a11e43c28787096a0fec21489c5160a283c2a587030a2e2fcc5004a2b88f2278c04a842b085e27544e28bb10a82283c5d98a2b0d2a30fc75d8d25140128ae2c98a2a97670254215846b13a92ec604a84ad0f0a1e1c5ce8b05890e123475480b716092eae0458ab8974b14540d08dfa973b0e942a547f18fe2278a5cbc30d008a3a1a43ac5a504923d6c12648678afa15fc569486590ca102c43a486590ca103c20d8acc90cb21942008866972711dc1bc40ed809203b231ecf910c792e3e1ed80e0970305fc1264b7f9b1e041c66e496f8afe25ba5b5c58f152b15ec54a4b578b8e084436f4b39921215cc794480f880e203a096c12d08b1088e6e68dd504463622583c3b30b1a2f323eac5750432085c69844d38c46134c76387d495ff0ee41ba871706d12bae17d83e285a30e741684ae18c7a3a6a55dc0250052189418649d393a6036c41f4ab5871611c47cf8384884b0e6425283eb06263dc42124aaf8b46116a397c291052e2aba03dc07b0e5d2aae2ae855309bd2a9e31e831e9453222c5144aa1954a2d6a547c4130eb513462688908950f171c3d94a858a763aaa53dcf4b1d5d29ce23b86a494e3215402586da94cf129c6914a6393d622bc49a87d313d929461508d5890ef154c739477387160e1c168c2d11f3d1cce0bd8f648c47009c00b80dc84c3036c4e6411184c2044420d842115fd10563b98622822309845978261082a2c1a085c877112a21f41fe8886820b1ccc0828d53022232ea082c10b020a32aa43bca51179e21da528c413150d29162b48577049528ee2d08a318d26092a033c05b00cd04e61dc858915920da41fd82e1027128b617c83dc844f0a5c10880eb081e089a133c1c704cd287e28c89049237246c5aa4a1b82b2126a4c4c1d308b1256e01584d103aa24261ba84588ddb15d42b382488c27038440845f3818e049a0c5c03b0dd905a61c28eab08e20e2a033c1730e7900c60dc81690062019c0c585f30c2505fe0bf81b091db0e7c3d348df89860f82467c43d000d217604c8e9a904314b440ecf031f3d1416280850490371f8c0bd828484730864068823890330e3c1d34815815e044c03246778bea19da365c32b0d950f0e02d823f0af21a140688e6107851f360678e048f4f015c05c80a48bfb01e410185fc8e7b1a145bf40678162019a16ec39d05b91cde2298eaa8e23108c20e88768dc3106c2108b0e8da328c4550829114c51b0e5308ac505222a7a30cc619145e0a5c5394619852a0a4c50e461194620a541498a1e8a0f217453343f5945a0a5c53842d585120b521c6c82501b624c2193c06d0715035e1c680d704120c9c290438d84120e321d7c3a31daa141c014811a871b176c2c0825f18ca12d430843278bb601b41ac838a81770e4405d40d78b02082412f86190bb612d42c280d707ea354410485810d660e3430c849f18c20c9c08680af075e1d1a30cc61118ca16042c2843487eb16042c2820904be0fd407086b287eb04d45d243cf815218621c6c0af0dc20e3419483cf03f2307c61383f51ef10f3e19485db079e309c19b8387062a30821e7c3290bb60f3c1c5438d81ae08240f0838d184e3df4368861917610e3637080d70b0a082439b8711071a2eac09a8b8517950e362c1804b032e006c2c280d7041207843688b850c322e5c01780650c2a17d41c6812f17390e3633b83a9176a0e340a986c28dc31b8439bc20903f21c462c08bec8dc30b847ba46d18b0a04345c286b28d87160c2ee820b182a2fdc03e8bdc8c8323a420988ec81af035c2c280e081af006400f80250ab6158c2c085610416082412f86d10dc2035c5f28641014a05441258c55035e20b41118c328c831b4432082090b02097c2c187cf18323184058802700261614361830d18b22ecc63546e18b02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a43c841118222271a334cca90f6904465da8111050e301a088c9c10cd231bc0884669938215ec20486690a8226fc23485bb0dd202840af87a310dd19a64e08bb513261fdc33487910fa23282334c4fd196625f4108853d0e0619a44de4cb38b0a11cc750892e8fef2ed43fb862d19411fde4c989c112fa3cec3fb83b713751fde2a082110af6102457087f7138519a60e383b9090e3c94481811706ca09ac33487588fef12e43fb4ca18f221514246896e98df172427e8bb5182b0a2c2784c07975613f25f5c46915292f2614685e0976b2e5c4194af78a262bda5d6c469137d2eae2e484f0972f05744d24b618a7a121c5b04b95838e1e5a077c11901dd1f4624387d0971b1afc2fd879696bb11dc2c285790fae0f4c1c14af9831227020cac2a5032a0a9a576c48d08b52b864e38adb9066103c4dd4a5195f221b42078ade90d32bb4434840f15b51dbe7c88ae08ed731344e144fd8ed613f41508f9b0ede2f5c528853d04122ec40a9896e92b72df464b405d890e01723b5c9b9134a1dac4ad41118a7a1de2000c00102212c160008ca0877f00041df41978002065a553c001154d0bc600082f095b300045824871800221c2096c00102591f5600087d49577000455d46c580021b1239ec0010e79073e00081ce91eb000447a490f8002243a56bc001180d0a9e00082a695ab00047544acf800232ca566c0011a81086e000821a957b0004662462580021892549c001175929ee0008b8c946f000460a46cd80021b324b7c0011d91247e0008e8a814b0004052402b800200aa433c0011cc11dae3b5859d0b0213f42e487ad090e219c10a853d0fae148c3428b9690cf1eb423c89bb10662e544be476b9066271c3f889ba8ea7121c544459981b620ca27ec9b90b3211c44e084fd0ed6264c2cc88670b923a743a98c6f12de26ec48f89c292df10cc770491f8b2e0ecc45484b9081224bc4be87d304223c5a3b5c5991d3a25823b3c161134913f62cc876b15a614f456b853509fa2b4423487668ed7166429e84fd10ce2f0c4e089c708d6102442085350aba1bac3b5476795a22b642048beb1599058e0b1886c8aa31f9c2a887b28ccf0b845da459990ce10243b7891f0f8a15044c98667159e2b4c4748a3715aa1d9c2cc466793261dbc48f87c5137a20cc4dd84030ccd247e48f8961934a256e0b089be8b3312e410885990342143c2ac491f8ede160423a8eaf051a1eb4478c0010c5a123429e8bab1d511dbe3b789b88f9b023c00b8e908ef314e429a89608edf270420c853d108214d420489c71ac21ba43b5c7a31791199e4be89bb0cce34cc5ca466782320ed433382688ecf0edc566473f8a32142c478473b9c8638e42218dbc84df160c39d856904dd1cee0008375098611640ea8f2904f23afc139830905ea3e22257c3b91d7e0bcc18384ae84f30004794812314ca0dd413c812d0d9a02243ff4409881217044e445bf83a616fc4c44725972e3afa38dc47111ad09be00086bb09863b5c75f89090612075413783be89fb11b424384fc881314f420444af80023ca4091895a883f11bc54944098b862102109c46f0856121c25740a18812107a02ecc970ab60a1c0508123024229ea02dc3b914c9015e2d3811a803b1f3407c401b85920ba200cc3b312dd000639d80010ed5003e10986de80031de400e820908ea0074000805b00ae0064007801b0322037402e81bf08520b0c39f8bfb0e4a2ef4737460588062f4a02cc46f157900763b3815d0ef2007402c842f00b90c4e1c8831280b3097c02c405d80ba015c1b040e388021814235891e80b31c6c02c80570032003c3b783c501c620423b7c76f0ed62d74214877896bb016402b823695f73c2c6ca47f987661fe2491c473095d247e2008bd28fb711cc7dc47cb8f961f6c5ae851b15f51f6e28a850f15f11f2e479891f0a1a248a19cc3391a3a1f2c724472d8aea15ac2b885770fb6142219cc72d0672344a66ac2111309333679a868917ad2ffe182847717fd0f3623580db07993306263817308b92ff65fe8135025e34ba645ccd5191627a242ec2cf06aa2172094c32f025132ee7208e4d0656395a01ec03d053532c67258e55066a396a652c11917110f06144827c822339841b4410b8222042a01ecca502e600f45d143bf8b9a15e40cbc3c1077e00aa01ec03d032e13047994cad8802104c4824ca582e600f417d819699470f5c7444b85970a29ac1f04ca181023a2a13bc15104ee04fa645c9fd090227725aacc8b16a9193e23e847b15cd13c62c2864e87f30a1c13e415b9cc639ac0f640e988f60edc27883f9022e03a40ad4c1f9f6609425b0c0e51205290e02b803b1eb128fe45d81891281214e4f3840113b121264248a3f10a610044254a3f8806106c5274849909228fc2078a4290e3350474a42ed85da2bf2204ccb515e610244384ae588ea0e1c4bbc0b709050bc660f8acb05e1107e65a888715ca107c5974483870e120c1c1497392ee25cc29b8b60993b07dc3ec4c959ea615cc53e4c8f8b8a171c4cc4c8782323002634c9ab0232264262cc57d19391dce2ef8772983330643744a8382762a0a61fc4130d71308661089c31877147445a4bc98a82270a208c51717921042613c4bf1abd30862898d9e821304246524c1f983e3af24c5c98b13b1236e46d85190a3a2aa246dc8db11c1) (ReplayFast.packedGroup 6 0xa8c10481930a7602b42d585a7056e10d46dc831d075e052417e8acd030a094407a802a86c32adc3d943018a3a145c658891508fe241a168c0970132126214cc0971a5902b62d380ad00b20f742f5856f0ae615dc29d8b5c830b13340c2423f842a0a7411f40ad80d6082429d8301015a0b4423b820d090502b618080ad1bf201ac2c2854106c2248c5188cb50532389423b86e286c30c04035853b04120f64179820d0a863e7c2414301815a150456e8ac907f60c0423c8a32860311bc258824b8b5610e211fcc170f6a267c3994185835a3c4c0c2423b8b4e092c07a8440815b02b403582a302c70adc2a1896e815b28b405685850b4e058c02c8d910bd615bc2bb853b0fad058e2c285a7056e0bbc18083d3159a15e42a18f4881d3208c28c8898815b15cc17c85ea80f30be41ad406b82c601e42a0854300d602b40ac80790a8216ac0b1806b0a8602b43ed815708f2097c2d382471d26092c52283af0ae219dc1fd8a3311ce058448d40ad893a2a0c24d406b8b56058c03c85410a86097c2c285a7056e02b414787db01d20d840d68501047601ac1d58867047e0dfa1d5c2b70a0a3c84048806d01e63e4a035c585056e0acc05285cf0af2219c180806b06bd0d8607482b702c601e42d585430fb602b4147854104be1f04372823f01720d82074c2b70b4e058c03c85ab0a861f6c056828f0a82097c18e83af09fe03a46ff86e5049a1d3c56683ab047f0fec51a875481d3173c10a8f56815b058c03c85850b4e19140d68501075e02b42e683b9120611bc2bc821915260c04193835e815b0adc0b180790fb619141d781ad0a8202b4433837f07f618843aa40ad8b4e058c03c85ab0a861f6c322853b04be236c1d785010a822adc11f824b0ae2086433b83fb1db202b437486e70d5a1a84310847712361cd40748bd1168d1cd615b80a515de313a340c2b7146d19de2c282b706b60dfc17788f4847f161411f85050bae3d24048868106d119162d5816300f214ec2a1825f0b4e09241238a170f521a4c18e864487570c041d583628c8b20746c843ab80760eaa310cc8b1465132e4808519162d05060a082030a321882101c8f7080e23e20a0cc750802104c50f40798a8601e40a081630b56080c21a85410936025c1d78db8840701e40a085ab0406150450d42038a82126c0ab8db680f3150c03c414986c601b455a40ad992e237451a82931516146446a40798a7605042d5810b086a097c7128e21072631940b184f3056e132c3228215164208fc11d8e031b2a383c03c820302920ebc1b0837f1c3601b45668d43058e02b2322c501035a319c63285a7056e0ebc1b0835b00da1a146a18a43026a35c2265c1410b5610d412f810b1c42319c6328e250a82058c19485a709e608846f884cb1c0e08545908e030e6a19dc32244cb9c4a169c2b9857509960934349881d0646322a309ce8918ee2202300c2a901490eb612486e50499077e036835e8283058c2a0853b0a86127c19485a70b56097c43d81ad075e14043d68479012a0fec2568a330c26077c77181410e9215c410c823f0bc21d1442283ad06b23a021d6c35f14d620420a0cc5518b63184622814100aa02cc1c883ad00f2080c3004613856e236c12081590f4e184c4224ab78b1232a246dc21511b521ee2d5825f0a822adc10a82190f5a3b8c123815710f52ade2d5825f0a8615042d382b704920934147815501f21f3c04a87a707f606ec51a88ba91bb237428c8ab691cf239c28c8ac49967229c28c89ae9953163464bcb370a322432578c2cf163d058e0b180950a822b741fd84fd14651d2612f824b02ae1d2400e4a3195ba180c28e85170e26245247dc2150ffa236e518881a8c8f23ec46d85190c8d236e475840111d1058e46d816f0a3214740b18af08efb1df442047f5816e2ae2320c5ab11f61fd428c864091f7147428b841711f531be553836895cf108c5734af9883620d420789ca8837100420d883695bb272428b8a0495a712043b044d98b1a1ecc26c8ee695a30e943c84aa98b8e327a54ec465194921e6207840110f12a0e2148b4094d31a4c1284a3d8b82170c5b14a258b862a724adc47f1ddd09a64be872f12b62b844b486e90dce19944c9829704d204447b4495b88321cbc4be8993052e28d23e8c46b08d22b423d1c66b025e1ae2397c0d11391191e3238ad28cc72aa40ae886c8c072ba423e848115b913f623c87ac82230a5c73486630cae11e40888268827703ac24086028223045c39340ef81de2894077872f14d103be5418291027628f2068c11101a21f1427e811101a203bc1438f510b3a301c29e8c9712b6054c1048bb081df14f427e811101de31bc2ce85c911521e8c7ae858507721c0c0c9892f15f225f43e8884081df13f40888c07132626fc4be846901dd301e2398b87885612d2077c9bb137a20cc66b80ee8fa3264c4dd883301d6071c6c3470397520772068c1110b3a13f438187d105562a242a0853d01a223c410a82ab0b3a16142e48d7907721ef476380f904a203c412548f1842a055c0a9878590360942068c215055616742c285c90856123473f80d104a21e1440d4863933e09423fbc57d17bd1f46088859d09fa2e1c21589608e071c0c27e81110b920a34539470389fa044438189608f4712445eb81510e4d1c0e10988f110c519a615082870b4a)) (q (ReplayFast.packedGroup 6 0x9a6252854109b202b401e85ab0af61be42fd82691092150426c836084d32e646c8836504d113662e085c3124e28f2252c03d14be146446442698f0214a40e38a1c83cb16342c78a4c815b30840568bf304d207943c2866287f31be473484a50ca109a60f2803d0b5609a45cc80ac853f1e2c3f28cff06823432122cdd319e20cf470c41e58e9e2fcc0564165998206420b1c5890bd102b60b180ad02ca1504159816f0a3a25820b2c86502ca150401e8c131db21ba433289b9048a27640f28a3308f2039457241e58b8205dc0f289ce848b2764420893112fe099c4ca4177908214dc498416590ca02b43af82e102ca24bc235840902ee21020b2c5ab015a1f6477b8605007a058c2d5825708622c7c70d83351c41058e0b28209137202b43af854302ca0b842a0829f08ea058c1228516853f1f444dd8ee7139105de29b855082cb0824056816502ee14742a0803d1202230447e88a111a6162414b8c1d04cd05de10480ad09b205963ec875f0096160c3d282870e9a3eb40bb8eb707f20a7c0b244d98a3a00f405685410ebe228c26c8ae502c611d41be8543048a1c1228bc2f51f3e2b9226cc841113a22ec4528757116102b62a08647015a136428b82090cc5145e26c851d1165136628c851711d22b7428b8409137611ac26c40ad815a1d3c4e040ad8a2e14643bc803d182610242bd88e9015a11ac45e47858a32145c454474f8a3a145c4594745860a0f8a125c58309d2092a39fc58d0b16278239ac2f51d7918860458386877f169460f879080d713043f782cf165900f6035803d05f6188201ec06b007a1cd429e8ebd098a15141df473580d62bac31046ed82ae0942310c03d0a823082236c46b08d2273a1dfcf1d15690d6e1828ebc86173aac1ad42bd886a27ba101ccad0405055615e85e0807b01ac01e82b302a90926124851316962c642d8889a8493240441185b11225055603581550492083c6058dcb058b130c5dd424980d60b140aa424188da09120aac03d00d616ac15b862108e60bdc1208acd04922b2c4338209041601bc12f830b01223bb458581b1056e28dc0fb815508b90c2e23983a50961092603582490c41091624484b08483004c18582450481092618282491d7a1d7c1df46d7818a031c3c2424585ee160c15b8ebd0ae615b42b38c6e82ab1bb40aa82448567160c23a82b30d860e7c2a5885503ee2a5a361c2091d0e29e436b42b38412160c3af87d90a86327417a8e6f05662c921dfc4c70362130c2b38575077e09441608d4e8c4300f42d58605886e02521e1c99b052626b20b4c60502d2101c1e1460588261004595851312090f0e588851311f105a6581851311ed00f601e806b0b5605a21d1cdcb011d05a65dd85670ada15cc17d86db18160adc3ea8583058a1b0c124843506c60d6c0368168849309245ff42c59776159c2b6857305f61b6c5758c0b0b0608242a58f43074630aa151cc2b00860b5c1c2426382ba0584448424b87a615e2124c0c501ba011c12042458aea1cfa120c2b707c61174185890e81ef15d41e1403d996a092c01e85ab01ee097c03587490e6906b614d8df907c503de01e81ad00d6092c3a48cb50e8a090407b8df904c6160c37184710c4103de3a48cb507c63af42638f8701c21a4c02180f6848301ac01e824b0e921d1410482a3035a09042748cb51bf2098c15b82f506122b34349858313f21d3470380f90ad209140ab82c51c4a177c22b8c8a84830adc035820905460bd41848acd1bf23be4170874908ba2aec2b38249051e09040df8daf04ea23a447588170d2e1f44302424983620922151c3e31d7a131c0d886ed05461d3407c4749860a2d147a94745807a06b465a824b00d6160c3a282c101c21d246fc82630dc631dc238888114651d2675e85750ace131c0d882508e8b082415b80e10e8a0bd41848acd077e159c22e874d03223eb466087b5048e0a8c0928f1d01ed1d161f18ebd02ee1cfe2b383be8e6b03846b889d30a2605ba399cab50c4b0e7c1c2461387c60bd431243c382ee11721dfc9f9049906b671888be807b16ac035875f0fb2012c26085a70b060adc18282f508622f0c5968acd035a00f41df802b04c6124c6878b0b078603543098d7d025e3712159c5cf0bae3e84159838703f23c82372c5a5055e2bb2370c7b115c919de43c8897160119260b88ae48c8b14e4543464187f60252280c2b70d8a035c6a744998a1622d21d5c3ab06fe11fc24c43ab922e11fc1d543dd9586144c47043af875e0f7227fc5c714490dfe1bf891480d701ac269c4d313fe144c45944d38a16133628c88b48933241c2898b3288832d5459f43dd9242144c5af43d789a63d021d7c50b0a3224921d5c5ab0a1619221bfc51316a10bce20a85130a161b8440f4185923a1cfc48e8af711dd02b64ae8ae311d6320c56f406b80d60384056406b80d602b42a1820d030a0a8c10482b708ee0bcc782838a85e711dc2c285a700920f5c1798f49159a1b8c282824886030ee42378716830b0adc05240ad80d60adc104853b041a150c05280ad08ea12c42448ab90f9a2b92056c06b041a0adc2a180a50a7608240568c17024208fa056c06b0a8614ec10480ad0a82061456e8641146611e456e8aa3146211c432089690dd616ac21d857b14463a6c18087d113821de42ae418580d6083415b8543014a) (ReplayFast.packedGroup 6 0x1fd448f4031908200c42d580e910920bd407481df00620fec425840b080e211c2a8884e85eb03a40ef885100620fec056884b0b1a14d42e18671152a0b84232878a83bf03a401885ab109200c407481df0842108c20783fb1472154452441df806203a40568423081e0fec51c81df08ca2d0452341df83be14d42e1825d99ce2a52114c5c3152903a60748af9006103a60748031045209741ee80ad0b860fec77982ff05ea14dc5b5845f168a0de217ac5851052101c41587851cdd097601880e9045202b42c785c307f616ac12e8825081614dc5b5856f05ea29422b7cb410ead154617f8b4516990bd62e183fb0b5614d43388a9505c211945988869081621fa074c03105ea2be41fd80e907bb20cc205883685eb00c4114840f1ed508a611480310846103c1fd85ab05ea3edc57042f5815a09762c785c313be14d433882e1166215444ed4229999200c60188840844f0bd457e4031806220b40ae897b00630f74056858f0b5a1bcc31886e90b8616ac12e80310e72089c114815d104a14dc6b08dad106a21142b7828d16c23b040cf83cd9d220392114c227114e24b44d28537106201842c785ad0de218bc2e189a901d6045409b8a8c844f1ce42c1858f0b5a1b9c32c8e69044e08a40ae847503da235c422882f0a823ba4335422982ba204a113c58f0b5a1b9c32c86e90d2e089c1e689a8844f20c445385830b1e11cc46b89911352084411380eb136e08a42a087a88f67068418884fa8f6314dc34c4739990a26b40af8830894b10e464a403187ba16ac12e80ad0e7200c466184a4806331b42c1803103ee39ba39ccc8507ba05bc5758c0b0b5609742458739136100c63ec81e100622b2c0d9403189aa0ca471383e31bb637d41ac8cf70062388a3d4c1a1136115be2398eed0ade1ec463343dd87ba1ea463f47b186b202423d4c3dd015a163c2d686e90d8232143cc82e10da6148c1b28db48f43204c0c488248d3311a454643dd935e02b42c785ad0dd226a434b83dd079b20c41e689a687bb02b42c785ad0dd21b043d085850d3211cc46b858f0b5a26a4377860f07ba269445388311322283411389b10a8226da34cc699015a14d42e18a8c8f4326bc3ef879f914e0624496456f9dda15bc04883690f8e1e7a1e1c3c313f91e2e598884c8f0b1f1c3a182dd10051de629b8f7a87bb16ac12c83dd10611d5e23288388cd726c40ae883e823b007c08e42a9855223c20cac2a1032906160c287ca87ef164c1fb46638a9a19aa010c0210cc50b7e2b982de8b7f0a242df474f85a6328a39ac47114451cc626287348e5b0eec5ee47138b86215a37cc25314751b462be8aaa80f7015403d46c388ce2a3a355cf4f177519ae2e888768cc7005455d466188e22bfa16fc2df1041194665e8f14839f3e740e74649997a2b5a323c42308162212312ce431c9e0cc469146198216389a081c1031b5118462348b528aa311945b5451788d22522280c2ad14f50f7621483dd1009132e097866a891b365c447444188d22a621eec0fb0f760ef439843af876e1204355437f85422aba18ec985082625fa185c413179d09262348a5683bf292c2078850829316342c78a4a81d30be423b8661145a0ef45c0838a815b052407480ad08ee0be46c8838b05ae077a0f9c2ff07c505260748149015a07cc2ef81fb05f20e2a0f9c03d029208242a081f3056203a40568edd061616ac12b8c5709e107ce0a482890b9e13c407441718e2611020b4c21d0bf505062c7858b14b903a60a480e9012e026434040e986fe03a41fd809502d103a601e80e906fe052405685451a3e028c10482b502e22bac17d8bbb0aea07cc1e0831d06da050412441f383e618920b8c0e901460524104854506fe140401e8d1f075e05c41cf86c286ff150c07441418a2e28d2074c0ad094a052407483dd0412050424687ac828315041bf40e981d202b4605854a81d305242a880e90b9e0a240a080d71cdd050601e85ab04ba050421a816f0a32132a2fdca3703d60b52265c0e10f5e35c2074c0e9007a304c18585fa81d3132c64b87f101d117ee2d58a350bd21e8442d45518412052208ec289004e004c55e811d0149145e01e84cd0a26216226cc0e508a90f7615b8ad486ff0dfc0b083dc899b184436842f38ac61cb20b8c3dd007a0bcc76c86e71cd205c4289850b03da23120b8c4cd13fd05260b880ad0292134e2a284a595d60bec5dd8f1d098a2ad20f2c58b03c905260a484d282e30524324817087f331a424b43dd87ba0eae285851911c505c60568149075605c46c843ab87f205241d580ad0a960ebc1cf831c87570524056854b073e0c741d58a3287f305240b443a380860e8a1bfc91706fd0c7657582fb1e3a0e12185c03d0c320c7428c88e706160a4446643618a6e2d8a18ec03d10b2146430c430b91b2146454f426992ce259429b8b14829302b46058149015a09a428c830b08d611a44e8842913e90c2e185809508d211ac5874269815a09a42358469115610a44584269812a0c2c235846911f105263be814904d2163c056854109b21ecc1fd809506160502134c03d1296146444f41498292150426c836107f60254134831d0a32311a18ec57b196622ec1fc88b086170be46c88b41061509a601e88a30a32261a0a4c2690a8213640568543041a2e2c1fd80951b720c740a082f90291))) (q (q (ReplayFast.packedGroup 6 0x12ec2e181110b62276212ec4150a6a170c4bf846b04b916c64d182110fca279a28bc4711c2609e226fc47106ea202c2b083e50e2a054c31086c4882b082420a44d78f0a097225bc47707720dd43308f3705c2009425b84de882b1054420811119ce14f44a0853910422e6454a878b0cc214ec17088c3141510560888415108211b429e89fd13b2104c2d986e909ae25042e88c9e89af27f42098882882b1054088884119ce14f426b89f310a627642d686e90d2e262c35c44d78b9e0a1c73785610c5a09045e6896e882b044420a884108da135c2c7853d13fa268c4a089d90826191226bc929063a25e44c285390b8e1a6220ac841111e1e146738c8f152a14e441289310b6224d2088c2090221099e3198c2e822310542df81110a2e13543f8826709ae221e3be8654822316fc20a81110a2f2e644438f850dd217042be846d0b7504467c286e90dce17042be87f104ce221c6b085bb0a2e04442348962910f13543be42679f0a1ba433285c10afa14e47bd884104ce26123f8cf850dd217042be87f112a2253c29a8f7a8fe33e1437485c10afa14e47bd899a8b7f11d420a8f850dd21de442042fd811a0bf43b1427986ea26242df857304f1135e232846912d9132e2658c3e882b14ec44385cb1f0a1ba42e0857d11220a2c2788889082a2c242dd44159122221c14588890b9613c47c286e71cd21bbc3078895112e10543c984d7139d105610187f10829135e7c286e90d2e1b9c73486ef0c1e1e4c02689f71162135c6af489793da22dc4574895930a1e4c4c14889901615844444891910e3e1437485c10afa22442dd8c1b111611b2448c5391f0a1bbc3078929127622dc44e4887841214ec2e08f850dd215f444385bb0d8213542328a63111f0dd4572488b877222266b28a64910f14ec29c85ab125222245cc8886911324ec44e86071255221e23a87a5071a096c0708bc48cb3009c093454f98321e0a264c4c911e915362bd86590a9e15345ef48858a762102441cc25147e2f02410c5850b8a171c4f98f011345200e1708f6684df1aec13747f18a1e22da36bc3050fe103d610c80f4873f161441042df873e0b7a267c4cf100508ee10c823a84df172c137413988de04e20b4c01f02d1087610e86d6877f0a941df46698cd2305a208c4130821208e1c685390f5d0f461e88a8c8ff3071c4cd47e58af610043fc46b18b0a1f92210c6b1080e108444245578aae357a3f2c5cb0fc9198e33188231529220603f808308a91fce20b87f290ff322c3b0487b9d462c12439c21514d209fa207c87b081e102c439487b95ce222243cc9dd02c226a243bc0e10b8639f45ea4869871a35ca123cb691f66091a42fc57b1de913366098a9480a7014c077831109991f8e43187e286b3215405640f58b4a03d215dc3590575216e2388eae8c6f022c56a4327855e029215dc5df064d03d615780f504a1079e0f38637057521665c687de90af08447b1485183121e2220fc1a11b25000620f8000909f33040d9484d86222e92425c37503e1212636d80ac8aa311a42a8484788d22d62415c015011d203618884e08f571eac4064619886a1862414c0830126120a1fac3f51f490dde01583770259208e2a78788896f12dc0eb47c188d61f021fac5731d310f761ee8382852330044118e5e839b0a440e683f49047071408b8b388faf0be478d427d84fa0ad413e81511d4901d603a805301c6141a1a3c3470fae32da410c477152d207e591831f103b00a440e466b973e1a52270c4b909ee2dc427043d196d619aa1e3c5b907a21f9c2ff83c685232a6c560829114b5207626781d680a7014c5148297111629b23cac5c11a551876694834f0f2a3442094c1290c3a207471f83331c6904a665d81291c760cd4719481d867e0cb4724407580ea289c14982951429205e25c87889013173460147898afa1e22403c26310bd20167cc8b4690070dcc22c47c399c6115a1e7c3cf1a99118e5528aa108c611ec59e430d861a0d12301cef904e90d462eb8f4907150c36301830c820735fc0818d208697110c68b4347821a041c6ad4345868e1f0c1a883450696340a1a3c7c310060d1c19f8d1c900734241a68e3e8f871f0c401834106863482401cd190692395a3ebc101198d1f5626383e082770a5c108813a86770cec3eb44058faa3372050c40501411fc65c98fb110cd101665a84048fcb11cc74f47d79c36202467947d59bd60cdc6f747c39c8238ec1a78d048c9f0c540ed41e583ca1d6a301c2cf04e90ce63018ae90c9e2bd214fc29f06711e6e1a183311b351c8611881c90656072a021c0430e420d3c1a08cec8e4333dc1a18e16848b09143ea440d8e421e6c3e18cf0880b101444a840d165d0cee19d8cf1066633ba19dc33b100d1f5667b8e23066e387a3e8c06102291f3634b81e283d3164c0f447cb910e057c597479b8f360cac676424d83620932021ce2319e20d2470a400197f23ec418284771cea0e2c02180011f02023c04c8f9f1d811f062328b0c8847108c20588828f1711944f9478588d611944e647798d821b4c3cc8d371b691ce617c87848de7085439a8acc8da31634203875a8cd729bc52046598b5e1ba437586c10da118c63df8cdc8adf14dc546455188ca2cfa185c30b1396101c4e743dd85ae0d7217fc46513550bd62e1877883bf170c2bd8ba081d3) (ReplayFast.packedGroup 6 0x4240368e83007e0e12084c29d050e14fc3da8c17042a3574362815303aa06c44cf82510ab606a47b684af0b9639bc0db84f105c21a74070810b086a0af425b810904ea1be20dbc2870f6a07540d8853f035214f425785cb09e2042c21a82bd096e0d1426f831b067218720d4cf6d1b9e14c43da419d91723d1449f4145947e281207ec4391dd610d2077c36112e900a63ff8e8705a1001600b802906a200140d781db0b9a172c00b802700523aac5678720800b005c1a88091002e0d442e78029035e06a4002819d0c75001600b83510052195c0d781a90b9a15b42b285c90b96173c7c5814503b600140b581b71d560c6407782650a1213d410480fd038e257a0cec56d0aca067432785088caf005c1a881668c77284c46881a115010d462e485cf0f7e01bc04c8eff06a108962ca82250c76195a3e3cef70982167c4008b2c8f830a5c503479b85122b2c2d081b110e51e2e10a83c08edf02b432a418d831e0634015450584aa168412f41bd99d6379c0de8e108437086c14242f3851a05f414240f181e2141411582f28eb71e7c4d7426384c6057c55f44d789ae22a23acc4b90a1e1e220b8cb4914a606844884113822605c459b474f8cea0d7a3a0c5c110bd194e05685891529101e2038c7a8bdf071c50786530f2d133e53b857513110c961fe847f08ce0ecc3218d830e161a5c0808bf085ab0c5477c838283a70a242e7858304f2130c0e98c39099e192410d8a7705aa04b419285ee8e4b1dbc74d4717885228b233cc15700390e663738e690f25052e1c7867880133cb479383f3073200240a54065806602bc032411382e22012087c0fb1eba004c04b8e82821331dc087811302111be6437886d1186209a10cc2191d951af61ea874f06b9191601e866e8c5f2b2c015818f0c25188e2b98c3710cd188664c875a8c3b03846bf8e4d1c02262c61489d28c130dd46e742d98d7a0b5c18f82d907c90a8e2c18c0b05f62bac5dd87310e9a15cc2b68567121e2ee415145d18a6e1e522dfc47106ea3cda2d8c96b0a6e2cd22aac4bf0e25154e2d3875f0fb201ac0258f1e896f303c07084b68a3318746ee424b959a092a28bc55f1df23af2272c57f13a1137e29d818489af062449744cd88fe164c5bb8608878f15f417283c6899321f40af8b12896f1e442318d7c895f085414e86f9182d1266311872c892f10ac77044158a1a20321fcc2150f6d0f1e1e385530aaa1d04272427d8b4a09f21d5c46f07550fde10a82ab0f6d0476300811c875f11dc1c1429994ca2424794829902a62c121d5c3b90f850c762358834861b17044178837075e20e217fc5a5055623ea148c5cb099109f615587fc83db0dd439241cd891e3a9a0adc43b0619047e0148c42822b14e442840758232288202ec05d006214f402e80310a7601d428c850b00ba0eac4638a0b02b60fec04a826280eb0174018853d00ba047c03a8c130b5e1b9c7348755022a05843c989aa822b26b40f6898480eb017408f81150062145c1ba853b1a3e16bc374866500ea0ee44818f2908f2045c0e6875483eb05844db41cd8e0e125c0b081cc80eb017408f80310a76347c2d786e90cca045428b8ebf05c216ac03a803103ea268c4db8291131d07d623688790e0e3b9c23f89ce823f045402e80310a76347c23a81f5008a047c2d742598622102c1fb411f8dce39a43748665023e096413e81ed190e268a13ec98f12f22b4c4c0425987f226da0fac28903a6235c2b1827c825b074c13e411f8dce39a44f9898303da26aa022c62d08ea0dd426f8ebf070e011404581f5167204b408f86c4822b045402e82298a7a00c208ac05d0062304c08a822904b2250423b85af0dd21b0429c82ff096e384c25742598452017460981150b5e1ba401882590b82327c4458c1a8453017460980310452105475f82e1128214e44ec846b0a9908a602e8c13022a08a412cc7e1125908a62e085390451045612c87db00ba00c412c839f051a18b4257811512820bfe2d786e90f160c7208ac05d006218b41cf828d095e3e143738e690d420bfc29d811485ff3e143738e690dd2170402e8c9f093207b417f449988ca260a08ac499022a250a24cc4cd08161262266c95503da251224cc49903da255c4ac8dbf12a912664a3894d1b7e251212cc05d0062223c12c84158f8216bc3748941063b327c12ec5c513e509662d5805d0062223c2e08f850f0a1ba464f825901c221a208ac1ed12a5044627e886080bb017405685190a76126202ec31d00ba11dc2c28ea1022a105429a85c30222097218ec05d1732339c20a8535022a017418e84770a6a170c54a85af0ce2306c37482e107721b4c2f5875906ca1c5a18ec5c317d61fe449b425d93fa304c5f5411580ba11dc2c284150a6a170c088811505163a844048c130f162a5208ac05d1732105408a8ce70b5e1ba436986710a6a12ec17085c3152a119474e8523133224d41b28f06822b017420a8111131e304c29a85c309aa16bc3388a950de20b843c5862f077201645988bcd13ce1f1c06c83fb0e5e21143dd862301d63a6c3cd811480bb10542e1853500ba0c72114c46d0999017612e84150a6a170c0888ce70452276402e8785152908a620a8ce708d614d4114425d84ba105429a85c3063b11b45b5831d0d32261212ec4150a6a170c12e85b11d3a135a2d8c58f082a)) (q (ReplayFast.packedGroup 6 0x2cc00d8d671be6129c1d3812f0d2236c47a680a70d9500266f780391bd20cac1c880b30036359c00e839d06da37cc25383a7025e1a346d88009133e363a02bc0a700bd013e01c8de906520cac18a8dea8073006c6b3837d015100be0178db10036013a017c0b11a7a020c005802f1be6009e229815316e63c34009802701a6023c51586cd0f6d00be0588d3d1bde00bc01c8df109460e4c041801b1ace0074005837d1bd200dc1e4833f01760e9c3488f4d0cf618d43ee82e905d6109c6f582c700ba0e6c02b8acd075902ee0598dee805f37c400d8d6719ba00bc00e80dd1bdd02c600d8376815304d469e40a787e60ff2032c29b08b900ce7628ba7029500b61d082d70e6e114c2a3849c8037006c032827b1bd5006e00d802d1b61006e019813f0966006a019c033027e006c2288b4d01c101960198de9027e37c400d849f003a0cb403283c508e60de406580a71b1e0fb479f86a71e4e3cb40048f11018237cc2578dec814f006c0328473006604fc1bc80cb078a37a41648df1065a00742128fb31be501960328d3d014e03146c740a7801604fc6f880331bd20cb418783ed13761a0c1ae4065803629fc019cdef015237ac09f8df1003a002c19980650d223d7c0538ded06fa34f45e5803280cb02a46f5813f1be20ccc1c8801b093e019466e80b1074d029e09f8df106663d340538f108153012400580a9049e3372054cdef017634f413d801d027e37c41a68bcb0c2a17d4054801b093e0e9c1c9838f1be637b45b984aa817704fc6f8801d1bde0b3c66e80b1069a02ec3488f5f0e8e0532167c0490016093e1aa806e817737bc09f8df10036127c058834d049d01a600e832906aa3374058824f0d223d7c05d806884f730cc61a86fa827f006c23a813f01c210a41ed89c4827f002c00d868319ba127c6f58def080a0e4405883a7027e1a4213bc4ad0d69093e1be824e818b03146a8424f903237b20c5c0b3003a1a447af8bcb0e8e34f40a6cf1d1b9904fe66e801d1ebe2f2c0348d3d01773c740df401b8036038203cc0510ff60e94395854a803700746f7801b1be201e40a6886b027e37ac05d82cf1bde006c6f8807909461adc6f940bb831633746f7801b1be201e409f8deb1bd212a400e8ec50c2a17d40a580ba831701e40058eb8829b002c19f834d1bd23374024806e827f006c6f88def066601e405389ba80f3006c03c801b05f22cc40898477150a0e0a089c2d71b2103761c984a30d0d029e1f583ed1be63ed46c7401b9bde0f1400583db07aa37a400d80338d06337200dc0a7003a30cc61a80331d8a18342f2801b05d20bac6f582c7059637b46fa808305ae136c6e686fb0a062a9a05dc3151bd9029e005832b068637ac0c58cdc80cb002c341403b88c60174089401d8016007466e803b1b1e04043418d6680771a4c01d805f9b62013e0978d668077007466e800b0c9900b606e8041026234f200ec05f16fe007469e86930955007602f810d1ace1bd45bf400b8b3204d46b3800b012e04c4327400b803a002c2bb8f030b32002c13b8de701a6025c092827b1bca00746f9814d1bde0e4c05380b919ba013c20185fc803b04fc69e801d1b6204bc6b380411d5a002a00ec02d1bd212dc01d801d19ba01943058633001637bc04b80d3024e2dcc05d413f805a37a425b803b003a3374032860b0c66002c6f780970262113c6d88ded01a6049c21e836a8077002c04b80b51a7a04c409a8db11ace04fc01d86a2805b14fc6f7809700be00741278df1095200b430a85f5072a37b4227837d1a79113e09a863a872b37bc1c7860284cf04bc6d8424f80be2e0c6f580b709c9007600585750ad6025c6198c35003a2dfa05dc43d06d637b2016ccdd096e2f2c2cc400b8b32002c66e802d089e37c430e84b71bde12a440a86150bea12dc6f780a7012e04d41d38d67071e137a005c44f1be2187425b8def014e025c05a8d3d0952002c6f481350262359c6d8824f0be637b421e838f04ce0daa005c00b10ba37aa005cdef089e37c430e80bb0d1e002c05a8d3d026a359c04b8395026210f4327c5f31b61113e05c844e8c77093c6b3444f816e113c6f5861d09cb34f466e8def072212dc05384030d161a441d3849f1d4610f41cac097026a0e54272444f8b3218745c184b71bde029c05c8cdd0c76113c16b8f231bd9113e042861d186630d437b844f070918ee2018690889f113c7408ea28c3b37bc6f984a70c39100e02f84b7012e3d7c201461d8b3237cc29f83771bde0e4c25b80a70dba017c25b8097179619fc5bf4603896e37bc05383a68b3302dc69e453f8172337225bcdef01320ca425b8df1067e0ccc6f486a91bd513966b384df849e37b225bcdef013212dc6fa83410e1237a225bcdef1bd60cd46fa424f826236c4063824e895f2dcc6d8440397962dfc0868402895704c46d844038cfe359a1fec6931b1d0dde09a8d6686df33040d7436197b62f642f04351807a1c1a0d1c10d0345098e2cc89b883b7098c403409186de0e1a001c56d0e62117475e82fb1bf217342e58c310006076c79580908673048c1bb431b88e22fea18cc47d0f29079e14981e685a31ebc02e8c0e857b180c1a2429d87f22672132c47f0956190a0eac6971a7106de20183fd107506a62be84e482131ed429882151aba305c29f8109024225ba084c53b041a) (ReplayFast.packedGroup 6 0x116c0358156804b11c400a8617004a11c42e680150286064c5fd85830f4a09bc77b836d14563ad417985f1143500960a18015032609bc77b8ae5004a28ac0724025828600542e6847103262b945fd85830f4a09bc26c8487090a122416e817d1d6a152c1798b0b0569005600a826f002a0094091807f0c25009600a802508e2136423885830f4a117429787c8804b11c400a85830f4a17345fd8aeb0fb2050c012822700920c14184812102ae00a4243827d0297323412f4121802a0124184822708e219f42e685830fb2050c1b680e514560b742a5821505561694275821a8093005411384710cfa17345fd87d902861d0c1f087d506da039451580491b9607647d340498c021f22014c88116da11541f2802b04e61fb2012c471002a17343ec8143176e009401480491512055a024c7d90b06114423885cd02fe16940ab4029802a1f640a1847114aa0aac0ab4025976e160c0cf80e514560b740a58a54802b050c00a8029009211c40a680e506e228ac01287a50eb60574044404982b211c400a8029029a03941b88a2b06da058c0248a5505560e2c24d8095171e2ff2024c16308e20054014814d01ca0dc451580250f4a050c090838b0a5e086c0248bfc82c7050c00a8029029a11c40728371145600943d28fa882b311c400a8029029a03941b88a2b004a1e940a18f20824311c441440898f4220f2014c47106ea0fd459c84d10a7a116419c81210ae61b141f280890051055e6e58482804b17742b18ea4802b05341ba801508a6039200ac143029a0dd40ec8183030200940bd836d010211c407282dd02ae0054244854b160a23b44b780b7012a0e2c38485091d1a167c15a80ff0062095c0ce81bf0446232a0abc5cd0be217b413f85dd0af100560a1814d06ea11c41b880e505ba11e40ec8181004a00540bd836d06ca07142e6854b02b21f0c50d8e6702ae2b642ee8f65175200c42c3859f12e6313c693846d035216e43ca861b16ce1e5c5b24159830606040a1817b038a126c0a184791cce05640ab82871eca2cb401885870b3e25cc62f8a110bce1e5438588470da614a20a6c7ff028611c44bb414b848605fa0a1c28908e2173406b85e0827f042c6b8413d8b2611fc2bf8794826b036c4bf40d386b21fca065c841015a19c2062c04118c502c628f80b1015a210c02a883b018a037202ac0551d9e20ca062c5350b8615f423481348163031406980c5016220b429a857d017621142ca8f310f2903160588469018a20ea058c5df0bba032c421813d08d2119441d88390162235c145882f106200dc74e8844827b032c42185350caa037605d8844819714d42e1851f0afa032c06e883b0176211409ac5bb0e16190c41b40dd8a3e032c069c5350976170c3c087870fed032e2d085dd0bb2135418e846908ca20ec41c849708560ee41098b270286211406582188163031428f831d0e72119441c80d3106e20cc29a828d0ea621140658593016220fa062c51f063a119441c80d3106220dc416805d0b36210c1098845052a0312069c8410bbe177414587a5104a20bc0e387a110b1032e4208469107620c406580c5051e0a54149882d105e169c1448825063a02a44218b27085608740a140cb8b2620da062c5df0bd21de438540c18342002205dc0bb0196031442140bb817608a44218d69017720b438f8541107e17241048813036a0684004825b058603043bb80bb09e220f41518432818b1c7c2a0883f0b16169401e853d108212fc2d786e90da60314104820d0f22209456a85370552149c0e3882e818b20c40628c84819703143e28c851061031638f86e50a8a029405b8e871d3a14f438240c18b0211d411080c1108a17242ce87fb0dc6369a060c2210182173c2b2882f18fa0d9c14b80df1f1605aa060c8370b3608842c08475006620c43d282bf041a1b8c4178b2900e21cac40981b5052e06f205dc82d107e13540da88130f42064c4d940b18f421052054c8410ce6204a053c28f052a0a4c41683f9105d01de2608ebd0e122802034c163006e149c147882f038a1e2a02fc5ab0a7602b412f80310b4e20c42a088451f0a1b9c7348163006e0a3c47d882e80af03cc75e8d5505b61d3a02ac51b1025013e0da8dd08073159c6d3403785261912017c59f0fb200bc3e34033852a3172017ced10fb21d7c260830306a60594284402d8a8206d2013c8ad031224ca00ec1611231006e504850714ea3842005c3a50be2152a004c01d1bd2006c0058af1003602c469e8deb00121efc2024009801200b46f6400b801637bc25380b3001237b43488e84803b006c0588d3d001637bc25380091bda007401986308037002c6f784a7016600246f683970036359c00e8329004e37ac0178de9006e0b2c01983a719ba1a441ab867b1e1e37c2017c0271bd602c469e800b1bde129c0344027865200246f682cd001637bc25380b3072e0e9c34880271e9a0c4a016cf4d1e22009e005801b00ad002e6f983a50036359c00580b11a7a01f40978db102a60292004c01b1ace02a46f780271be6129c1c980091bd602cc017804f062a0e9c1ab818b19b9009e0048deb0036359c1338153005900266f780391bd2009c6d88077027a015402f80090106002c05281591bce2d3c29881ef1056076202ac32b072201542fb40278016020c013805f9bde00e46f4832b0722)))) (q (q (q (ReplayFast.packedGroup 6 0x8fc0ae89ac817b003c01289e9062e0fec2cf8367130a09545cc89cf076a1a543508bb313b902ee2798841126e22c406e89bf0a2a02ec05e899b038e04e417b831f13ba0c447048c4903b904e642084bf126e14dc23689cf0afe1c4a05ec01513f622c44df8515108213cc49b8025017a1cc460d89fd063e164409c89cf0afe322c2e8413988ee0c142498c8b17da189205dc8b101ba26fc28a884113ea3dcc05d878d02b2266a06ec8b1108200544fd80d313ea3dcc287878d0f3a11b2069c77b0545032e194851500c206b467240bd8a8a1aac4df84f30e620c8406e859d017a2a241548494817b22c42798985036a02f205dc937038e13544588f730a1e216200ac937019627dc09c89f50a72034c42080bb0b86142c2c58c4d152a061c00a8c1a827304e4069c53d01a504e606980cb13ee162c49b8841015a170c29b8139152a117c60d80911d9904e606589f7108212fc056858301a6162c49b84d3028626fc09585ad0dd21bbc09c860f0cd2261445887b313b9050e056884101a6032c4fb858b126e134c0a181390dd232d42d64143937e160c06980cb13ee16ac3348b99130a22c477b848b17862774218831f03422de209cc6d30cca12fc29b85c30b1615ec4cd814319aa071c13586df0a56045c08c83b106ca1c544f440d393fa170406589f70b1624dc06989f50a1614e40d28a9505c211b460d80250cc202ea069c9fd0b82032c4fb858b126e034c42486db108204e429b81591529032e2a080cb116224dc4fa89fd0b1219cc44240cb8a82034c3af40bb815a24dc42085370b8602ec2368c1b13ea210425d89371336071c29b846f0772055c36a852b06ca0c041b489dd05c216340654157815a210437586390f320b842248b30827302b449b88411336071c4fe81570b1211b460d816313ea04e42d783011b021ba20b1c93702ae11b460d83b913fa02b4420853701a600047a9830107f60d943c186e90da631c43af89f682b3009460d40d3926e27f42d580d3108202b429b82fb060a11b45e18c2482af210429b876f13f9034e17089fd0b1216ac17d8305137e11b44e78bc301a6286473c40d386ea09bc4ee817501a5050e4cd8209126e162c01e853d1082071c25f85270daa1bac66485ac82570fec2d58aeb192a2f0a06ec0dd0b9a11c435287770576003c45883fb0a7a21042a089f70a8a277409589bf00c61aac4e7846d05da27d41d9874f0a1e199a095c3290a2a018418882d91a2503762e684710d4a16743fd82c31b4d02f65d2831113b902ee54a858d13b902ce2a28680816303242ba83051709029e2c18ea080d31cc431740638b4216da02bc2fb1816015a02fc25f0499015601283cc8093130c775400f81760036422805f001e01244218063001a0124421805508ea037c0b386a50162210402887ac80c73b3c006405f80be210c024883d000e20ec422895b106d017e23b805f107a0d6c3a28bff0ada131c32e86a480bf1e74419805f107611a442284770b8215f403488410a7620fc031850d17322f840538825029a14e440140a7907215f441b882f061a046429c8b89104a0a4c5f0883080d315f429a80b114e63d442e7830c80c720c4642805f88ee001c41e8049170e210a007c83d000e003623688351c1a20ec2f188371e6206dc1d9805f00d220f400681d50795003619483b30b26170438e871905c60b9c69c86970c8609946c1812b0e1a02f431f8ef1072202cc1d486911e72003403184bd001d01a641b8d390d2e2f4c170875f00ae0f8a02fc835106e20ec419844b0e1e190a024c5ab014e017c05385ab00d220fc2a0884504120122053c5ab014e012406e40a781ba050c10480a6829b1d8c1dc8059018a3ca2054c25f05fd017e421806900be20fa034c841097614d4421805d015220c458e86e90dce1b4c73480bb108a01a402440a99086210425d853500ba2c7437486d30a4e07143da882f172a082441240499086162441280a910860124418882500ba00f47c286e9021220bc554831d11161d5a024c8251086162405480490287142c29d883e80930ae44218f850dce39a42c488250a7220c42e08a9500ba050c41787610092128441d4143807a3e1437485c1104a327c0128756814f20c4053866e82433a0403683dc81e3167463e85530a8e13042a4859d18fa1fec76885810b9211743af870900d608bc0788bd705ba09dc74340fb845a03ea074c101197d01e66ab845c80cf08543f1400780ce3a7423a8eb30f5a18b400380e880cf02543d6862d08ea001c2c181431d9e01e439883a50b6a3a6c2a587ef0fb21d7c03b8f2b045604843a68f4900cd050e23a85830286000c2f04143800e050c3ec8157029a372c5758f2f17f218120abc1fb029b050c5758e81060a18120a1c7ad0c5a11d400381431e3a0e1c55c839d04820094090896f0519050e3d680070b06202478e8ab8824307dc0018bfa816f164462e4091804a0a32047c5910b2e2cf2003c4c30b0611d454b800703f63c7405b83e10612023a003c58308ea1aec2e58091000e029475982b3041e1b8c3d684c31d020c145dd809500f210da003c475070e0dd43d6853d000d01261498741146a117c1fd84b480532824485831111e5007600e88e4804b050c23885cd002a064c3a6858317f609bc7cb80251102039426c83e50e8609c4136856900ce) (ReplayFast.packedGroup 6 0x151434e82ad05120784059820b02d228dc7be850101fe01fc7d781ad01620d1c3bd826d04de04c46a4426f94ce129c28c83ce84db37242538dc284d73af422e8209000e1504135845b0a8a1a74081426b851232f403c845d000e3a8c135811f157909ae0a9891e84cf160c38d403782f61b9c7348643006e26a20fec1fd071505f62d2817c84cb001c629426387f61b5c5e1425d8376229a127c007190909365048245931a068445c4133826607ba11cce67092908de420893b0a6e08dc42085c3015a02845464237800e11a401742278412050a111c5c50db1086e12a8d348427001c21941ed8ff605e410482548183095c06041bb8f5225ea0bcc047000e05e40d28d6a82f306940238179028614f40038bc3086206ec12d8e26837702b44e341798a82050c023853d000e0ca428b8d6b178610c4194825b1c4e386c0568029015a1454504414382f2001c023814282f307b40bc4073826601cc1f041798b4a084c07b817902fb0abc37686ce82f305e42a287a7034a084c0038553008e2f0c29e817d0e9a0af445489c7015a378a0bec1a50436001c10985531736011c5e1825f10ea186470d817d007a06ec014421b8a8a25bc0bcc213003e2f9c0bc845c842733042a081b083db001c02381a5086105e62ba83bf1cc905c63d58347069e0cd40748cae8207168c2ce8a090b4a095c24580090bda05c411b4047860a160c0bc805907720d6c1f18567008e040a0bcc53d0a8a32e476041038b9205e2006cbf30a8205ec3788c0b000e018c0f685ab08622f0c2608583007a154c7138c9b00d2089c11c80df020600320f6c7750ee21e3c225876c831705ec374803d0af616ec32a825c82f7062c01e85b302f6162c2c68f85014214ec59d418b82f6150439f4127824e3034109418393920a5c4c940d381a6135c1048b9681a707b426a80d11392034c3748183043614ec0c541ed89aa034401e89c9137221942c48bef1082098c2a789bd008a0dd4012881d03d9086e49786b1172d062e29c876a83071b040c14121800e0a24766821b024103060608a08805b27cc122824d01a227c411187c5199a150401689eb13b6003c4c188af031627b2111c59d18fa088c4d5424d80ae26f2122c9bd048a090c0cf89eb0412062449a4245849e091412689eb191e15044f6858b163a1ba429e88410a6a2a5422f8778849f16ac29e80a90061093629e80ac848b26f4121c2c509a504fe21a813e847f123c248896e82e328240b880bb08f6030652780c1121508de71484f51c3908be79b857308b1084e78681270026084a116c08b0f7108ae74e810a844f1d24070422382c2014210ec15d001d086e449844d1511080e29b884083531d7472e811706ca133a0c4c05d007a14e410d818903521534170803d0352018c10e8203151a17142e388af004a229210ec21d115e171436888ac843b2cc41fd8a8d0b863afc420421b80ba00f429c81a90cc50866556816115e5084e3248659050107be408800e822b12e42878114811302243d7838d031205920f3cbc5178e17820eecf7302be022204ac09503a907661d0866c83ab003c0e9c15f00c507360af800e838b2cc42364135826a003a0dbc007032500160028b2482d72c6c74e87228143332400380a115f2108c0b540a195f20284210864702d71f6c56d40a181423322090c28911261abc544815310f5028629a8af9014206dc1fd80ad0caa31641708b4d077604843ed840e824315147cf852281430fec0e283fb015a16ac0908b4101423a740e6412188e20fec2d5810b08323a74429816b0cee0bec605812082d7170c0db816a839b0fec1dc8b3116823d4c1708adb081e3d1c21141c58a66191c5a08ada836f19040d4c46900c506967d782a2833f11d429e84b108ea3acc33e8ad51d3a1fd20c5c50f083d060e42080ad0fbd047e398811e83033b4428285bc82f700f42d7405589320c1402a83ae82d714d4329416581b622aa0b1c237001d05662a1870882af130c1ad414380ae323209cc6e3048904b63a28bff0412043e3a68f7e81f7163420340cf819e03ea047c58b011d03d623881cc81bb100458340d3807a3e12065c1eb078102f635d81d281772ac452c4063805e0824028405780ae2baa02dc2890259014664289ac80670bc407a8a36805f00bc05d89f7002a27ec29e89fd0b22014442a8a7100b626b45d1817d1f5a00cc62e8985051e0f0c2d0828504de218a02dc02f00a2215400a89fb01761f14245898500c626fc4fb88b10342032c0074051817a02ec4fb8063137e27d4286801513f600bc028853d08da27745cd83111c9e016c64540bd817627dc03189bf13ea143425c89370a7200bc29e89fd0b823dcc3c44063802a27ec017853d13fa170405d89f7126e22c405e806308da034c4fa8f730a721d6205ec02f058a22c405d89f7130a06844fa8f730326143c02740bb8a7600be420801513f602ec4fb80bd1336043c06e857d005e27d2087c937038e00544fd859f06ce14dc12989ad021e27d43ec8541030e079c4fe410f926e31442f740dd817627dc458801513f6261406e89cf09da277401789bf001e27d47b9819300c2146c0758cdb021e363206ec0bd133633544c28841017627dc49b801513f6170c4ee83b30b3600bc4fa84bb0c961b545ca40bd817627dc012854113fa00544fd800f017a)) (q (ReplayFast.packedGroup 6 0x2f0c03189c90c12398c1cc89bc808f082405e801a801b14f442080470a7a0034033817b0dd211b40ef400d8a7a01bc005c0670b56050c005800d0a8a1b3c1578a3680df011c035c015188d01a620b8710808f3a742bd8069008e05ec374800700d614f43c2826902d616ea035c047000e05ec37480691d3a14f43be8cf51ac101a631680470a8a14f43728e9d045a0292033c0150061011e00a8228807300241048256802b082400a4035908214dc44e8033815a210411b8c271251008e2e28f18802b05e429e819f002a178c0118329005a17142bd803302f60824374806308c21df42dd4033802a067c2a080350bc6008c194802d00ba050405680a10b5a018c37486ad0066267201ac015050e0a84104803506fe151c5d88153024d00d610482a1050e005429e8bb1024e0054104853d01422ec405685e300460ca401685c502a61e443d6805d0aa21df40f24023841203442a0802300ba261c4ff81b511662e6c42689de8067030c4ef4023804616ac019801701a2126473d815a806703442a08ad1004616ac19080331bf210e4094403381a22b442a083210b56008c21c8274804732840418ae4802b008c2388015092200cc414823e80670a2c604820715a9008e29e802308e23a8444085610ab603d422d8207054d008e2388033004a1e4402e801509fe02b474e84570efa008a019c5410f22009402e80151d3a045c238877d015a02840a085ad0dd21b4c33284ff004607941f282490c2211041b2885712e21492011c3b908da0f4200ac0231d3a16ac21a802300663a7423685830b5617242388ea11dae08ac3d2884b015a21dc01a8015007224c406e8932807302b43d88840806b02b4236838d0ade39f2019ce9d004611b42c185ab06b211c4750822b01c200cc17d843b0fb221546bf89d31cfa0e342c585370c4100ce2c18471004616ac1158e9d07c215cc2b380f5006600d422d8039044e3cd201cc039044e3e8a01cc3e10982131c07085ab1d2606cc57d8135027d00d675085c9054a05540ca868902c602d41c540339d3a10d2011c46f014e011a00fc5cd0b06024476b400380ae000a00ec5c11a75000e00e812d0005007610980948023003c0b888a88007007c001801113f233042a9875f0fb20c0c0c8401180221d7c26080688023007c2d08ed107f6000c07b8f21000e05e42c1801d0e9a3bdc07c8251051e083c6ff8dcb0b9e130c36d8a71002215e4170846d0762076c3aa80b7134e19ac1e5401d8006330c0bc801c803f007c01c8ebc803f001c17d83050435007642a854a8007000c00e856700ae001c640401d80ae08240c0835b042500462e586bb0495000e0018a73060a0f8c23b81fc801b00340058acb000e00440118093013a06c408d8faf00de00d401982b7010601f400f8011010201fc7d8826314d6007201ac0070eda0d14019cfb1086100767008e4d1a96382c6e38e5b1ca635fc0558035040205b40a380bf00f50036104801b001a099200dc36f0412017c12b80310b06019c15885070036302c260820904ae001c1058073037a007200dc2b10a0e315c00d85a90c7a00ca033c20904ae002410480310a820932019c2b10cea006a005c00b00ce001c2c1880b0925002e2a0800b000e021c033858310b5002e02f8acb0362019c766800b0412026c051849102fa312c018806b03f200cc274838480672b2c0d885c90412001c2c18ebd0d3a040c2bc8623048600ca035cacb07c60e040ff406783ee117400385df0fb215cc5ce8545041607ec03384910ee5019e2a2888d15a900ce0f680c6801715d422e81f700ce02642a0856b00162b2c2ba81b100be01e422e8209000e160c03580f3006602c4566824705ee052a058c575000e095410f81ed001e032407e810480672b2c2a081b10a8a08240198d6905e2095c06481ee8133019c2a280070b06026c42d849480d715d42b585710cf1019e00384930ae20c6a02fc05f0162001c012849280bf017c22e8ebd00ce0264059806b0ad60a2473885430bf502ce02f845d0166047c06040c784ae10c45e18f0914110306144807908ba07ac32440b3841202cc0588c730a9502ce033805f1d7a02c42e780070b06085405980c105ee0b4c34287bd047a08cc218806502c5030610a8fab00f211742e78583031a030414180d5019a031c4388dcb026503060f5845c8167085402f80cb08b9026656581b1159606bc22e8ebd0b9e2b2c10480070b063eac10a85a7001a2c2c39e80d510363cac3958c5280d3150c2cf83170e121422033cbbb00bf15d402f83c103d62bac2ba805f098213142b385730162173c104858302fe019c034879b1b4d019e1048031004a019a034c209051239c4565800700d2282418f82890ca2073c128846304ae0304559821880d3004c034405f81ca02c410480b318e603fc00380990b06235c26085670aea15cc14485cf159605fc090825f00be1bf44cf80131d4a3a0c0f581bf02dd04862b380071da2015c64683d907c6063c04c8e830ace3b44260800704121314646831f07b20a7c4b040ff851215d473884c10ace15cc5658209000e3d4419181230d260bc4646805e816713042a580b18512099c05885750ace39c42a280b308b60ab451b40b38512001c11c40b184ce08240908031000e09ac1568b7d0a823af40038209024200c4133845d04d6) (ReplayFast.packedGroup 6 0x296012805d02f61ba429c80a88047008c016409b8f0a062a048c3ff00dd022e012802c80f302b4430403b88ea00ea039cccb08863402036c165102501a674e802c80cb01cc392405980e605fa02bc0731011014e0398702808701cc371403b80e63a7a01ac0731cdd00c603985e0803f01cc2bc40098f3a015c00f80090062005402c4031803e1f6c004805d029200d42a8848d005a0be423b803b1db2010c3744009801e007c3ed8031006a00b4029854104b606d4004815f0175014e0af805280b30174057405393362964597813b16b501260398eae80631f6c0188b9918a500c60398477003e01743d28031009201ec52b8161145d010e356838306ca11144ef4041901e3b4c0d44035806a15040218b4108520be402c801f0fae00940298f0504120102029c0e70755010e17c814c808300c4629403587720be402c84770fae01b41af82d7018a10fa00fc2f90fae01b400f811306bd00ae0398a96803f007c17c84770706126429d8c30803f01cc00f87d70116023423b82f907120e0c2e68b4100b20ee44f182ed06da10a410b802b023a305412f823b064e00d200fc05305f20f8c00f80590fae3afc3ed85cd018a010478283aa808301cc02085a50a820f5a00fc01f0332364200fc01f001e1c5c0e9401f80e61f5c03682f908ee0e241c18373008201941ae84290a5a010c2e586bd0af21694249800f1e0a313c00f874d00920774645807880cb01cc16b836307aa0a42029c1a50325011e0398bc8808715dc56680410bd500d61dc8ee301361c9c5638124803f19fc07c83bd06d1006e021806e800302c4037800700020034034846d003e02b42d986ef0c1e006c2608c05006a2a32019c4710059006e00f80b10b56006c056800100de001c03480330fb21d7c3a6804b00ca0b840c8817300a6011c2d9405380de0094238874b1e6e10c418a8274806702c42d5801f003602b4000800d00de001c034857b1a3e16b437486ef0c1e018c420804d05ea00ca026c2f5113900d62d5801b0069011e37486970dd601a42bd802d009a273c0bb8222803f02c4000800d0b56130c00f8209008e3af429d82570562029477c8e1100a6387a00fc53b00e602c436d84c30b960004037800700d23be400f8065012204e200fc00d1a3e1b6c1708007003e3b6401686e90dce1a5c734800d009a273c3c989d8800301cc05882f701661d145f3874d02ae02d42b9856d0ace2a9c00040b586b602c2059c0b10b56055c00d40b180ba029e05380af80f6261a055c6e9015300b42bd8022814f01bc039805d130e029c00a8a051166147423a87a517c62672053c015140a22cc28e8f850dd21a5c031841d0d5a2f8c4ce8025173200b43d189d0814b01bc05285110a2a22e2052c06f1876282204ec6bb04f1026e50d815108ad02661e3806e81270b94037402d801e00b40ae89aa80fb01cc649402d84120734016807d13e205ec37486c100c6024c42080070a76298a049c07d13e200544f98209126a07340318589000e27ac33988ae810f01cc648407d8f8a00b601689f100ba27ac1048935130601f44e6800700c600544f985c10b1e020c04386c30a6e210420985ad0dde183c3748697183622bc29d89ed0342024c46f81870381024e17085570795024636d837b1b9d021e037851d115d01f600a89f317322fcc4cc89ed0c0e22ba016c09507f600b403781d50856260c00789cd13b609840f180eb0d3e22bc31387d0805b0ca403e802c81072bac5dd8c0b05f61cc426183a30e6501f604a842d085e003c4e68063064a276a03bc5ab00ee14f405440778bc601ec02e8077006101ee110805d135e0884018853d0442017450282950b1e317203bc53d14c101ce03985db0cf901ce039807d00ee01ec63586c5015901ee039807d0b02096c01e807b0b02097c1608c7904b608842ed85830bba08d407c867f1882004c3e78361040a3ac46168b91015e068a039c58500fa16042ed85dd00e6096c01e80e106c201ec0a7812f182101ee5fa807b001d01ce635803d00e501f62c085830b0a035c0c9819d01c2303c5de4077841a02e404b800f0b02097c290810d00ee19fc359407780ee2f9203dc5db0bba041c0808b911f1e0d82039c5db0b0617742c0858501c201ca03bc10716f501ce16881e680df01bc0ea8073138601ec4e4872f0a920c5c078807680f726ec03780731386075403d87e9137101ee0ea8475176a01ec4be85e300de32240c18993001e27543e6865a80f708744d287c500dd01e666c81071b1501ce10e807300de000c03c8409138222a408a892e80f301bc5d6846b180e26e203ac4b9052e08442c881a10a1e1f04112865b0cbe2d5c30783ef09f501be4e3806f00f2270403a805c80f3001c037cbad138e01bc03c857b081201f40bd86e900f616ea03ec9c700de02b4204897d0b1e2a5403dc203125d01be03789c1138e017403789c1138e01ec03a896080f708244e3806f125e27040c4807581a6003a037c9c700de01ec003853d03c205ec3738e690dd21ab434b84c313922eb403e807511be29f409582e113720f2c02683b1152226f203ec00700c614f44e4817b0dce39a40128793137901d600380630a7a27240ba899306ca0dd403a89bc80f7001c497807980c608243b3406f849e01bc497807384122692037c9c70a7a055c0f0897d000e))) (q (q (ReplayFast.packedGroup 6 0x1740108077009a0114043805280ef210429b8535002a0004035c209000e0132029c02d00a6019e10480150a72000402fc00703a9014e2e9802700560a4c652802e807f00fc0298465005a00fc26a805f0012019c39a83b9179a3a6c037845f17da01ac12f833b081a04dc0768bae80d7017c1dc803f179a2fa4120896e80cf1194045405f88d6008a02ec19f03a90166043805784120132006c0090019014e00380018002280a028c001048901360008c5280530004014404b80022822024c001033901060008b42807f000449e403d8002132201cc00112e500de00087ca80630004607402f80022792015c0011369009e00089a0804b00044c640238002275a010c00114210056000893e8027000445c400d800223fa005c3b900590006010800b0002003400a8013140a277c011802d008a0824623402382f61ba4356801308ca12041a88447051e046414e4021800208240058001002a00340038021013a02ba010c00700c60034010895b006e265a010c00d002a00c400380630016000456584c318721aec0bd86e90d5a02ac02c802c802b14f4005400d800200c4005802b002600540068021004627fc3bf8987140a09e4303899c8047008c00540218002002c2e5802d0042001c03180310016172c000802d0042213c00a800d005616ac012898f1416068401c402580ae002a010c013014e261c004807b001a274401d8a050102018a000c0310056004c01e89ff004200044c3800900f600344e88a050c0e267403e8025007e00ba010c03d0026009c4ef8021001200344e88a0508d630f420085c110462a32010c013007a277c0bd86e70d4200c44ff8193004e002c2d5806f08160c4429e8a051b7e0084016855f06ea39345728438804301bc2058dbf005a0dd40128ebf111600840eb403d80162154003802f0082002c01880270a7a1fac3738e69007a0094084802d0f2607d201ec027001614f401880070fd61b9c73486e90d5a00bc0ba8375005a01fc005817506ea0172013c00b006200ac009803d0a26009c4ff40418016009e29e8026807f020401640318a76002e0ea80070015005600480008017010400a800b00260124058803f009600b450280310e4d012e0bd86eb002628f42bd8465009603bc2ae404b815a004c32a80a90b6100fe00a800b015a012c0168465110e00fa025c00f00160054024803f00820ee404f80b102f61bbc307847700de02b4015801300c224e44ef884103d227fc2d3802500a626745f681c719d101260048041802a002c024877d02f61ba40098a3d008101260058015015a028400981490b5a1ba451e877d008335844e84015802a002c01fc013140900c623c8078802b00540568110802b018c00a802d0b9a00fc1458471006100fe0098c46802b02b41cc8f848017002c033800d002a01dc01f84730dca151474e80490c5a1dcc31b828c807f002c009806a805700ac01f804100a2050c03340418a7a014201fc02b00be0b1402f804d007e00ac04e802d0082012c48683f70001015e016847d1466107402b405f809a017c0154081882625a437486ad0d2e132a02ec7930059015e2618bbb00dd013601f8161114e015c004800102f61ba40158305109200fc2bd8209009a21041cf88df0cc207c401688ad06ca03ea02bc00d00a322ec025c03f12b622b201fc063000e00ae00988b2804f020c000402389862eec000401380ae026c028802300ba00f4013802b016611c41ba8025010214f429d80590026023417e85bf045e1d8c03783b1176e012c01f8411060e16ac18584311bc622aa02cc5cb0de6065c7948a6505321c04771856700b20942059c05d00ae008c04d80270a7a02be016805102f61b9c73486e90d5a1e4c055c9e7035201fa04dc0230b96009c01a81fb004e008c02e853d0a761cfc02280ab0ba605ec23a838706ca00b427e86e71cd21ba435685e7088a279a040c1d109a1015e10480268047009c104809b00462eac00640238046014402e817b0dd21b044208535007a1e6417085c30102009434c805707f60712040c17b0dd6020401640238136017442085350045026e02e803d02f61ba436088410f320b8429a80270b860a2c050869903560142040c57b0446014203fc9a30186279a015c17b0dce39a4013807f01023eac29e862d0f1e1d943b48b3910fd009e05a80b30056017401e8015004e14e40c488410caa026c05c84650059026e447809a804f02cc420853b00ba02d405b8931017200b4004806f015e05ec37386a11276096401340b9807a222a05bc05d015e02d42e0817b0dd2358426e80e3126502be05b84d500ba05ec37486c1007a24c405c82e10a763afc49d802d16ea208c05740b980ba05ec37486c1007a138c25c853b127502de05a805d02f600f4445802d015224ca05ac02b002a2504015805d016600f40bd86e90a721b0400a84d5028a21045ba853b141502ce015805d02f61ba4360803d002a13543ef81450b12017401e817b0dd212ec29a85c30da62fac3708062814b0f94016402b8056127c0c481611259015e2bd85bb0caa39da015c0a509aa018c146847500ae00ac3be4057814a0a3402e802382f61ba42bd8057004502ae055817a814b135403b80a4815f1a5c20d86b8814b0094052802c81531b9c7348b6e814b029402e817b0dce39a44a08b6f1265) (ReplayFast.packedGroup 6 0x2429d80210b2200940058007003e006c29d80210a1e12e4011801500761a6c2ff860f09c613e40dc800f01c2037c06d8cb6802b001c0118013173600da005c007003e006c004853b0042143c25c80110b22170401980290056009c2b58019006a002c017855904220052012c0070a76008400880330046024c00980290056009c2b58019005e01d400a4009800e006c420801f0072020401180930f321b1c30f80110076002401280208077001c01183fb08d62f4c0094025800e006c00f80810046024c3cc86bf0bf212ec2c8802509ed00e600880950053001c0118029001e018c1928012806f024403c8e4c804b01e4009400b80260edc1d98023004a02ac00587bb006e39341f48da0806f0fc41f38da8800b00140dd4035800a0972019c00517ed00c6002879e805f001402d40019b460002016cd9d000100ae7688000805310bc00040278b420002012c42d0001008e00289a6804300144d8401f800a229a00dc005135d0066002897a802f00144964015800a2642001c0050002020400189ae802700144d4400b800201dc005837905de0c5c0ec82d7002d004600289b6800f001c0ea400d8b22164c4f040058002004c002809501c210cc01d847517da003401a82c30e5635bc16a80108027000476781d4802332ac0468d6c801b000400280e100060014036819a800b08240008095001a16d4129801307b20f4c21680110d263cd40678f5d0d12025c0518005003e0b7c2414011800200540098095085a00346fc825307b6301c00c815900210066000842d07b62bc40008df91402064c0ee800f00c20d1c3d580af194d00560008095085a004c77c800d1bf200641618a72801b00040098095085a37e43958ef90019004e0008095085a037c0008095085a004c2da801a8027000404a842d0042177c3e28287004a008c00980a3062a0e8400b86ff002900860008095085a008427840258f7634fc1b4402380420194009c0130046009471f4023804601ec03e8d0c8027004c043807f013a33fa009c0131a1201bc68940259c92026c68e40239a063664083800e8043059c0e4807f046100660568166802b005400c8021004601ec0448cce804738dc2218dba8043021c03f807280330064043807f1a0d006668d807b1c790056058873b011602ca009c08b011a38d2006c08319de020c70f80871c31002618b8000800f301c000c001000e015c004802b001a000400a8305006601dc035800900aa011a006c00d00020054004804d00a9003604f8027005e0a4c54e4001808a00042be805d004200fc004802f005602842c984790f290026006801504122fcc004853b007e21040008049002602043c6400d841200340878018801b0034003801503e6129200cc00d17fe005200bc00b01490036000804b002a0f1400b850f001a061200bc017041201240c9804b00a2013a00bc209032601240258017021200640c2881f1bbe01e40174017841200e40c98049009601740478001001e008c00b8019030a39ec66d806100521382011c2090326012402e8019001e061418f8ddf0052018466d8dcb00e10066004801581c200c400a846d008a10d40858bd5007a006401b4015800e016410480150326012401d847501c22efc0214015807e01641048015005e0a1c02e80210046308c0228193000e13340314015805a14ec0118059041206dc02c8209004621040168053004e01740108015030e308c3948069004a154c000402d8046308c02c8209008a012c033802d0081019e025805300ba00842e08023030e01140008185102d00b602c820900ba00846118045000e05d403180a70059014e02c82090046014c03382c50325019e02580590412308c0228041908201042aa405380b208240118c0b0325008e02e802100a6018c011804500ce00ba029c05d000e014c02c803b01c2358a034c023008a2f0c04c4059805632140118059008a01a401f802f076619043f340598056321402c803f05c2308c02280070002005400980691d021754042862b0ea1020e0548083013a33c2054c0a919ed00ce019802d070502ce6e18e5908863942044cd150886346a01dc0b3016a02dc01d80b3000e00c404481930172177c5f682c30e56376466982d5011a375a05cc035016f02cc05a800700d6175c2e480b300da01c446784b080db01b43d7808102cd02d676780308167301c06c872d0012001c23984b10d6e02cc0048c070412001c2398bed0092064c0d38042816708245f680490326375c669808d1bb102c6691834b19a102be043809d01d102b60e5809d0461029603b80a480a7014c02440ab801601dc1ef40a9811a388a053c3190b2202a2026c0130056013402e8053002a029c3e980a98a76012a053c57d0042170402285ff007e16e2034c5c10b8a01a401040a18f5a321204fc05d004101be195806e813b0cd4037409b866201ba046c33700dd022e1a1806e810f0d3c0374083867a01ba030c06100dd020628d806e80ff0d04037407d865e01ba03dc34900dd01e6188806e805b0dd4016407788de00b2035c5cd0059019e233813c80b30174029c059041200ac0108027052601ac62f85c1008a00fc2dd870b00a600bc2c984fd1db5014e0358c5f0042170410480450b761c2c015829300c613bc017404580ce00ac02280150a7201361278000808b)) (q (ReplayFast.packedGroup 2 0xcc00480170006017c00d8539000200b4236806300ba004400e80128003007c001805f0036002400b80210972143c3e986bf1cd217e402e80110026003432184f900c6000400240038006017c00d4003800e007c00180230126002400b85390062139c3648629001e01840e1400980ba017c008801f0036) (ReplayFast.packedGroup 0 0x7815d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28393 : (runProg 6 (evenMask 217) (s28393,get4 s28393 0) p28393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h76 h78 h80 h84 h90 h102 h104 h107 h116 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s28393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4648,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R (R Z5404 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z6254 u28 28),Z2245,Z2245⟩,⟨Z3328,(R Z7628 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4869 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1497,Z5527,Z1497,Z1497⟩,⟨Z2413,(R Z6612 u104 104),Z2413,Z2413⟩,Z3645⟩,⟨⟨(R u16 Z547 16),(R Z5156 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1753,(R Z5755 u107 107),Z1753,Z1753⟩,⟨(R u119 Z2652 119),Z6857,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3877⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1968 102),Z6000,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7174,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4763 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨Z2261,Z6374,Z2261,Z2261⟩,⟨Z3386,(R (R Z7759 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z329 71),(R Z5063 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1583,Z5580,Z1583,Z1583⟩,⟨(R u16 Z2458 16),Z6724,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3716⟩,⟨⟨Z641,(R Z5182 u84 84),Z641,Z641⟩,⟨Z1814,(R Z5791 u107 107),Z1814,Z1814⟩,⟨Z2729,(R Z6879 u116 116),Z2729,Z2729⟩,(R Z3998 u76 76)⟩,⟨⟨Z926,(R (R Z5338 u26 26) u90 90),Z926,Z926⟩,⟨(R u71 Z2021 71),Z6052,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R Z7276 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1384,Z5467,Z1384,Z1384⟩,⟨Z2306,(R Z6442 u116 116),Z2306,Z2306⟩,⟨Z3503,(R Z7813 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),(R Z5092 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u88 Z1637 88),Z5637,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2535 121),(R Z6759 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5207 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1830,Z5819,Z1830,Z1830⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z6972 u28 28),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R Z4132 u84 84)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z5357 u26 26) u90 90),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u121 Z2128 121),Z6120,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7381 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4420⟩⟩,⟨⟨⟨Z161,(R Z4836 u76 76),Z161,Z161⟩,⟨Z1447,Z5498,Z1447,Z1447⟩,⟨(R u62 Z2351 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3579⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5121 u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1712,(R Z5675 u107 107),Z1712,Z1712⟩,⟨Z2582,(R Z6813 u104 104),Z2582,Z2582⟩,Z3837⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5254,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5858,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2952 121),Z7064,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z1076,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1076,Z1076⟩,⟨Z2186,Z6184,Z2186,Z2186⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7559 u104 104) u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5410 u26 26) u90 90),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2249,Z6268,Z2249,Z2249⟩,⟨Z3341,(R Z7671 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4875 u76 76) u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u126 Z1535 126),(R Z5552 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2431,(R Z6636 u104 104),Z2431,Z2431⟩,Z3663⟩,⟨⟨(R u16 Z553 16),(R (R Z5160 u84 84) u107 107),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u102 Z1757 102),Z5761,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2663 u116 116),(R Z6861 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3881⟩,⟨⟨Z877,(R (R Z5322 u26 26) u90 90),Z877,Z877⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6012 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3019 57),(R Z7205 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4775 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1365 u28 28),(R Z5434 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,(R Z6384 u104 104),Z2279,Z2279⟩,⟨Z3425,(R (R Z7766 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1591,Z5592,Z1591,Z1591⟩,⟨(R u16 Z2472 16),Z6735,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3727⟩,⟨⟨(R Z649 u78 78),(R (R Z5193 u26 26) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1818,(R Z5796 u107 107),Z1818,Z1818⟩,⟨(R Z2743 u55 55),Z6897,(R Z2743 u55 55),(R Z2743 u55 55)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z942,(R (R (R Z5343 u26 26) u90 90) u107 107),Z942,Z942⟩,⟨(R (R Z2053 u38 38) u56 56),Z6068,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3069 u107 107),(R Z7288 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4803 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z5474 u107 107),Z1389,Z1389⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨Z3512,(R (R Z7825 u104 104) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z421 65),(R Z5098 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z5649,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z6769 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨(R u7 Z722 7),Z5215,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z5830,Z1834,Z1834⟩,⟨(R u119 Z2868 119),(R (R Z7029 u104 104) u116 116),(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R Z4150 u84 84)⟩,⟨⟨Z1038,(R (R Z5362 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2151,Z6136,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7395 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4442⟩⟩,⟨⟨⟨Z166,(R Z4841 u76 76),Z166,Z166⟩,⟨(R Z1470 u30 30),Z5509,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6560 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3594⟩,⟨⟨Z493,(R Z5128 u84 84),Z493,Z493⟩,⟨(R Z1734 u38 38),Z5680,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2596,(R Z6827 u116 116),Z2596,Z2596⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R Z5277 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5890,Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R (R Z5390 u26 26) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2193,Z6200,Z2193,Z2193⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7589 u28 28),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1248 57),(R (R Z5417 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R Z6286 u116 116),Z2253,Z2253⟩,⟨Z3355,(R (R Z7739 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R Z4884 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1554,Z5559,Z1554,Z1554⟩,⟨Z2443,Z6664,Z2443,Z2443⟩,Z3691⟩,⟨⟨Z561,(R Z5170 u84 84),Z561,Z561⟩,⟨Z1773,Z5769,Z1773,Z1773⟩,⟨Z2674,Z6866,Z2674,Z2674⟩,Z3886⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z6022 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7224,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1373,Z5438,Z1373,Z1373⟩,⟨(R Z2289 u107 107),Z6404,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3439,(R Z7798 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1601 u87 87),(R Z5608 u107 107),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6743 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3738⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5198 u26 26) u90 90),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1822,(R Z5801 u107 107),Z1822,Z1822⟩,⟨(R u119 Z2761 119),Z6919,(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5347 u26 26) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2083,(R Z6082 u104 104),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7322 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1393,(R Z5480 u107 107),Z1393,Z1393⟩,⟨Z2334,Z6484,Z2334,Z2334⟩,⟨Z3525,(R (R Z7835 u104 104) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z428 65),(R Z5103 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),Z5665,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z6777 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u71 Z745 71),Z5231,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,Z5838,Z1838,Z1838⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4176 u84 84)⟩,⟨⟨Z1056,(R (R Z5376 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2162,(R Z6150 u104 104),Z2162,Z2162⟩,⟨(R u62 Z3181 62),(R Z7499 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4484⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4847 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1479,Z5514,Z1479,Z1479⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6576,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3613⟩,⟨⟨Z515,(R Z5133 u84 84),Z515,Z515⟩,⟨Z1741,Z5687,Z1741,Z1741⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6843 u28 28) u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3863⟩,⟨⟨(R u1 Z827 1),Z5298,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1902 102),Z5964,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2960 121),(R Z7133 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z1107,(R (R Z5395 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2204,(R Z6216 u104 104),Z2204,Z2204⟩,⟨(R u119 Z3257 119),(R Z7593 u28 28),(R u119 Z3257 119),(R u119 Z3257 119)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4758 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1277 121),Z5423,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,(R Z6362 u28 28),Z2257,Z2257⟩,⟨Z3375,(R (R Z7749 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R Z4893 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1568,Z5566,Z1568,Z1568⟩,⟨Z2451,(R Z6695 u116 116),Z2451,Z2451⟩,Z3710⟩,⟨⟨(R u14 Z609 14),(R Z5176 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1790,Z5782,Z1790,Z1790⟩,⟨Z2681,(R Z6874 u104 104),Z2681,Z2681⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z5332 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),Z6032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7267 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1377,(R Z5445 u107 107),Z1377,Z1377⟩,⟨(R (R Z2293 u76 76) u107 107),Z6424,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3472,(R Z7806 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1606,(R Z5623 u107 107),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6748,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5202 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1826,(R Z5809 u107 107),Z1826,Z1826⟩,⟨(R u62 Z2790 62),Z6928,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4048 u76 76)⟩,⟨⟨Z973,(R (R Z5353 u26 26) u90 90),Z973,Z973⟩,⟨(R u121 Z2115 121),Z6104,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7370,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4825 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5492,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2345,(R Z6538 u28 28),Z2345,Z2345⟩,⟨Z3572,(R (R Z7846 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z440,(R Z5114 u84 84),Z440,Z440⟩,⟨(R u65 Z1700 65),Z5670,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,Z6803,Z2572,Z2572⟩,Z3823⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1859,Z5848,Z1859,Z1859⟩,⟨(R u57 Z2948 57),Z7050,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4197⟩,⟨⟨(R Z1072 u87 87),(R (R Z5381 u26 26) u90 90),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2173,(R Z6162 u116 116),Z2173,Z2173⟩,⟨(R u126 Z3199 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨Z2401,(R Z6594 u116 116),Z2401,Z2401⟩,Z3633⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5150 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u102 Z1749 102),Z5696,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2635 u55 55),Z6849,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3873⟩,⟨⟨(R u65 Z847 65),(R (R Z5313 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z5984,Z1923,Z1923⟩,⟨(R u121 Z2964 121),(R Z7164 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u88 Z1114 88),(R (R Z5399 u26 26) u90 90),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2212,Z6240,Z2212,Z2212⟩,⟨Z3319,Z7614,Z3319,Z3319⟩,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,(R Z6256 u28 28),Z2246,Z2246⟩,⟨Z3333,(R Z7648 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1498,Z5531,Z1498,Z1498⟩,⟨Z2425,Z6620,Z2425,Z2425⟩,Z3647⟩,⟨⟨Z548,(R (R Z5157 u84 84) u107 107),Z548,Z548⟩,⟨Z1754,(R Z5756 u107 107),Z1754,Z1754⟩,⟨(R u119 Z2656 119),(R Z6858 u104 104),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3878⟩,⟨⟨(R u65 Z856 65),(R (R Z5319 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6002,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7175,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4296 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4767 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2262,Z6376,Z2262,Z2262⟩,⟨Z3388,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1585,Z5583,Z1585,Z1585⟩,⟨Z2459,(R Z6729 u116 116),Z2459,Z2459⟩,Z3719⟩,⟨⟨Z644,(R Z5185 u84 84),Z644,Z644⟩,⟨(R Z1815 u107 107),(R Z5792 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2738,(R Z6881 u116 116),Z2738,Z2738⟩,(R Z4002 u76 76)⟩,⟨⟨Z938,(R (R Z5339 u26 26) u90 90),Z938,Z938⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6056,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z3055 121),(R Z7284 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1385,Z5471,Z1385,Z1385⟩,⟨Z2310,(R Z6444 u116 116),Z2310,Z2310⟩,⟨Z3505,(R Z7815 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z402 1),(R Z5094 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u88 Z1643 88),Z5638,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2538 121),Z6760,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩,⟨⟨(R u7 Z716 7),Z5210,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,Z5821,Z1831,Z1831⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z6997 u28 28),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R Z4133 u84 84)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R (R Z5358 u26 26) u90 90),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z2131 u107 107),Z6124,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7390 u104 104) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4422⟩⟩,⟨⟨⟨Z162,(R Z4837 u76 76),Z162,Z162⟩,⟨Z1458,Z5502,Z1458,Z1458⟩,⟨(R u62 Z2354 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3589⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5122 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1720,(R Z5676 u107 107),Z1720,Z1720⟩,⟨Z2584,Z6815,Z2584,Z2584⟩,Z3839⟩,⟨⟨(R u16 Z777 16),Z5270,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5859,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z7085 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z1082,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨Z2187,Z6188,Z2187,Z2187⟩,⟨Z3211,(R Z7562 u116 116),Z3211,Z3211⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4680,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5411 u26 26) u90 90),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2250,Z6272,Z2250,Z2250⟩,⟨Z3351,(R Z7683 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u102 Z289 102),(R Z4876 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u126 Z1541 126),(R Z5553 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2435,Z6644,Z2435,Z2435⟩,Z3665⟩,⟨⟨Z555,(R (R Z5163 u84 84) u107 107),Z555,Z555⟩,⟨Z1758,Z5764,Z1758,Z1758⟩,⟨Z2668,Z6863,Z2668,Z2668⟩,Z3882⟩,⟨⟨Z887,(R (R Z5323 u26 26) u90 90),Z887,Z887⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6016,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z7212,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4777 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1369,Z5435,Z1369,Z1369⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,⟨Z3427,(R Z7777 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1592,Z5593,Z1592,Z1592⟩,⟨(R Z2475 u64 64),(R Z6738 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3733⟩,⟨⟨(R Z650 u78 78),(R (R Z5194 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1819,(R Z5797 u107 107),Z1819,Z1819⟩,⟨Z2744,Z6901,Z2744,Z2744⟩,(R Z4020 u76 76)⟩,⟨⟨Z943,(R (R Z5344 u26 26) u90 90),Z943,Z943⟩,⟨(R (R Z2054 u38 38) u56 56),Z6070,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3071,(R Z7290 u116 116),Z3071,Z3071⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4804 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R Z5475 u107 107),Z1390,Z1390⟩,⟨Z2320,Z6468,Z2320,Z2320⟩,⟨Z3515,Z7827,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z422 65),(R Z5100 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z5652,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6771,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨(R u7 Z723 7),Z5216,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,Z5831,Z1835,Z1835⟩,⟨(R u119 (R Z2877 u87 87) 119),(R Z7032 u116 116),(R u119 (R Z2877 u87 87) 119),(R u119 (R Z2877 u87 87) 119)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z1044,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1044,Z1044⟩,⟨Z2157,Z6138,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7489,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4450⟩⟩,⟨⟨⟨Z180,(R Z4842 u76 76),Z180,Z180⟩,⟨(R Z1472 u30 30),Z5511,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3596⟩,⟨⟨Z503,(R (R Z5129 u84 84) u107 107),Z503,Z503⟩,⟨(R Z1738 u38 38),Z5682,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6839 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3860⟩,⟨⟨(R u1 Z817 1),(R Z5279 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),Z5956,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2957 121),(R Z7105 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R u88 Z1103 88),(R (R Z5391 u26 26) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2194,Z6202,Z2194,Z2194⟩,⟨(R Z3234 u64 64),(R Z7590 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1250 57),Z5419,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,(R Z6288 u116 116),Z2254,Z2254⟩,⟨Z3357,(R Z7741 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),(R Z4885 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1557,Z5560,Z1557,Z1557⟩,⟨(R Z2448 u107 107),(R Z6668 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3696⟩,⟨⟨(R u16 Z564 16),(R Z5171 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1787,Z5772,Z1787,Z1787⟩,⟨Z2675,(R Z6867 u116 116),Z2675,Z2675⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6023 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R Z7225 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1374,Z5439,Z1374,Z1374⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3443,Z7799,Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1603 u87 87),Z5615,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6744,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3739⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1823,(R Z5802 u107 107),Z1823,Z1823⟩,⟨(R Z2770 u118 118),(R Z6922 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z967 u84 84),(R (R Z5348 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),(R Z6084 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7333 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4393⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨Z2336,(R Z6488 u116 116),Z2336,Z2336⟩,⟨Z3527,(R Z7838 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z430 65),(R Z5105 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),Z5666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R Z6796 u28 28),Z2556,Z2556⟩,Z3803⟩,⟨⟨(R u71 Z746 71),Z5235,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1846,Z5839,Z1846,Z1846⟩,⟨(R u57 Z2942 57),(R Z7043 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4184 u84 84)⟩,⟨⟨Z1058,(R (R Z5377 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2164,(R Z6152 u104 104),Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z7503,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4486⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4848 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1481,Z5515,Z1481,Z1481⟩,⟨(R u126 Z2386 126),Z6580,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615⟩,⟨⟨Z519,(R Z5136 u84 84),Z519,Z519⟩,⟨(R u102 Z1743 102),Z5691,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2613,(R Z6844 u28 28),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),Z5968,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2961 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨Z1108,(R (R Z5396 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨(R Z3260 u128 128),(R Z7594 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4608 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1279 121),Z5424,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z6364 u28 28),Z2258,Z2258⟩,⟨Z3382,(R Z7750 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),(R Z4897 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1574,Z5571,Z1574,Z1574⟩,⟨(R Z2452 u107 107),(R Z6696 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3712⟩,⟨⟨Z625,(R Z5177 u84 84),Z625,Z625⟩,⟨Z1791,Z5785,Z1791,Z1791⟩,⟨Z2682,(R Z6875 u104 104),Z2682,Z2682⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5333 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6036,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z7273 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1378,Z5449,Z1378,Z1378⟩,⟨(R Z2294 u76 76),Z6428,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3495,(R Z7808 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z387,(R (R (R Z5087 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5624 u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨Z705,(R (R Z5203 u26 26) u90 90),Z705,Z705⟩,⟨Z1827,(R Z5810 u107 107),Z1827,Z1827⟩,⟨(R u120 (R u119 Z2852 119) 120),Z6952,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z974,(R (R (R Z5354 u26 26) u90 90) u107 107),Z974,Z974⟩,⟨(R u121 Z2117 121),Z6108,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),(R Z7372 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4406⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4828 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5493,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2346,(R Z6542 u28 28),Z2346,Z2346⟩,⟨Z3574,(R Z7849 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u14 Z453 14),(R Z5115 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1701 65),(R Z5672 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z6804 u116 116),Z2576,Z2576⟩,Z3830⟩,⟨⟨(R Z754 u80 80),Z5248,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5852,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),(R Z7051 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4200⟩,⟨⟨(R Z1073 u87 87),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2177,(R Z6164 u116 116),Z2177,Z2177⟩,⟨(R u126 Z3205 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1490,Z5522,Z1490,Z1490⟩,⟨Z2402,(R Z6596 u116 116),Z2402,Z2402⟩,Z3635⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5151 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u102 Z1750 102),Z5700,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2637,(R Z6851 u104 104),Z2637,Z2637⟩,Z3874⟩,⟨⟨(R u65 Z849 65),(R (R Z5314 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1955 102),(R Z5990 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7165 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u88 Z1116 88),(R (R Z5401 u26 26) u90 90),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨Z3321,(R Z7616 u116 116),Z3321,Z3321⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4654,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1146 7),(R (R Z5407 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z6260,Z2247,Z2247⟩,⟨Z3337,(R (R Z7650 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z247,(R (R Z4872 u76 76) u107 107),Z247,Z247⟩,⟨Z1499,Z5550,Z1499,Z1499⟩,⟨Z2429,Z6632,Z2429,Z2429⟩,Z3651⟩,⟨⟨Z550,(R (R Z5158 u84 84) u107 107),Z550,Z550⟩,⟨(R u102 Z1755 102),(R Z5757 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u119 Z2657 119),Z6859,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3879⟩,⟨⟨Z859,(R (R Z5320 u26 26) u90 90),Z859,Z859⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6004,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2264,Z6380,Z2264,Z2264⟩,⟨Z3390,(R Z7763 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1586,Z5586,Z1586,Z1586⟩,⟨(R u16 Z2461 16),Z6731,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3722⟩,⟨⟨(R Z646 u78 78),(R Z5186 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1816 u107 107),(R Z5794 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2740 u55 55),Z6887,(R Z2740 u55 55),(R Z2740 u55 55)⟩,(R Z4010 u76 76)⟩,⟨⟨Z940,(R (R Z5340 u26 26) u90 90),Z940,Z940⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6062 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z3057 121),(R (R Z7285 u104 104) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,Z5472,Z1386,Z1386⟩,⟨Z2316,(R Z6454 u28 28),Z2316,Z2316⟩,⟨Z3506,(R Z7823 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z415 65),(R Z5096 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5642,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R u7 Z719 7),(R Z5213 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,Z5822,Z1832,Z1832⟩,⟨(R u120 (R u119 Z2859 119) 120),(R Z7017 u104 104),(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,(R Z4138 u84 84)⟩,⟨⟨Z1023,(R (R Z5359 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2136,(R Z6130 u28 28),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7392,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4430⟩⟩,⟨⟨⟨Z163,(R Z4839 u76 76),Z163,Z163⟩,⟨Z1461,Z5505,Z1461,Z1461⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6554 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3591⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5125 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1726,(R Z5678 u107 107),Z1726,Z1726⟩,⟨Z2585,(R Z6816 u116 116),Z2585,Z2585⟩,Z3854⟩,⟨⟨(R u16 Z783 16),Z5271,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z7093 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1086,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1086,Z1086⟩,⟨Z2188,(R Z6194 u28 28),Z2188,Z2188⟩,⟨Z3230,(R Z7568 u28 28),Z3230,Z3230⟩,(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5413 u26 26) u90 90),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2251,(R Z6276 u104 104),Z2251,Z2251⟩,⟨Z3352,(R Z7734 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u102 Z292 102),(R Z4882 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5555 u107 107),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2437,(R Z6648 u116 116),Z2437,Z2437⟩,Z3689⟩,⟨⟨(R u16 Z557 16),(R (R Z5164 u84 84) u107 107),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1762,Z5767,Z1762,Z1762⟩,⟨Z2669,(R Z6864 u104 104),Z2669,Z2669⟩,Z3883⟩,⟨⟨Z897,(R (R Z5325 u26 26) u90 90),Z897,Z897⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7213 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4310 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨Z2282,(R Z6394 u116 116),Z2282,Z2282⟩,⟨Z3428,(R Z7780 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1595,Z5596,Z1595,Z1595⟩,⟨Z2481,Z6739,Z2481,Z2481⟩,Z3735⟩,⟨⟨Z651,(R (R Z5195 u26 26) u90 90),Z651,Z651⟩,⟨Z1820,(R Z5798 u107 107),Z1820,Z1820⟩,⟨(R u119 Z2757 119),(R Z6912 u104 104),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4022 u76 76)⟩,⟨⟨Z958,(R (R Z5345 u26 26) u90 90),Z958,Z958⟩,⟨(R Z2055 u56 56),Z6074,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3092 u64 64),Z7307,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4384⟩⟩,⟨⟨⟨Z88,(R Z4805 u76 76),Z88,Z88⟩,⟨Z1391,(R Z5476 u107 107),Z1391,Z1391⟩,⟨Z2325,Z6472,Z2325,Z2325⟩,⟨Z3519,(R Z7828 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z424 65),(R Z5101 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5663 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6772,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨(R u7 Z725 7),Z5217,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,Z5834,Z1836,Z1836⟩,⟨(R u57 Z2938 57),(R Z7034 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4160 u84 84)⟩,⟨⟨Z1049,(R (R Z5374 u26 26) u90 90),Z1049,Z1049⟩,⟨Z2159,Z6144,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4476⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4843 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1476,(R Z5512 u107 107),Z1476,Z1476⟩,⟨(R u126 Z2377 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3609⟩,⟨⟨Z509,(R Z5131 u84 84),Z509,Z509⟩,⟨(R u102 Z1739 102),Z5685,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6840 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R u1 Z823 1),Z5285,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1899 102),Z5960,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2958 121),(R Z7130 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4268 u26 26) u90 90)⟩,⟨⟨(R u88 Z1104 88),(R (R Z5392 u26 26) u90 90),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨(R u119 Z3254 119),(R Z7591 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩,(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4755 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1274 121),Z5421,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2255,Z6352,Z2255,Z2255⟩,⟨Z3359,(R (R Z7743 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),(R Z4887 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1560,Z5562,Z1560,Z1560⟩,⟨(R Z2449 u107 107),(R Z6680 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3707⟩,⟨⟨(R Z570 u28 28),(R Z5172 u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1788,Z5775,Z1788,Z1788⟩,⟨Z2676,(R Z6869 u104 104),Z2676,Z2676⟩,Z3918⟩,⟨⟨(R Z913 u84 84),(R (R Z5330 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6024 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z7253 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1375,Z5441,Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6412 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3456,(R Z7801 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1604 u87 87),Z5616,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6745,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3754⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5200 u26 26) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1824,(R Z5803 u107 107),Z1824,Z1824⟩,⟨(R u62 Z2777 62),Z6923,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5350 u26 26) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6090,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R Z7355 u28 28),Z3107,Z3107⟩,Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4813 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5487,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2342,(R Z6534 u28 28),Z2342,Z2342⟩,⟨Z3528,(R Z7843 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5106 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z5667,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6799,Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u71 Z748 71),(R Z5238 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,Z5842,Z1848,Z1848⟩,⟨(R u57 Z2943 57),(R Z7048 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨Z1067,(R (R Z5378 u26 26) u90 90),Z1067,Z1067⟩,⟨Z2166,Z6155,Z2166,Z2166⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7522 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4859 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1484,Z5516,Z1484,Z1484⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6584 u104 104),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3619⟩,⟨⟨Z531,(R Z5137 u84 84),Z531,Z531⟩,⟨(R u102 Z1744 102),Z5692,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,Z3866⟩,⟨⟨(R u65 Z843 65),Z5302,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),Z5976,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2962 121),(R Z7153 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z1110,(R (R Z5397 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2209,(R Z6226 u116 116),Z2209,Z2209⟩,⟨Z3317,(R (R Z7595 u28 28) u116 116),Z3317,Z3317⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4761 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1280 121),Z5425,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z6368,Z2259,Z2259⟩,⟨Z3384,(R Z7751 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1580,Z5573,Z1580,Z1580⟩,⟨(R Z2453 u107 107),(R Z6704 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3713⟩,⟨⟨Z637,(R Z5178 u84 84),Z637,Z637⟩,⟨Z1794,(R Z5789 u107 107),Z1794,Z1794⟩,⟨Z2686,(R (R Z6876 u104 104) u116 116),Z2686,Z2686⟩,(R (R (R Z3987 u26 26) u76 76) u90 90)⟩,⟨⟨Z917,(R (R Z5334 u26 26) u90 90),Z917,Z917⟩,⟨(R u71 Z2018 71),Z6038,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),Z7274,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1379,Z5453,Z1379,Z1379⟩,⟨Z2295,(R Z6432 u104 104),Z2295,Z2295⟩,⟨Z3498,(R Z7809 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z389 1),(R Z5088 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1633,Z5631,Z1633,Z1633⟩,⟨(R u57 Z2516 57),Z6756,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3763⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5204 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1828,(R Z5816 u107 107),Z1828,Z1828⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z6961 u28 28),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z980,(R (R Z5355 u26 26) u90 90),Z980,Z980⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7375 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4829 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5494,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2347,(R Z6544 u28 28),Z2347,Z2347⟩,Z3575⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5118 u84 84) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5673 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R Z6808 u28 28),Z2579,Z2579⟩,Z3833⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5249 u107 107),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1866 u104 104),Z5855,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2950 121),Z7054,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4224⟩,⟨⟨Z1074,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1074,Z1074⟩,⟨Z2183,Z6172,Z2183,Z2183⟩,⟨(R u126 Z3206 126),(R Z7547 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1495,Z5524,Z1495,Z1495⟩,⟨Z2404,Z6602,Z2404,Z2404⟩,Z3642⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5153 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u102 Z1751 102),Z5701,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2638 u55 55),(R Z6854 u116 116),(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3875⟩,⟨⟨(R u65 Z851 65),(R (R Z5315 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1957 102),(R Z5992 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7167,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z1119,(R (R Z5402 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2243,Z6245,Z2243,Z2243⟩,⟨Z3322,(R (R Z7625 u104 104) u116 116),Z3322,Z3322⟩,Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4660,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1222 88),(R (R Z5408 u26 26) u90 90),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2248,Z6266,Z2248,Z2248⟩,⟨Z3339,(R Z7668 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4874 u76 76) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u126 Z1530 126),(R Z5551 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2430,(R Z6634 u104 104),Z2430,Z2430⟩,Z3661⟩,⟨⟨(R u16 Z551 16),(R (R Z5159 u84 84) u107 107),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u102 Z1756 102),(R Z5759 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u119 Z2658 119),Z6860,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3880⟩,⟨⟨Z864,(R (R Z5321 u26 26) u90 90),Z864,Z864⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6008,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3018,Z7203,Z3018,Z3018⟩,(R (R Z4300 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4772 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u28 28),Z5433,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2268,(R Z6382 u104 104),Z2268,Z2268⟩,⟨Z3422,(R (R Z7764 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z334,(R (R (R Z5075 u26 26) u84 84) u90 90),Z334,Z334⟩,⟨Z1589,Z5588,Z1589,Z1589⟩,⟨(R u16 Z2463 16),Z6734,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3725⟩,⟨⟨(R Z647 u78 78),(R Z5189 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1817 u107 107),(R Z5795 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2741 u55 55),Z6892,(R Z2741 u55 55),(R Z2741 u55 55)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z941,(R (R Z5342 u26 26) u90 90),Z941,Z941⟩,⟨(R Z2052 u38 38),(R Z6064 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3059 121),Z7287,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4801 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,(R Z5473 u107 107),Z1388,Z1388⟩,⟨Z2318,(R Z6456 u28 28),Z2318,Z2318⟩,⟨Z3508,(R Z7824 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z418 65),(R Z5097 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z5646,Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6762 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R u7 Z720 7),Z5214,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z5827,Z1833,Z1833⟩,⟨(R u119 Z2862 119),(R Z7020 u116 116),(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R Z4142 u84 84)⟩,⟨⟨Z1032,(R (R Z5361 u26 26) u90 90),Z1032,Z1032⟩,⟨Z2145,(R Z6132 u28 28),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7393 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z164,(R (R Z4840 u76 76) u107 107),Z164,Z164⟩,⟨(R Z1469 u30 30),Z5508,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2360 62),(R Z6556 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3593⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5126 u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1732,(R Z5679 u107 107),Z1732,Z1732⟩,⟨Z2586,(R Z6819 u28 28),Z2586,Z2586⟩,Z3858⟩,⟨⟨Z811,Z5273,Z811,Z811⟩,⟨Z1885,Z5871,Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5389 u26 26) u90 90) u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2191,(R Z6196 u28 28),Z2191,Z2191⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7588 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4692,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R (R Z5414 u26 26) u90 90),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2252,Z6284,Z2252,Z2252⟩,⟨Z3353,(R Z7737 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z294 u78 78),(R Z4883 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1553,(R Z5558 u107 107),Z1553,Z1553⟩,⟨Z2441,(R Z6656 u104 104),Z2441,Z2441⟩,Z3690⟩,⟨⟨(R u16 Z559 16),(R Z5165 u84 84),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨Z2670,Z6865,Z2670,Z2670⟩,Z3885⟩,⟨⟨Z909,(R (R Z5326 u26 26) u90 90),Z909,Z909⟩,⟨(R u7 Z1981 7),(R Z6021 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4312 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨Z2285,(R Z6396 u116 116),Z2285,Z2285⟩,⟨Z3437,(R (R Z7789 u104 104) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1598,Z5597,Z1598,Z1598⟩,⟨(R (R Z2501 u104 104) u128 128),Z6741,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5196 u26 26) u90 90),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1821,(R Z5800 u107 107),Z1821,Z1821⟩,⟨(R u119 Z2758 119),Z6918,(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5346 u26 26) u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6076,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7311,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4806 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1392,(R Z5479 u107 107),Z1392,Z1392⟩,⟨Z2332,(R Z6476 u104 104),Z2332,Z2332⟩,⟨Z3521,(R Z7830 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z427 65),(R Z5102 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),Z5664,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R Z6774 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨(R u71 Z742 71),Z5228,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z5837,Z1837,Z1837⟩,⟨(R u57 Z2939 57),Z7037,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4162 u84 84)⟩,⟨⟨Z1054,(R (R Z5375 u26 26) u90 90),Z1054,Z1054⟩,⟨Z2160,Z6148,Z2160,Z2160⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7496 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4844 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1478,Z5513,Z1478,Z1478⟩,⟨(R u126 Z2380 126),Z6572,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3610⟩,⟨⟨Z514,(R Z5132 u84 84),Z514,Z514⟩,⟨Z1740,Z5686,Z1740,Z1740⟩,⟨(R Z2611 u118 118),(R Z6841 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3862⟩,⟨⟨(R u1 Z825 1),Z5291,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1900 102),Z5962,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2959 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u88 Z1105 88),(R (R Z5393 u26 26) u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2200,Z6212,Z2200,Z2200⟩,⟨(R u119 Z3255 119),(R (R Z7592 u28 28) u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩,(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4756 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),(R Z5422 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6356,Z2256,Z2256⟩,⟨Z3372,(R (R Z7746 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),(R Z4888 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1566,Z5565,Z1566,Z1566⟩,⟨(R Z2450 u107 107),(R (R Z6684 u104 104) u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3708⟩,⟨⟨Z599,(R Z5173 u84 84),Z599,Z599⟩,⟨Z1789,Z5778,Z1789,Z1789⟩,⟨Z2680,(R Z6872 u116 116),Z2680,Z2680⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6030,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z7254 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1376,Z5444,Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u107 107),Z6416,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3471,(R Z7803 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1605 u87 87),(R Z5619 u107 107),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2507,(R Z6746 u116 116),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z5201 u26 26) u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1825,(R Z5806 u107 107),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6925,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4046 u76 76)⟩,⟨⟨(R Z969 u87 87),(R (R Z5351 u26 26) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2095 57),Z6092,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7359 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4397⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4822 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5488,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2344,(R Z6536 u28 28),Z2344,Z2344⟩,⟨Z3534,(R (R Z7844 u104 104) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z436,(R Z5107 u84 84),Z436,Z436⟩,⟨(R u65 Z1698 65),Z5668,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2566,(R Z6801 u104 104),Z2566,Z2566⟩,Z3806⟩,⟨⟨(R u71 Z749 71),Z5239,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1853,Z5845,Z1853,Z1853⟩,⟨(R u57 Z2945 57),Z7049,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R Z1070 u87 87),(R (R Z5380 u26 26) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,⟨(R u126 Z3198 126),(R Z7524 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1485,Z5517,Z1485,Z1485⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6592,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3620⟩,⟨⟨(R Z540 u76 76),(R (R Z5148 u84 84) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1746,Z5693,Z1746,Z1746⟩,⟨(R Z2634 u55 55),(R (R Z6846 u28 28) u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),Z5308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z5980,Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R Z7156 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4284 u26 26) u90 90)⟩,⟨⟨(R u88 Z1113 88),(R (R Z5398 u26 26) u90 90),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2210,(R Z6228 u116 116),Z2210,Z2210⟩,⟨Z3318,(R Z7613 u104 104),Z3318,Z3318⟩,(R Z4620 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4762 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1282 u90 90),Z5426,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2260,Z6370,Z2260,Z2260⟩,⟨Z3385,(R (R Z7752 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R Z5058 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1582,Z5576,Z1582,Z1582⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,Z3715⟩,⟨⟨Z638,(R Z5181 u84 84),Z638,Z638⟩,⟨(R Z1813 u107 107),(R Z5790 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,Z6878,Z2719,Z2719⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z922,(R (R Z5336 u26 26) u90 90),Z922,Z922⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6040,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u121 Z3046 121),Z7275,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,(R Z5464 u107 107),Z1381,Z1381⟩,⟨Z2297,Z6440,Z2297,Z2297⟩,⟨Z3501,(R (R Z7810 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z392 1),(R Z5089 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1634 88),Z5633,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5206 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1829,Z5817,Z1829,Z1829⟩,⟨(R u120 (R u119 Z2854 119) 120),Z6964,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,(R Z4130 u84 84)⟩,⟨⟨Z986,(R (R Z5356 u26 26) u90 90),Z986,Z986⟩,⟨(R u121 Z2126 121),Z6116,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,(R Z7378 u104 104),Z3124,Z3124⟩,Z4416⟩⟩,⟨⟨⟨Z141,(R Z4833 u76 76),Z141,Z141⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5495,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2348,(R Z6548 u28 28),Z2348,Z2348⟩,Z3577⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5120 u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R Z5674 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,Z6811,Z2581,Z2581⟩,Z3835⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5253,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5856,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4248⟩,⟨⟨(R Z1075 u87 87),(R (R (R Z5384 u26 26) u90 90) u107 107),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2185,Z6180,Z2185,Z2185⟩,⟨(R u126 Z3209 126),(R Z7550 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4868 u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1496,Z5526,Z1496,Z1496⟩,⟨Z2407,Z6608,Z2407,Z2407⟩,Z3644⟩,⟨⟨(R Z545 u107 107),(R Z5155 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1752,(R Z5754 u107 107),Z1752,Z1752⟩,⟨(R u119 Z2651 119),Z6856,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3876⟩,⟨⟨(R u65 Z853 65),(R (R Z5317 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1959 102),Z5996,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7168 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5403 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2244,Z6248,Z2244,Z2244⟩,⟨Z3326,Z7627,Z3326,Z3326⟩,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28393 ok28393)
