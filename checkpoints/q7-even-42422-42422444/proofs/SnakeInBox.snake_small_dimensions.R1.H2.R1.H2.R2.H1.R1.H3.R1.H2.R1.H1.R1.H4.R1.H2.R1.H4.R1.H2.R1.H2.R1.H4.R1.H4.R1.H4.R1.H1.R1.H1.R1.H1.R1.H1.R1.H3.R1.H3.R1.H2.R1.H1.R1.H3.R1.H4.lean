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
private def s29697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837764098019508268) (lf 57349) (lf 57349)) (node (lf 1333091880732491784) (lf 136351656640566) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120959836651660) (lf 1103503963624030216) (lf 120959836651660) (lf 120959836651660)) (node (lf 1728691) (lf 828747003763834900) (lf 1728691) (lf 1728691))) (node (node (lf 109960827576452) (lf 109960223178824) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550856883) (lf 139653681234026) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 1103473179177041956) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 900819985864507416) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 1144016568389910586) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 16443179088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522875) (lf 891817192172601406) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 116554004594728) (lf 14966579351) (lf 14966579351)) (node (lf 14295834821) (lf 9371954912317672259668) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 8191093033839028895752) (lf 16577781959) (lf 16577781959)) (lf 3482023))) (node (node (node (lf 1335431) (lf 1138774) (lf 1335431) (lf 1335431)) (node (lf 8633913991695816810634) (lf 125357211287616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750363153) (lf 1130494775867523092) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 891794094777827348) (lf 8523800631) (lf 8523800631))) (node (node (lf 385055) (lf 128652189450326) (lf 385055) (lf 385055)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 1103503965503078436) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 1026930672914726936) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866551) (lf 954868679890862144) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915530023070) (lf 1103500669115629636) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457353) (lf 891817185193279550) (lf 3457353) (lf 3457353))) (node (node (lf 3422904355) (lf 1117021358502264872) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 9150593986731289870426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750920) (lf 972878683709308936) (lf 136354878750920) (lf 136354878750920)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 123159530176596) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1130525562193559572) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 972858889278717972) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695919) (lf 1117015862219309152) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 1026920777310191670) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1103500667102363686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 7969885242734605287460) (lf 3391773) (lf 3391773))) (node (node (lf 50029859659795) (lf 1026943867054456856) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115624304824) (lf 9372062987713613070400) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023779) (lf 138003608223824) (lf 15504023779) (lf 15504023779)) (lf 3359063)) (node (node (lf 94569074278532) (lf 819749695953223724) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 138002266234954) (lf 48933703852041) (lf 48933703852041)) (node (lf 2089195) (lf 666609716033650700) (lf 2089195) (lf 2089195)) (lf 9060024344))) (node (node (node (lf 1122439) (lf 981886982408585274) (lf 1122439) (lf 1122439)) (node (lf 1433771) (lf 128657491050586) (lf 1433771) (lf 1433771)) (node (lf 9003002018649834291348) (lf 137998776270870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 82468741185558) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 981879282806915096) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 7822284280641524072506) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 134702925594672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 891803991053746214) (lf 3195179) (lf 3195179))) (node (node (lf 1279072873453092876) (lf 14227767336) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235375299) (lf 8634085142770878251080) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382180388) (lf 7969660047360073564168) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 8634031084182186917932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 134699301601288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 7969759128750899150860) (lf 811059) (lf 811059)) (lf 94560953106443)))) (node (node (node (node (lf 548869) (lf 12482723851) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 119859250413626) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1130494775330652172) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 738671705970737172) (lf 958565) (lf 958565))) (node (node (lf 614411) (lf 981901276328181844) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 7822257256844736544822) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 90168208261156) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 891797393312710682) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 1026920777309929496) (lf 116558232961156) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 8634058113476532584506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 138003608961118) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408193) (lf 909834889216999492) (lf 3408193) (lf 3408193))) (node (node (lf 794655) (lf 1144030862041055272) (lf 794655) (lf 794655)) (node (lf 14295801989) (lf 1053962166686400598) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927)) (lf 3473779))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 134702523645972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 882806691967041556) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187975) (lf 1008926172627337306) (lf 1187975) (lf 1187975)) (node (lf 100617327796375) (lf 900819986804178998) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 134701314867238) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 101166076002340) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 1008922871206674456) (lf 1677910037) (lf 1677910037)) (node (lf 140200551833759) (lf 9371900858127027437632) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510338137) (lf 138001997496390) (lf 6510338137) (lf 6510338137)) (node (lf 3342667) (lf 999906875724660804) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 8486529217773582450784) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355992207901063921738) (lf 882780299124572168) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 837769595577647158) (lf 13221568645) (lf 13221568645)) (node (lf 103365704237196) (lf 136353669906516) (lf 103365704237196) (lf 103365704237196)) (node (lf 48933972254741) (lf 1103473178237517846) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 6125012669280108625942) (lf 1007723) (lf 1007723))) (node (node (lf 3288473613) (lf 1117018061242564708) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 9371927874227233570870) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357895706) (lf 138000118186026) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244321) (lf 855775192826642470) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 1144037459110920216) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 8412670170690432434248) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (lf 3178841)) (node (node (lf 1026915284114751620) (lf 7084387488397454164012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 666607519896076296) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892559) (lf 6051225687487578062860) (lf 1892559) (lf 1892559)) (lf 105562176487448))) (node (node (node (lf 1122313) (lf 1026922978950807610) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 126458870415456) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 1130494776270176282) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 972878684648833046) (lf 2089087) (lf 2089087))) (node (node (lf 3422773267) (lf 13422362648) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 8412580091001303466042) (lf 102816351084699) (lf 102816351084699)) (node (lf 761947) (lf 138001997414448) (lf 761947) (lf 761947)) (node (lf 3522861) (lf 891806189405732906) (lf 3522861) (lf 3522861))) (node (node (lf 516127) (lf 15301640232) (lf 516127) (lf 516127)) (node (lf 55531042021443) (lf 9371999941716876279880) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099004218327990436) (lf 7231799291609604079624) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381)) (node (node (lf 127005875364007) (lf 8486511174787770613804) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 1103486371437723656) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 101164465651724) (lf 2007267) (lf 2007267)) (lf 1138728)))) (node (node (node (node (lf 548899) (lf 12886040640) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1103490769752735756) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 738671708118220820) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 1117009265149542484) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 8412553067204515938358) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 1130507971080994852) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 972878684917268506) (lf 3211529) (lf 3211529))) (node (node (lf 30238247673875) (lf 1053944574500093976) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200686117051) (lf 9371954898024021098554) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 134702925742142) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195205) (lf 909835988728627270) (lf 3195205) (lf 3195205))) (node (node (lf 6510092313) (lf 136347495612456) (lf 6510092313) (lf 6510092313)) (node (lf 47833655337027) (lf 1117015860944044118) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504023753) (lf 891787497708060680) (lf 15504023753) (lf 15504023753)) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 15301640203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 123158724870216) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 1130512368053829652) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 855765298430066708) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302667) (lf 1053962168901124186) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 8633977046484216512566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007624) (lf 1103486373450989606) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 855785095276511268) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 1144030862041055256) (lf 5972893719) (lf 5972893719)) (node (lf 9371810785588751483038) (lf 8265123235300205346880) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709958095064) (lf 1130525565549002822) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260753) (lf 999917870841004112) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 119858310889516) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 9372063005305799114848) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442827) (lf 8191246156226359771144) (lf 15772442827) (lf 15772442827)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 100064886964278) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 15301640278) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 137998776008726) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 6272631657866327261206) (lf 2056427) (lf 2056427))) (node (node (lf 5435957257) (lf 1144042956669141003) (lf 5435957257) (lf 5435957257)) (node (lf 32439015923739) (lf 9371954895824997842998) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1130512369530224682) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 882806693175001126) (lf 3162407) (lf 3162407))) (node (node (lf 981886983952621706) (lf 954857684640038952) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 981894675970048072) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 56627600613411) (lf 864785692227010604) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564270277) (lf 1103466580228128776) (lf 14564270277) (lf 14564270277)) (node (lf 17114652847) (lf 7305604284502109274124) (lf 17114652847) (lf 17114652847)) (lf 119856096296984))) (node (node (node (lf 79791760533807327459983364) (lf 1116994971498381370) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215841098488869093392) (lf 126459138850916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 138001058578458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783967) (lf 891795194960723990) (lf 17114783967) (lf 17114783967))) (node (node (lf 12013707411) (lf 15033171992) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 8043681238323460374586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 16844980272) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 108863999754288) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 17046683688) (lf 6375596059) (lf 6375596059)) (node (lf 11953868501719538221060) (lf 1053958868151484500) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1612353544697692230) (lf 6051225685288554807304) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3408231)) (node (node (lf 1035927981531652230) (lf 109963377180726) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 1103490769484300296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 972854491232206860) (lf 2023651) (lf 2023651)) (lf 116557292929064)))) (node (node (node (node (lf 1204357) (lf 14227767307) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 1130485979774369812) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7305658332095684329492) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611021453) (lf 123151745466379) (lf 11611021453) (lf 11611021453)) (node (lf 11437512780695877238806) (lf 7822284278442500816950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 1130514568150859812) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 891797393983979546) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 954873077803057176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117039) (lf 9371999934020294885434) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708908190) (lf 1103490773510832196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227975) (lf 111063023091786) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 1144034160575987752) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 1144040757645852758) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040037) (lf 882806691161735176) (lf 2040037) (lf 2040037)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 15436177510) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 136352864600136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 81372115501076) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 7453376399873705295892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 8486457137089800208438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52233044189211) (lf 1130512369261789222) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 7305793448880598712356) (lf 3326231) (lf 3326231))) (node (node (lf 10330573011789929414664) (lf 128649974693912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592305) (lf 9150593972437638709312) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 55528357437477) (lf 128654404042796) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 137999045009434) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 6051198665889813790732) (lf 7315742821) (lf 7315742821)) (lf 3506559))) (node (node (node (lf 73735) (lf 1053942377691824182) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 17046683734) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1103489670912180246) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 8191093041535610290198) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 105557411561496) (lf 9731940489) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 9371981917422762115126) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675210) (lf 138000118448170) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 972878685722574886) (lf 3309863) (lf 3309863))) (node (node (lf 221197) (lf 1144008871808172072) (lf 221197) (lf 221197)) (node (lf 13624729795) (lf 1144024264971305032) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 7231790284410349322248) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375457)) (node (node (lf 30239724199971) (lf 9371810775139363586092) (lf 30239724199971) (lf 30239724199971)) (node (lf 972888033719779464) (lf 1103473177297993736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931)) (lf 126452897726488))) (node (node (node (lf 79174032212100) (lf 1008911876090232839) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1130514567479771162) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 738675004505620506) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 9371846811632964010042) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 134702926594110) (lf 1843421) (lf 1843421)) (node (lf 3522871) (lf 108857020432432) (lf 3522871) (lf 3522871))) (node (node (lf 10671579287) (lf 1008911876090232872) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 9150566961834990714964) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892579) (lf 7231862342004387381256) (lf 1892579) (lf 1892579)) (lf 3391851)) (node (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (node (lf 14765605060) (lf 137997836746760) (lf 14765605060) (lf 14765605060)) (node (lf 2056403) (lf 7305586274501646270484) (lf 2056403) (lf 2056403)) (lf 136348770959400))))) (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 14765555852) (lf 1130525561388253192) (lf 14765555852) (lf 14765555852)) (node (lf 9224480056518695862450) (lf 7010456383720266088468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106507) (lf 1008916276754251848) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 139654620758136) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1130494776941264932) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 7305658335394219212826) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 954863182198259736) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 8265123232001670463546) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 134704671424600) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 104465953325118) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 1008922871206674472) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 8634103163766457532500) (lf 15369576645) (lf 15369576645)) (node (lf 15504007367) (lf 828753600028393480) (lf 15504007367) (lf 15504007367)) (lf 3359091))) (node (node (node (lf 1597575) (lf 14630469643) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 126456722931776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396644407632502259728) (lf 1130496974890811412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 81369229557780) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 136348502523990) (lf 647199) (lf 647199)) (node (lf 135802102669479) (lf 8633941017687197483062) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 828755800930730020) (lf 3326221) (lf 3326221))) (node (node (lf 100065692762246) (lf 1117002666804314136) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551866543) (lf 8043735284817523802176) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1130525565414785092) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 891820483728162884) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 1144042956669141032) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 9371954915616207143002) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 999900281473581064) (lf 1925227) (lf 1925227)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 17046757502) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 125358553464916) (lf 103915460010125) (lf 103915460010125)) (node (lf 981901281160872082) (lf 1130488178931875862) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521802424) (lf 999880487445594132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7600842271574581133446) (lf 1053967664244621323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 1035927976699150390) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 1103503965637296166) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 972867685371740196) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 1035951066443415576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567420) (lf 954873077937373256) (lf 12953567420) (lf 12953567420)) (node (lf 15772459235) (lf 1103503968992739416) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 125355869642914) (lf 8043600165833586163756) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460469257547055112) (lf 138003608412254) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925327) (lf 7969660049559096819724) (lf 1925327) (lf 1925327)) (lf 1105944))) (node (node (node (lf 1237127) (lf 981886982677020730) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 1103500666028621846) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 972859988790083606) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 12214255640) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 864793388808405050) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 138001460478000) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 704552) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 9150593976835685220424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 8191020976244990836744) (lf 15369789637) (lf 15369789637)) (lf 3375461)) (node (node (lf 88859811120685952419553286) (lf 9371900847131911159852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 137997836484616) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111830139851395718072385586) (lf 101164465389580) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94567328481320)))) (node (node (node (node (lf 548871) (lf 12483387450) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 123157785346106) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130496974353940492) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 828752501322055700) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 1008922874092453972) (lf 1155211) (lf 1155211)) (node (lf 837769598262853778) (lf 837769592020877366) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769429) (lf 137999715532836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 882806692369694746) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1116992771199516696) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405495) (lf 9150566947541339553850) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862875) (lf 1130511271360757822) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522881) (lf 107764488208452) (lf 3522881) (lf 3522881))) (node (node (lf 532505) (lf 123151745466408) (lf 532505) (lf 532505)) (node (lf 15369543813) (lf 1117012562409111638) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 765686706665242632) (lf 15503777959) (lf 15503777959)) (lf 3539315))) (node (node (node (lf 1335443) (lf 15033171979) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791027728) (lf 138001058529300) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712130791) (lf 891813891221798932) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 1026940568519524363) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 8043681236124437119030) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671304) (lf 137999849750566) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260687) (lf 891802890870849572) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 1026937269984591896) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084410014100092207262) (lf 981890277923536960) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338129) (lf 1103500669249847366) (lf 6510338129) (lf 6510338129)) (node (lf 3178833) (lf 972886377069412422) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 109962706092076) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 8634103170363527299168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992207901063921706) (lf 7969876220142187741192) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 864791188308672523) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 139652204838996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 1130494776001740822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007707) (lf 828747003898052630) (lf 1007707) (lf 1007707))) (node (node (lf 5435957261) (lf 1144039658134208523) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 8412724203990356328502) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1130507971483648042) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277089) (lf 891803990382477350) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 1144042956669141016) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8486457146985404858440) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7969624018563054534664) (lf 15772442819) (lf 15772442819)) (lf 3227993)) (node (node (lf 125355869642884) (lf 8264979109117012951084) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270279) (lf 1130484879457419272) (lf 14564270279) (lf 14564270279)) (node (lf 2089167) (lf 6125012663782550487052) (lf 2089167) (lf 2089167)) (lf 109960223064088))) (node (node (node (lf 40133852209157) (lf 1035930178205564986) (lf 40133852209157) (lf 40133852209157)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 765696606900404250) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832141406) (lf 999900282413105174) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 5570256915) (lf 14227767320) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 8633941019886220738618) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 134703730999344) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 972870983906361386) (lf 3178801) (lf 3178801))) (node (node (lf 778271) (lf 15435874344) (lf 778271) (lf 778271)) (node (lf 55531042054213) (lf 1008922871206690900) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 819750800901554310) (lf 8486529189186280128556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772246211) (lf 1130507969201946632) (lf 15772246211) (lf 15772246211)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251)) (lf 100064618266664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422878792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 1130514566540247052) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7969732111551181389844) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 119855827861590) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 8633913996089433210934) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865689) (lf 1103489671851704356) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 999900282681540634) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 1144016568389681176) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691372719) (lf 8634103149472806371386) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612367) (lf 138001460625470) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227973) (lf 108863999836230) (lf 3227973) (lf 3227973))) (node (node (lf 10625756967207314849808) (lf 139646433148968) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 56629748359235) (lf 1144037459110920278) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040039) (lf 74772159791112) (lf 2040039) (lf 2040039)) (lf 3424633))) (node (node (node (lf 1089541) (lf 15301959780) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 125357748158536) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1130514567077117972) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7969849205141493235732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 9371846809433940754486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554312) (lf 1130507971215212582) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 1677893641) (lf 119852807929880) (lf 1677893641) (lf 1677893641)) (node (lf 9371810785588483047582) (lf 9371927879724791709760) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101313244) (lf 134703731048522) (lf 15101313244) (lf 15101313244)) (lf 3342673)) (node (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 9150639028225121796196) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442795) (lf 972852292208951304) (lf 15772442795) (lf 15772442795)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 981884783653765174) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 15435874390) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 134702523662358) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 828752501456273430) (lf 2056411) (lf 2056411))) (node (node (lf 401425) (lf 94560953106456) (lf 401425) (lf 401425)) (node (lf 11585104751532957909034) (lf 8486529194683838267446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 1103492970789290026) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 891813892429758502) (lf 3211559) (lf 3211559))) (node (node (lf 981886983751221386) (lf 94563771711528) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 1008916274136924232) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520133) (lf 666607514862911496) (lf 59930162520133) (lf 59930162520133)) (lf 3440987)) (node (node (lf 30239724216359) (lf 8043645201829859950636) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 1130488177992351752) (lf 119310502109321) (lf 119310502109321)) (node (lf 1144042963649282222) (lf 7969687071156861091852) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 123154362794008))) (node (node (node (lf 79791760605864921497911300) (lf 1144016569262653498) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681342992) (lf 128658162139236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 1130507970409906202) (lf 1777753) (lf 1777753)) (node (lf 17114783935) (lf 7969885235038023893014) (lf 17114783935) (lf 17114783935))) (node (node (lf 14161191059) (lf 15301640216) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 8265042167208377647162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 134704670638128) (lf 14832853205) (lf 14832853205)) (node (lf 3326257) (lf 12348686384) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 900819985864507432) (lf 4228112407) (lf 4228112407)) (node (lf 11953940559313576148996) (lf 1117009263874195540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1612353544697692198) (lf 828747002958528520) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3424615)) (node (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 1130512367248523272) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 5682272796012252938260) (lf 2023635) (lf 2023635)) (lf 9060401192)))) (node (node (node (node (lf 1335429) (lf 14228217940) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 12885606464) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695943) (lf 1130488178797658132) (lf 1695943) (lf 1695943)) (node (lf 8121147447) (lf 747678907372978196) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 123154631229526) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957911) (lf 864791189785149494) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 134701180911652) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 6272640672762163413028) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 109956934729752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 9372062984415078187066) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 1130512371275055172) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260743) (lf 118759604551760) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 1026943867054456872) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1144050653250650198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876169) (lf 891813890416492552) (lf 1876169) (lf 1876169)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 15704580202) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 139651399532616) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 137998642053140) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 891794095449096212) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695879) (lf 1053965465221333003) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 1130514568285077542) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490073) (lf 882795692287361060) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 136347495612440) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 9371954901322555981888) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 134704670638160) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 137999716098084) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 828743704692031500) (lf 7315742765) (lf 7315742765)) (lf 9059893259))) (node (node (node (lf 188423) (lf 864793387331960843) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1130512368188047382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 828753600967917590) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 9731932296) (lf 123151745089560) (lf 9731932296) (lf 9731932296)) (node (lf 105016045559963) (lf 9371999931821271629878) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 1130525563669954602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 999900283486847014) (lf 3326247) (lf 3326247))) (node (node (lf 1812111373) (lf 12482723880) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 8412697192288196706376) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 7305577260705321746440) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408225)) (node (node (lf 56628540137507) (lf 9371846803936382615596) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 1007715) (lf 7231871351402665394188) (lf 1007715) (lf 1007715)) (lf 136348502523928))) (node (node (node (lf 900799099506311300) (lf 1008911878707740736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 137999044706330) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 7010501423015074758682) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 17046683672) (lf 12013756563) (lf 12013756563)) (node (lf 105565801365676) (lf 9371900854828492554298) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810645) (lf 138001998348358) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 972886377069330480) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 1026926274868150312) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 9371927890719907987540) (lf 14295802051) (lf 14295802051)) (node (lf 2023655) (lf 7305649318299359805448) (lf 2023655) (lf 2023655)) (lf 3441003)) (node (node (lf 26940786647049) (lf 125356540198966) (lf 26940786647049) (lf 26940786647049)) (node (lf 120959836651660) (lf 1103500665089097736) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056371) (lf 675621313334919188) (lf 2056371) (lf 2056371)) (lf 11543830572))))) (node (node (node (node (node (lf 155653) (lf 12214255627) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 105565599039546) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1130484879725854732) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 7969687075554907602964) (lf 2007157) (lf 2007157))) (node (node (lf 221195) (lf 1035937874518523976) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 1103475378200330276) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 10000416900) (lf 100061329932312) (lf 10000416900) (lf 10000416900)) (node (lf 69823216705591) (lf 8412697184591615311930) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 138003206307928) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 972881985465417790) (lf 3277119) (lf 3277119))) (node (node (lf 999903581552459926) (lf 1035944469373550632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495621) (lf 9371999948313946046548) (lf 13490495621) (lf 13490495621)) (node (lf 15504007335) (lf 7305658325498614562824) (lf 15504007335) (lf 15504007335)) (lf 3391859))) (node (node (node (lf 1204363) (lf 14630871130) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 128655746220096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513254010252492816) (lf 134700106907668) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798647) (lf 972858889278455828) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 139647037456470) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669463) (lf 9150449851752004452406) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762026697) (lf 1103475378334548006) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383))) (node (node (lf 100066162565254) (lf 1144024264971190296) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551866527) (lf 8265096213702441074752) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338141) (lf 1130514570432561222) (lf 6510338141) (lf 6510338141)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 9371972930014716657754) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 7969849198544423469064) (lf 59930564976683) (lf 59930564976683)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 17046683659) (lf 10000343173) (lf 10000343173)) (node (lf 103365704237220) (lf 126458065109076) (lf 103365704237220) (lf 103365704237220)) (node (lf 1744981) (lf 1103472078725873686) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8191327227616722354196) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1053967666459263076) (lf 1187857) (lf 1187857)) (node (lf 16644513974) (lf 1116992771199778870) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961290) (lf 1130525563401519142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 828755801064947750) (lf 3490077) (lf 3490077))) (node (node (lf 102815008776339) (lf 1053965465221333016) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953567416) (lf 8043735289215570313288) (lf 12953567416) (lf 12953567416)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (lf 3473751)) (node (node (lf 1026915284114751620) (lf 8264961094718503436332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1130480481410842632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925295) (lf 5682272791614206427148) (lf 1925295) (lf 1925295)) (lf 1138712))) (node (node (node (lf 1368199) (lf 1008908580441292858) (lf 1368199) (lf 1368199)) (node (lf 1433767) (lf 139652607492186) (lf 1433767) (lf 1433767)) (node (lf 52232775720983) (lf 1130525562327777302) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 891813891356016662) (lf 1810621) (lf 1810621))) (node (node (lf 3422740499) (lf 12482723864) (lf 3422740499) (lf 3422740499)) (node (lf 105015911276699) (lf 8043645209526441345082) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321755) (lf 134703328297008) (lf 6510321755) (lf 6510321755)) (node (lf 3309867) (lf 972868784883367974) (lf 3309867) (lf 3309867))) (node (node (lf 253979) (lf 14630469672) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 5682272789415183171592) (lf 15369789605) (lf 15369789605)) (lf 3391845)) (node (node (lf 88859811120685952352403462) (lf 8265123224305089069100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 134702523547656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 891789696731316236) (lf 2023669) (lf 2023669)) (lf 1105960)))) (node (node (node (node (lf 286739) (lf 12886007872) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 125356808634426) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 137998104920076) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7010501419716539875348) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 1026937272601968724) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 134702523777060) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 891813891624452122) (lf 3383707) (lf 3383707))) (node (node (lf 14228299908) (lf 1144014369366392856) (lf 14228299908) (lf 14228299908)) (node (lf 106115691405487) (lf 9371927876426256826426) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 1130512370872401982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 972885284000301124) (lf 3547567) (lf 3547567))) (node (node (lf 794649) (lf 125351037157416) (lf 794649) (lf 794649)) (node (lf 8412670170696942895236) (lf 1026943867054456918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 828755799051681800) (lf 1892581) (lf 1892581)) (lf 3252619))) (node (node (node (lf 1597587) (lf 15033524320) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 13422477384) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 1130507970007253012) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 101165002522644) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 1026940571136852058) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 8412616117599299239990) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 134702523793446) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 90165322580004) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 1053958868151468056) (lf 48929945346069) (lf 48929945346069)) (node (lf 9371810785588751548590) (lf 1008911876090413120) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6510288977) (lf 972886379418288198) (lf 6510288977) (lf 6510288977)) (node (lf 3211601) (lf 999907975236288582) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9371972933313251541088) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 891787498379329544) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 11074117765) (lf 11074117765)) (node (lf 103365704188044) (lf 14630469718) (lf 103365704188044) (lf 103365704188044)) (node (lf 102762974726248130400632852) (lf 1130496975025029142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 7305604289999667413014) (lf 1007675) (lf 1007675))) (node (node (lf 139273) (lf 1144039659006836836) (lf 139273) (lf 139273)) (node (lf 34638576115755) (lf 8486511180285328752694) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825607806998102042) (lf 1130511270018580522) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227941) (lf 972868784883105830) (lf 3227941) (lf 3227941))) (node (node (lf 837756402512576650) (lf 11543085096) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 8634031099575349706824) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 5534689829625983565832) (lf 15772442787) (lf 15772442787)) (lf 3277145)) (node (node (lf 1368103) (lf 8633913990591875072044) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1103464381204840456) (lf 119310502125705) (lf 119310502125705)) (node (lf 2089135) (lf 828747003226963980) (lf 2089135) (lf 2089135)) (lf 9060401176))) (node (node (node (lf 40134926082057) (lf 1053944574500093963) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416572945) (lf 136354475212896) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 1130496975293464602) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141374) (lf 882787995705966614) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10134659219) (lf 704536) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 9150449853951027707962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794717) (lf 138002265882672) (lf 794717) (lf 794717)) (node (lf 3244337) (lf 891806190077001770) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 15704342568) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692805) (lf 1026937269984608340) (lf 46734143692805) (lf 46734143692805)) (node (lf 56631493189671) (lf 675614716265152520) (lf 56631493189671) (lf 56631493189671)) (lf 3539301)) (node (node (lf 1035923583015338118) (lf 102266795671606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772377291) (lf 1103489669972656136) (lf 15772377291) (lf 15772377291)) (node (lf 2007219) (lf 891789697402585100) (lf 2007219) (lf 2007219)) (lf 102263909990440)))) (node (node (node (node (lf 1106053) (lf 13422911560) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 137998105182220) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 747678905225494548) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652990688889487364) (lf 119856096297046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578662) (lf 9150422830154240180278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1103490771363348516) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 7305793443383040573466) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 1053947873035026456) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372703) (lf 9371972912422530613306) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612319) (lf 1103500668712976446) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162439) (lf 972886383511928902) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1008926169741606952) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1144039658134208598) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892553) (lf 972852292208689160) (lf 1892553) (lf 1892553)) (lf 3449251))) (node (node (node (lf 872488965) (lf 15436144742) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 126457259802696) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151171) (lf 81371712847892) (lf 5839151171) (lf 5839151171)) (node (lf 1144050661371723958) (lf 7305793440084505690132) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1695883) (lf 1144034161448697946) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 954863182332723254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1130511269750145062) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 101166076264484) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 123151745466392) (lf 5972893717) (lf 5972893717)) (node (lf 9371806279240076607646) (lf 8412724209487914467392) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101313240) (lf 138002265931850) (lf 15101313240) (lf 15101313240)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 125355869110316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 9371999957110039068772) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772246187) (lf 999873890375827464) (lf 15772246187) (lf 15772246187)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 1008906381418037302) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 15704342614) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 138001058545686) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 738672807629848598) (lf 2056379) (lf 2056379))) (node (node (lf 663569) (lf 327704) (lf 663569) (lf 663569)) (node (lf 11585104751532957909018) (lf 9371972910223507357750) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 1130514568553513002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 909828290939273254) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 981879282806915112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 1026930672914841672) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 828743704423596040) (lf 59930162274341) (lf 59930162274341)) (lf 3490139)) (node (node (lf 56628003282983) (lf 8412580083304722071596) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495625) (lf 1103472077786349576) (lf 13490495625) (lf 13490495625)) (node (lf 1007735) (lf 828752500785184780) (lf 1007735) (lf 1007735)) (lf 123154631229464))) (node (node (node (lf 79791760605869319544422404) (lf 900825487650652224) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11215908654132681310224) (lf 136354743648356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348821) (lf 1130511268944838682) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114587327) (lf 972859988790345750) (lf 17114587327) (lf 17114587327))) (node (node (lf 10403111059) (lf 15435874328) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 8486403096093294919738) (lf 12953559227) (lf 12953559227)) (node (lf 1810651) (lf 134705073340464) (lf 1810651) (lf 1810651)) (node (lf 3359031) (lf 118759604551728) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 900822184887795752) (lf 6375596055) (lf 6375596055)) (node (lf 11953940565910847266820) (lf 8265123246295321624660) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13208400238163494748198) (lf 7305604282303086018568) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 26940786663461) (lf 12214517814) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832722061) (lf 1130514566271811592) (lf 14832722061) (lf 14832722061)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603)) (lf 123154362794024)))) (node (node (node (node (lf 1597573) (lf 1106006) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 119859653066816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 1103472078591655956) (lf 1827023) (lf 1827023)) (node (lf 8523800679) (lf 7969741118750436147220) (lf 8523800679) (lf 8523800679))) (node (node (lf 774698310208405636) (lf 125351037157387) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091751) (lf 8043645207327418089526) (lf 105015777091751) (lf 105015777091751)) (node (lf 103971162662587912732344344) (lf 137999715794980) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 981894675969933336) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309487) (lf 8043681241621995257920) (lf 105015911309487) (lf 105015911309487)) (node (lf 9371954918371161129118) (lf 134703328395332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293511) (lf 122058139484240) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 1117015860944044072) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983305) (lf 909828288926007304) (lf 16711983305) (lf 16711983305)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 15704612970) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 14227783764) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1103500665894404116) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 7969885233938512265236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 1053965467436007520) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 9371900852629469298742) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905995) (lf 134701315129382) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522841) (lf 7969876235535350530084) (lf 3522841) (lf 3522841))) (node (node (lf 6107160603) (lf 139646433148952) (lf 6107160603) (lf 6107160603)) (node (lf 106115691421881) (lf 9371972915721065496640) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 118755510911056) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 125905692565667) (lf 139649520484396) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 16845283376) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 7010429357724455305228) (lf 7315693613) (lf 7315693613)) (lf 9060024331))) (node (node (node (lf 319495) (lf 954865384912748602) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 1130514567211335702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 747680006884605974) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 9372062982216054931510) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 16443179056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457321) (lf 7305793449980110340134) (lf 3457321) (lf 3457321))) (node (node (lf 172045) (lf 12885426216) (lf 172045) (lf 172045)) (node (lf 15235342531) (lf 9150566955237920948296) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 7453151213295266594824) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440993)) (node (node (lf 88858040197222780681601030) (lf 8265096202707324796972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1103475376321282056) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007699) (lf 7305658327697637818380) (lf 1007699) (lf 1007699)) (lf 139647037456408))) (node (node (node (lf 109960357789828) (lf 1035933476472012864) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 1130522264061280282) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 7305649328194964455450) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 837769590141796376) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 981886979388653626) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 134703731900490) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 118753162035248) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 954873077803057192) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 8486511196778003169364) (lf 15369543875) (lf 15369543875)) (node (lf 1892551) (lf 738665111048454152) (lf 1892551) (lf 1892551)) (lf 3457387)) (node (node (lf 1333091880732508196) (lf 126456051843126) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13557596300) (lf 972852294557827080) (lf 13557596300) (lf 13557596300)) (node (lf 1859795) (lf 7969669061156398088212) (lf 1859795) (lf 1859795)) (lf 11543085067))))) (node (node (node (node (node (lf 286725) (lf 12214951990) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1130488178260787212) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 6125057704176870785044) (lf 991349) (lf 991349))) (node (node (lf 352267) (lf 116557561380948) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 7379535399074901999670) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 134701180649508) (lf 66526426882073) (lf 66526426882073)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251))) (node (node (lf 14228299922) (lf 981884780365135896) (lf 14228299922) (lf 14228299922)) (node (lf 69823216705583) (lf 8486484160886587736122) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 134705074077790) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 532511) (lf 1117009263874179112) (lf 532511) (lf 532511)) (node (lf 15369674949) (lf 1026940568519524438) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 747672310303211528) (lf 16577781959) (lf 16577781959)) (lf 3424627))) (node (node (node (lf 1335435) (lf 15033171975) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 137998641790996) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 855785094202769428) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 139647305891926) (lf 1187979) (lf 1187979)) (node (lf 105015642841239) (lf 7822320307239519846454) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1130496976098770982) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 7969759141945038684196) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 116554004594712) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 9150539929242110165056) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 134703462613062) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 972885277557784644) (lf 3244363) (lf 3244363))) (node (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 9372063002007264231514) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 58830516477995) (lf 7305793433487435923464) (lf 58830516477995) (lf 58830516477995)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 17046790270) (lf 11074084997) (lf 11074084997)) (node (lf 95119165653132) (lf 128657088397396) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 1130493676490096662) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 6051225692985136201750) (lf 1040507) (lf 1040507))) (node (node (lf 1140957193) (lf 1117018060974129252) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1144014369366655030) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 134701583302698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178785) (lf 101166210220070) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 1117015860944044056) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953551032) (lf 8265096218100487585864) (lf 12953551032) (lf 12953551032)) (node (lf 15369789603) (lf 5534653800828964536328) (lf 15369789603) (lf 15369789603)) (lf 3490135)) (node (node (lf 125355399856260) (lf 8486322023603420708908) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 666607519493423112) (lf 13490512069) (lf 13490512069)) (node (lf 2089191) (lf 675616915288408076) (lf 2089191) (lf 2089191)) (lf 100064618266648))) (node (node (node (lf 1630343) (lf 1026922976333217803) (lf 1630343) (lf 1630343)) (node (lf 1564847) (lf 125359358771296) (lf 1564847) (lf 1564847)) (node (lf 48934106488855) (lf 1130493676758532122) (lf 48934106488855) (lf 48934106488855)) (node (lf 137455329837244) (lf 101165136740374) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 5570224147) (lf 12885426200) (lf 5570224147) (lf 5570224147)) (node (lf 105015911211163) (lf 8265006138411358617658) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 134703462531120) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 101166478655530) (lf 3391789) (lf 3391789))) (node (node (lf 253975) (lf 15033172008) (lf 253975) (lf 253975)) (node (lf 46734143692867) (lf 9371981927318366765128) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369543845) (lf 828744803935240200) (lf 15369543845) (lf 15369543845)) (lf 3424613)) (node (node (lf 127005875298467) (lf 8412724198492798189612) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 138001058430984) (lf 14698537163) (lf 14698537163)) (node (lf 2056437) (lf 972854491231944716) (lf 2056437) (lf 2056437)) (lf 327691)))) (node (node (node (node (lf 548883) (lf 12885426187) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 126456320278586) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 7305649324896429572116) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 1053958870366240852) (lf 1400971) (lf 1400971)) (node (lf 34638307680295) (lf 8264979114614571089974) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 1103486373316771876) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 101165405175834) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 864793387331960856) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 8412724206189379584058) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862863) (lf 1130514569895690302) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178821) (lf 999906881764573252) (lf 3178821) (lf 3178821))) (node (node (lf 794689) (lf 128649974693928) (lf 794689) (lf 794689)) (node (lf 1630279) (lf 1053965465221333078) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 101164196954120) (lf 16711999717) (lf 16711999717)) (lf 3375481))) (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 119860189937736) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1103489670777962516) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 972878684514615316) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 1053962166686400523) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 8486403093894271664182) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006204616) (lf 138001058676774) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326223) (lf 972867685371478052) (lf 3326223) (lf 3326223))) (node (node (lf 1677910025) (lf 1117009263874179096) (lf 1677910025) (lf 1677910025)) (node (lf 9371810785588751548574) (lf 1144019866924793920) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12986944728738600517712) (lf 1103503967784779846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244369) (lf 8191327255104513048646) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 11543429164) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207350703931434) (lf 7969885227341442498568) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 954863185889493046) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 15033172054) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 134700241125398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089211) (lf 693636811356061718) (lf 2089211) (lf 2089211))) (node (node (lf 3288473609) (lf 1117021359777448042) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1103490771766001706) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309861) (lf 855785095410728998) (lf 3309861) (lf 3309861))) (node (node (lf 981871590588432522) (lf 900814488306286632) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 9150539933640156676168) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 6051198663690790535176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067)) (node (node (lf 30239321546787) (lf 7379562415175108132908) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512009) (lf 1130485978969063432) (lf 13490512009) (lf 13490512009)) (node (lf 17114685671) (lf 7010456379322219577356) (lf 17114685671) (lf 17114685671)) (lf 9328836632))) (node (node (node (lf 79790579942186610048679940) (lf 1053944576715079738) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 137999044444186) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902398014) (lf 7969876227838769135638) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 14630469656) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 9371810782835944980538) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761941) (lf 16442327088) (lf 761941) (lf 761941)) (node (lf 3260721) (lf 104465953177648) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 16643981352) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 1035944469373567060) (lf 55531042021381) (lf 55531042021381)) (node (lf 65427854647335) (lf 7969669054559328321544) (lf 65427854647335) (lf 65427854647335)) (lf 3359079)) (node (node (lf 1035927981061849222) (lf 105565330604086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 1130511267736879112) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056439) (lf 7969885229540465754124) (lf 2056439) (lf 2056439)) (lf 109960223064104)))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695947) (lf 1130525561656688652) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 828753600833699860) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940485) (lf 123154362794070) (lf 9731940485) (lf 9731940485)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 1130512369127571492) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 7453376403172240179226) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 1144019866924613656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117047) (lf 9150639005135377612858) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621479630) (lf 1130525565012131902) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211591) (lf 999907981276201030) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 1053962166686400552) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1117019159478976598) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 855785093397463048) (lf 16711999689) (lf 16711999689)) (lf 3473785))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 128656283091016) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839151123) (lf 134700107169812) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 882786896194338836) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1026943869671735392) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 8412670160794827784246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189259) (lf 1103490771497566246) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293463) (lf 972878685588357156) (lf 3293463) (lf 3293463))) (node (node (lf 5972893705) (lf 125351037157400) (lf 5972893705) (lf 5972893705)) (node (lf 1581121) (lf 8486511185782886891584) (lf 1581121) (lf 1581121)) (node (lf 15101296856) (lf 1103500669518282826) (lf 15101296856) (lf 15101296856)) (lf 3391829)) (node (node (lf 1351717) (lf 126455380754476) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9372063008604333998182) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126029114627145898) (lf 8191327221019652587528) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3473791))) (node (node (node (lf 1105927) (lf 1026920779927552054) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 16643981398) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 1130507970141470742) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007725) (lf 7969732112650693017622) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 100059182333976) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 9150620988537844842550) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245001371) (lf 134701583564842) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 101166210482214) (lf 3260711) (lf 3260711))) (node (node (lf 221205) (lf 1053936877918584872) (lf 221205) (lf 221205)) (node (lf 15235326147) (lf 1117002666804428872) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 7010429355525432049672) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3318163)) (node (node (lf 56628540153895) (lf 8486367059599694495788) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270217) (lf 1130493675550572552) (lf 14564270217) (lf 14564270217)) (node (lf 974947) (lf 7969732107153134878732) (lf 974947) (lf 974947)) (lf 125353386082328))) (node (node (node (lf 79791760605869320014209030) (lf 105562176667712) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215908654132547092496) (lf 139653278580836) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106603593) (lf 1130512368456482842) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443547838) (lf 6125057707475405668378) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013723795) (lf 15704342552) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 138003608223792) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 891817184522125360) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 981886979388424232) (lf 6375858207) (lf 6375858207)) (node (lf 13490495683) (lf 8634058127770183745620) (lf 13490495683) (lf 13490495683)) (node (lf 1612353544697462822) (lf 828752500516749320) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3359083)) (node (node (lf 22542605918217) (lf 119858981978166) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832672909) (lf 134699301863432) (lf 14832672909) (lf 14832672909)) (node (lf 2056419) (lf 7231799298206673846292) (lf 2056419) (lf 2056419)) (lf 136348502523944)))) (node (node (node (node (lf 1204359) (lf 704523) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 123158187999296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 1130493676355878932) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 7969759133148945661972) (lf 8523800663) (lf 8523800663))) (node (node (lf 253969) (lf 125353654517846) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297449857048) (lf 1103500666968145956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 1008916274136809496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 9371846814931498893376) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144037465621381278) (lf 138001863278660) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342663) (lf 999917876880851032) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 1117018059967332392) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 8634085152666482901082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040009) (lf 101164197216264) (lf 2040009) (lf 2040009)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 16644104312) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 972858891627593748) (lf 14698569923) (lf 14698569923)) (node (lf 206716307144792) (lf 909808493958610964) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695903) (lf 1117015860944044043) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 981884780365398070) (lf 12886417590) (lf 12886417590)) (node (lf 52232909905947) (lf 137999850012710) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 891802891542118436) (lf 3195163) (lf 3195163))) (node (node (lf 6107389979) (lf 1144034160575987736) (lf 6107389979) (lf 6107389979)) (node (lf 106115624304824) (lf 9371999937318829768768) (lf 106115624304824) (lf 106115624304824)) (node (lf 7181492323) (lf 134705073340496) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 125905692565637) (lf 7379517379178834346028) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 138001863581764) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 7305577262904345001996) (lf 1925351) (lf 1925351)) (lf 9060401163))) (node (node (node (lf 581639) (lf 102263910219834) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 134700241387542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 7969741119849947774998) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 837764092583575576) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 7379562422871689527354) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 16845832240) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 882796791798988838) (lf 3162411) (lf 3162411))) (node (node (lf 761877) (lf 13422362664) (lf 761877) (lf 761877)) (node (lf 14161633475) (lf 9371927884122838220872) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 666607517010395144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 8412670155297269645356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1130496974085505032) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 828755799320117260) (lf 811091) (lf 811091)) (lf 139647305891864))) (node (node (node (lf 109960827576454) (lf 1144019866924613643) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 1130525562596212762) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7969732114849716273178) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 864791188308672536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 1008908577555529786) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 138002266783818) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 882809992917844030) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 1144024264971190312) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 9150593983432754987092) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892519) (lf 7969732104954111623176) (lf 1892519) (lf 1892519)) (lf 3285391)) (node (node (lf 1333088032240467976) (lf 128655075131446) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14765605004) (lf 1130522262853320712) (lf 14765605004) (lf 14765605004)) (node (lf 1859763) (lf 6051225691885624573972) (lf 1859763) (lf 1859763)) (lf 11543863340))))))
set_option maxRecDepth 524288 in
private def p29697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a044a8810318451f8646981f50fc101f6030864f0ca201e403e80af0b2a174a3f0c65511be194c4708047027e319a0e5d07b1fd2034c0e580191fea40547ef89550d0207e4835804d00a22f140ae8bca83971f840e58fdf80c605fc7ef41cb9fd21f847fa901504ce034c83d825300ba255434081f920d62f3c5e9895702622ffc32081cb05920cdc2c68f798c9e194481585d292af194c32a88e1027e237a4aacbdf189a07e409788d28d03099c129805d0c9e19440cd8681080a174c2b58f79207d1f8613380d320f6094c0e6805d1fd2194c32786510056009401687e1015602fc2e983f10ad605ec04e9015038241ac81386530ca225544ab8fcd07ba41223f0c02d004a00ac13380d320f6094c0e6805d1fd2194c32786510caa0cc419b81c120d625544ab87e11f9e10141ee85d307e215ac8248cd4a0f7099c329864f0caa058c19a829f02a241da83cc061053e3f1c03c507782ce059462146df8f3a1b7a7c0c0471f0141d6329865119aa3df46685073811e097c32a86510442089411381950d0141c60529021a0423f4a837c78d0da941b66268c2317be04ac08b506b83ea07e45eb506982fe0a7c83150678d9241963c68692a0c7018c09250618ca619445fa8f7d17e5414e02e81f920a5417e0ab8c20a0b303140678bdb00c2416282eccbb1efa32e282dc05b014a408c08d5059819e03245ed8fe318111bee3d886faa0af02fc19a50558ca619447be8d28a0a700dc037469d8f3e1a727e6cfcd04e141461468fd29e9f178c32d8f4f0f051a36346866ea09f181c3468fa8a09734a48258d40a09b15647f5c5e31fd61d8a369c08700ba066c81f820b0da61e7c3705021a0421b52825c4192071412665d8bf5207e033c7bc50178d4a1e7434d471d8116010c04e46858e3e1a0e05286850d5d19ee36886d90cf61a0c347871d202d411e35480a4a02f405c03950458f1a1c62821c05d00be32e2820c195044940fe0cd81dea07b197c32a864f0bf617bc15b8347065940ee1a7846b074140e6329864f0a4140de0158224a06b017432a865103ba3f4c0ca8cc904be08927e8c08d1fa140ce7be8d30a06303740718ff518d940be63b8f7d18f140b60378005022d40ae202901ea053011403c4c0d82b23032813cc0b02b231b2812c78d0d65408e35990218f1a1aa280fc0a50d5a09cc80ec6830de1406e80c8c7f02ea310a80cc16d02e2319280bc00907394056042808718d9404e0458fc8a0231e74358500f80b600e4066812f00de3f2e0528fcb0d1d4036235811aa0170a3419b90088d03094c02e86550c9e02947e786a9066e1a0419686d5051a0772804c26f1eee0772803c79d0da1401632f86550ca20924126808f04be400e0d28224a00310542904fff8f3a1c527fec40900be05c405286a50d5219ec340872b0e32108c27f839a9ff71e7c3534fe79fce1ab27dec65f0caa193c7de4ff99f961b1a7fbc0d900f13fd60bd8fb29fe7013404e4ff181da047a7f7c05d025e07e408b81dd0d6a1dfc36b4fed822e01bc358879d0d1d3fae3d887829fd319543288fdb811e3f6a7b2c0911ec93f9e0ee8fe58d061b627f1c04300f13f863d987798f4a1de27efc29f023d3f7636c80a50d061ab27e8c6550ca63f427edc25f0441070e0e1801b03953f6632a865302a302340a84fd787a63f027eac08d1fa13f4e0cd81dc9fa303d40aa4fcf84de3f3605286eb1f971e743524fc9809602724a9c95912aa14144a94fc78caa193c7e2c0ab015a0cd27e1c06504c6068c0f54fc180c201f27dfc45902113ef60568fbb868e0cc27a0c6150cda3d0431c4fb980ce0d441d34fb7803a00bc0e04fb58cda1a363d7868d0f431e8432d4fb38caa194c7a1c08d02a90cbe30a8f42865b0cbc05e832c9f6302fc19846f98c220e0427d845a8d171a2c37c41af835a06bc301463d889a1cf431e86898d121e627d7c6110ccd3eb61b284029f57185c31c4fa98c2a3e6a7d3c67b0e5610927d2c623073211ba7d1c18306623e86060851e9f3f18b430682bd0c853e76310866e8deb1ec437a4f9b8c8e19ba3c3c4f50ccd1d3e3c385e28e731e5439c46bb8d121aea37bc7b10e9d1a1e34386f7052d3e6639a87418f621d027cbc65505da0bbc143821e9f2b180c7c9c02b005a153a7c8c1b304c2087a7c7c25d043d3e3627d838707f13e2e27a83ed07f13e263058477085e112a7c3c1a7034a3dd27c2c1a5047a08727c1c31105d93e0603083d700f93dfe07881049efb0244209835907e13dee07681049ef309c47bbc6d10f3a1baa178c65505ee0bc27bac65505e13dce05580af0a313dc63278f6f85f2199a7b6c06707453dae3bf86b49ed3196c3b387950f4d06a60d381a90c053d9e033841307453d9620a83f09ec710740614f6181e6110a7afc4f907fd3d7620384269eb7018403c4f5989f2100a7abc60d0c52190a58cc64f0ca2195458c4f5580c20f5403d4f538e2a3d463ce872a8a372fd42608c028a2f146c05f85168e13196c19d87a30f4a1c227a7c7b10f413d3613082209e97181c31d85591e931e443b2c7a50ec93d1e2fc85eb1e8b13e43334f438c7619b47a0c78f1e7f1ec43d74f3d8c0e1864243863c9e7703f40a74f398c0e186c31e4f37887610f40184f358c9a09ec17f82d283e706ac12e81f29e67139432584ff0866131231cc6070c71) (ReplayFast.packedGroup 6 0x2f1683f8cb51fda05f40bd816300b2345c66d80cd010e09645e280a515271aa43c686b315252f160be80bf0162194c3288655213a2f1469c509d817e02f43278651081a34c483ec58b0ba532d665a817d10962b246624cb5909602f405886530ca2195483e8c2d996a30b46534cb5909623847f6817b196603340b180bf017a01643278651010e096405286a90f1a1c6465a8cbb0ba615ac81d857d197132d642588e11fda02fc05880590ca619447be83f119720d241a9846b07360ecc65a48e18ca61944470509b867209d283ec28d017a02dc05886530caa41f40f550418ad607b2816c57f03d93fee29584289fdb301c4258ac918952f161f8802d02a52b2605f80bd0c9e19444abc57f0ba5216e05e80b10ca219547e981dd20823132425cc0702f6255c62b825b019a216c2fd85ef039a0aec02c865f068631440fc83391096426a4abc0cd10b602fc05e805912ae07e40fb8ac91915255e42d816312ae096c09786b780b21adc3ab86d903ba00340038fec8d6f016434b86b72059255e42d817b02c602c402c86530caa2f14066812f00de1a3c3ce86b112ad2b267fd877f21392a36329864f0caa2b241808a8c8e0b1dfc382509d8d6a2a4e0b180b100b2194c32a812f12af2a4c08b485b82f6216c14889571ff307e4671487f814a3fe40c9485b82f6301c02c865f0c9e195462b80cd04b60d0c80181f90672426c42d830510fd426e603817b18ae0ce40be8c65210e058c84cc0a521171a943ce86eb04e9421e3298651081e104462e8f7d18b5255e0bd80bd0162016432986510caa0a445e280cd025e01bc347879d0d4a1ac44ab8257199630b683e822492af05ec09780cd02fa345c0b180590ca619444ab8c2d01be04642358d0d1efa343c044840f0149255e0588956a007338c1488c509ff7095c0cd864f0ca21b5c62ac1e5184f15ac2e94123984e048a615c013014a3fec33e46e58eae1b92091c5fb0bde04cc0978c2b18aa03b40318121024605fc1594c8b8ca219546458cc91fbf023c8014c27a10e07e431b865f026604bc6138c511fbe422a84bc0ed212542560318122a127018c0c08120a1230fc467647138f1a1c4a847c1c3038e42260d282489fbf03b47ef5087a11230248438c05211b0564634508b86860b2238fc7070e3d42268438caf0c6e0b14844829f025e312a844c04b0bf617bc7bd82baa02f405c052508782663082842c04d047e06940e050838d4e02927a8c0a508523d44352508199920b3c671507f811e2baa83ec02b02a541ee31b82c4a0f3018c0bf811ea0ef038c08b504989ca10cc27f84c6a07b13fc5d65031810e08220fecc7d03fa1b743cb4c7d8c0e40c260cc08d0ca619548244aeb8ca2195483b4a9381ba054a4aac7b30dfb1e9437e49119222194447b8c07026604bc6028c1892232a4c575865f18de25545e981f918e231a414e82a118e60d0c621812f1221255663e8c1b00c2011403c80ad12a9403639987070d45244632786510caa24424a5c3510745245602881048d071a0c399491192962444180891498fb4034549864f0ca219545088a81144a23dc6388301059231cc14f8c43025a190463e500d95262bac3288c7111ee4034633865f18de07d4634829d068540366388101201a40f283bc1ab04ba089282fc8f70206291a82ec63b20b3196c3c887a50f451b763c086dca09300640a94ff5815602dc8144adb80c603b40914a939fea2a4c56d82fd207b197c1a1463d8c0e10c424984e70c791a26344873c9feb19547fa865114213fd63288ff513fd40c630a863aa04f1ecc3a8c7a50ea13fd67fa864520623e7481387b2a063194c3288a612057141452a50278f4a1bf44a9500d983604a40998c4317a6011c83c4ff58ca2193c54047938f2a1e4a7e8c6ad01492cfe6398c0718ad2c663a387610f711cde3d2873695d719444b64aa3844a332a549c3370ca219545518a9316312b6e328865515d62a8e327865115460bfc1828b3e9547193c3288adb06022a8a549c30315253f267e9830304e919be30f85030cdd3eee04686510caa3eea7dec17b06693eee1118221005602f47d94c0782f23f42602c08d12af194c32a8956978b02343298655006e30b44abc0ef02a5254e13d830505a91ebe3d887af1f51146e0558fbc80fb011c03e426d8a362f4a0e5c26d0c9e099c32a81cb0cbe3eea136c26703963fa432f86530c9e194432a80bf02c605ec0bf81830ba640541a3903d0b160cb4146895719f634244a9841104d209b462a8c7113b311ac071905a92af194c32789d913a627442828d0892a309441298ca691a7107428e45e780b6336c668903102ea40320e5c1cb04ce237c4a688d30bce254414e8c4b18d225545ed812f12ad2556022807c92a3072c4a688d304ce237c83b8fe9202a194c32786510caa0cb419a8337017e060c2e9857f1896329c82c8cc500b6094480f88e18822103c82e45e784ce193c32a88e100ca0a747e3833503d602c400d809d0bcd238682f8c6891bf193c32a817f053e0cd2469c2670c9e19540bd8ff5066a00ac00c829d00fa2f6c0e081fb19051c7606c871c8fc302ac0588fc88bcf179c6028157180d179e0ae81591835072e0e5907b04ce3fa432e85e70bf201f400c8045008e01247fa8fdf08be034c3f088df202a07d446948df983e04a462348d39fd2)) (q (ReplayFast.packedGroup 6 0x329c2998cbf0d070b3c2958ae6806702f432886f10162016432a80330d0603343588cf7067226640ca819b0e051ac634186f10d611c0e1128cda8d072a4c05f80bd0c9e19442e9856b060e058c05880590ca619543818683019a2a8c5998225005e06541f886d9011231e2599d01518da066c36c4aa38ca619442078411205d1a0e06680850e0600cc549816300b22a8c34180a50672422a551c0bf017a193c32885d3016219542078411153a0ce44cc81950336089483a4a9d8afa33a2381c1f9019a1a0c2058cf08d070c1c63780851526058c02c8683017e194432780bd0ba615f4674870319e100ce54980bf017a193c32885d30ad61ab40bf86f10066058c02c8b3f1546345c04280cd153a3fe436c4a9d8ca6194420784111a1e3df46864a938d5a05fc549825b04a6338a549c6ad02fe32cc12a8caa932b40cc69c485b82b2303a381c52b076e108a149c293051e3d3a356c033060e310c3788c65016202fc32986510caa02f43568c4d044a00bc1f88c5d0982312c0d28c4703ee197463085330a56265236ccfdd03bd1ab601986f118ca421c625885b060e310c0428163017e02f402c864f0ca2095c2e9856b0e06077c36c87570d5a02940688c608de300cc0c08c4b0de21c0e0fc8c508de300cc0c0818318ae1bc419c8c508de300cc0c08c4b10b6060c62b825b017e02f402c864f0ca21c0c378485b817a02c43288655032a066c1128c4c8e07016401981810306315c1838c4318960334381825b0da21e74375827520051c0e042825b02c602fc05e80b10ca6194432a885b0db21b543ab878d0d5a1c0c0528309059e3134112802f07e231742038c6083c724fc0f14a8d8452303c7f98c909333094c05f80bd0c9e19442e9856b03be24fe7bb827490970294354878d0daa1bc661381de8ddf1e94364c7850bc51ac60fc8cf684df194c3278655151a0bfc1818b0c83c3194c3278655153a2ccc1828ae4839f141457140338066060c42581cf017e02f432786510ba6331432e857d0b2a32fc2998cb90a5611ac1db8b52839f060c09780cd060e058c05f80b100b2194c32881e104de1ac436486cb0f1a1dfc33f86930d661b5435586ef0de201bc0fc81d3039e31bc67b808501c60294009840f06924242378c12f019a058c02c8003000a046437881f903a633dc052846b0816103c82a8cec8de304bc06680bf017a02dc02c8077075a1bc46458cf704ae40fc235856b075233a2378c0cd15251ac60c1812f019a058c0c986f10d621e743758999127e2a4e12982749333060c0fc893f99ee14ac67846f182c6033409781930c9e060c18380590ca61bc40fc8c6f19ee038c08c84ff127d1bc60b180cd025e064c1378183060e0164604808501c62a4c08c86ed0de226643c6875719ee1a4c356825300ee029420f8d409813319c63f89990232037406f8915183509be32a812f019a0c1c0b180bd0162016432881f707461a3c349879d0f1a1ac436486ed03262a4c637825304de089c114822118d92a4e0c1816301c6055c0ac8119133233dc60b8c4104a609bc11387e09333194c32784ff0a0626621d1c05903ee00e40374033874600cc0f043a380660c1c425812f019a058c02c8c69196641dc1d186b31812055c3c68c210e061f845498ca704b20b3c1844033860e212c09780cd006631a465983a31812055c61087e115260c1c6348cb3194e0b3c32f8655068628125e2c0bf017a193c32885930ba52a4e1138059047e32ac641825503f600e4137806f1297419437643a3860e4232019c307052231cc0428aa3019a043c0b180ab016201644a58d13074600cc01a803b181e342c04e822707e6400c68781f904a6101c7e7484b825e0334087830702c601643278655066e212c146832d15260a44639808512962a8c68983a3006a00ec6078d0b07e6400c68781f904a6101c7e5807687470c1c63980e3010a043c0c2812f019a02fc05b80b100b21974329864f0ca201c4347879d0cf2004c1a483f10a2e343c29b834d069e342c68683c507452a8e05e80b10ca219540ca819b1545252e68983ad017e02dc1db83bd1a1a252c6854a93866e1954327884b051a0cb40978cb305fe0c0c489484b825e0334183816300b20784634808520ee1ac435a879d0efe1a3c355884b014a2a4c641803900de07ec6554a93819a02ac0588059152601bc019803518120274655823f12a12a4e1348caa90972384662818319660ce465546d7825e03340fc82530d6d0786097816300b2212c83b86b10d6a1e743bf868f0dae07840fc81f7017e02f432786511916066c12b8c5483c304bc06680bf017a0164327865100de001c61381e0909704bc066830702c6212c35b889984a631ba425c30703f231ba183c0bd0162194c328865502fa212c1838c2d19890c1e7f6817d017e02f4327865120fe2f1444c8307081610442e9858b1a51226632e8087011241d4235853319b214ac44c4307978a41fc7f6817d02f6058c02c903b199603341838a9301490c1e83f80bf017a197432786510caa174c2c5853319b23344295846b17260c1c57f4a939fda32d4549503b9fda04bc0668bc5196a3fb40bd8163017e02f405b80b100b2194c328865502a600ac01680dd07e2045c35a877f0d561c6c052825903da343c2b5858b2076343284ec25904a2338a49fc503127d) (ReplayFast.packedGroup 6 0x238409e46b785221ada5e1cbc31a4a101c6944bc3881a102469a4bc184aa096c6554aff8c9e1944130857d0ba524fe02c86510caa32e46688ce9011e098411281f9032a077a470c6530c9e00cc25fc41d0a4112ee02c80a50d4a1e743958307876e1092149cff307e1083601a8094828301647e981f919d904f63298651060e04f40488f7d082e0fc4698834906a6348c01d83b31a82021402c80d108120504127826504ce33dc6628d1703f205bc57941418812034432786510ba615ac2128f530d6904f61838d390976130c5e1813f010a01643228d4101a2101c09e824f04ca099c1308cf7198a345c66d81f9033605bc05286a70d521e7c3c686e10daa3f341068fd3045a169c149413d860e34e46a08407028204f466d8165097d212e0fc8702897f193c32885d30ad60c1c69c80330caa238468b8335097e212c1cfc40700b20d3c1cf48e18c9e19442e9856b080e0344042805904b2029435386a90f3e1e3435f86e10e320f7c35a884b8afa34c235ac059073f0edc1ce413d8ca20c1c6a080d1010a016432a808f15d608841128cc5044e069465181f719ee094c09e8fcc82830c1c69c8d41016a106c698834f076e0e7c68b814119b61ad47f390188e0724fc7e946b5876e0c1c69c80d1010a016435a825119ed1ad620384b8897f0a3469c840701a2021402c87190e361e343bf86a90d6a029412b8cc50556238461641418066193c32a8335051a3504068808500b219445758225198a06540d28ca303ee00e4039868f0f3a19e400981411fb90e7e183841b1a620edc05a840701a2021402c816f073e336c12c84b9814a3e9c352439f80b2194432a8aeb044a33140d2825b188e328a183c30704ce093c06080b30982194c328839f1842343c68983f10692342a1cfc30704ca093c06080b3097212fc2608171027e021402c86530ca20e7c3818f7d07e20d241a9884b197e33c46948d1f03f2033c208803b07662bce62180a4909705c4042805901a2102c68580a51a361a941de8fa68e0701643228bc11a6a33b465d80d10816066c0fc80a50db21a9435386a90f3a1e7c3c686eb0dc21b54138820d03ba16ec29f8292873f0c1c13084c102e232d2183c307027e00cc32e86530c9e19441cf87030ba6212c0488f7d07e200bc011801d06a6030c20180990a6616342ca81c51fda2bcc1db83b31a3d2bce327865515f21404579484b8c9e194438185d3060e0e7c26081711a1e33fc61680e30066193c32a8335051a33b42bf82511976066c7f74703827e0c1c260865d0caa106c20b8d2519fe30b4607846b0a0214cc57f439f898205c404286530c9e19441cf85d30e0602447a883f119b241d41a48d0b199215fc4a847039a1e34d466a80d10816023c5758cbb19da07e4839439f810a194432a80b5080a105c6878d3519aa034457582251976069464c81f720e633b2183c30705fa00cc32e86530c9e1944425820304b20e7c0488f7d082e0fc42e9802f004600741a483530186100c06280990afe16340e2902f192e316c674812f0e050e7e4258259060e13040b8813f010a01643278651185a34d4068840b014a1a9435386a90f3a1e7c3c6872b0dc21c6436a8ffd0ba615ac1cf8d25152632ec148819b03c93ff669a840b016a02ec7fe50038122105c01183f09827304c12486b184561ac2183c06305fa05c409f80850066016432e86530c9e1944425820304b2400c0488f7d082e0fc406185d3005e00741a48353018a100c04c857f0b1a07148178d29197233a420581f9060d40be0b8808500b210446858c9d197e33c40fb8306a00713040b8808500b2193c3288d3501a2102c05286a50d521e743c6872b0e32400c2e9856b073e15f4692439f8816034402c83b7085213fc1cf5003810a130469a80d102e2016420580a50d521e3438c86a70f3e1b8403180b51ffb02bc20d8d25076e400c7fe8208a00701640ca801103360e748208cba9ffb19741138ff9013a013c1fc4ff98cba0ffa425c4c102e202144258f51196b32d483a484b8ca2195469a8cd50816023c575822518aa06540d2884a9fe7008c0614fed9842325c67481cb8452072a7f3c8df1a113f766a08085080e3f7466d825720e13f766a08407010a41cc67b4cff9a1e099c67f4f779fce029267fc8df19fd3d4632a808f0ca20984112802f0ca6105c1f8484b80b2193c3288d251a6a32ec64c841b01a2102c12d81f7109532d620884c1010a194c328865518aa024420b83f1005e0d2465a8d0b19b209841124d0b810a03441db8ffc996b194432a824f04aa08946644c5580b2194432a8cd51a6a03340478aeb04c208941db8cbb034a096c64c8c47814a07dc01c8c438d5241940394c41a0fe3362357c6af014930b663284c118b9308632986511a1a345c7be84c11a1d306e02c812f0231303e329864f0caa2c3458084c1181311ac62e4b3f851a07aa599c52b1ea12b26832872e9527193c328907c87bf0964167800f0022050c1ef820c939311ac82d48e1825e41da381c059007207ec03786930f1a1bb4138909b0452332a019cac900651bc635280a48d630ce416789c88d5b427412a8cca860f02947e686a50f3a1bac84d8ccb04523242019c30702c602f405880590cbe197432886550de21ab40bf8a93006631a46598cc511c20214066834319560ce480f82270442))) (q (q (ReplayFast.packedGroup 6 0xb3c4318143001a03841048227045608a461d8c15193a050402880af0139049602c80a50d521e3436a86a50f3a1bac0fc8fc8823705bc68940eb81d6048c074813d0ca6195465f811b1a2503ae09180e90ca2195465f8cd91a26096c0478261044a08840b78195044e03aa091ccf101d303a420488e11329046e0fc8c0a81d7021402c80a50d521e3436a813d03f23f3c0ee828d04dd03a608d80330c9e19540748267066a03ac0a0829d19f503ae075812303c625441298aff1971048e019864f0caa099c19a828d010a016420e841b197234c40fc825302e241cc052902119a103ae674841b15fe2a4c0f18693199103a608d813d010a016409280e920fe0504356841d082e106c6518d251a1a0f7c66840e98236049401986530c9e09dc7a9811b024a09dc04280590c9e19440748d0d19662bfc0fc82531996066c61685d3016602b47e6822704562a32074c11b024a04f404280590ca6191432786510caa095405286a50d4e1e743cf868f0d7e1b8410382cf16122c340918143077a003407580e9041208b411483e5160e14fc30e85710ede1dc43d887a50ec61e142ad85e3160a2eec2b38bbe87cb15f46168cb8840f021402c811b024a095405286a90f1a1b5413b83e519a2081c033857d075a0ef41d2835119990f96327865104c22bfc2e9856b127d09de09e808500b2194432a80b50182107420d8ca31972343412d81f9014a1a94354879d0f1a1bac36a8fcd04ea089c1378221051a3f4c6684125827a021402c86530c8a193c328865519c633a45de816f1efa106c57f8ced152633248408cab1782066c5848b0d185a02942d38b070d4e18743cf85710d7e1dc40a187a501d603a4364411b82360edc09e86530c8a193c328812505fa099c2e985950b1a164c5af8b5b16ba182419741258236050401986530c9e3d4c09241418c9e1944368412582360edc042803300b2193c3288141213a029435286a70d521e743cf878d0d1e1afc38c86d504ee048c1678cb303f233fc7e9807300ee15ac14680090ba60e6c05c8115024a315a091c13d010a0164329865515e2050c002807300e2167c0918b0a84ef021402c909d014a1a9c3cf86bf040604f401986530caa4204430814301ba038c7f64141828209dc5e08253196509de0a0811b076e021402c864f0ca202941038f5104c2309c35a4207810a016405286a90f1a1b54353879f0d7e1a943ce86eb0d1e04f46538ccb03f201cc00280070286077417f82748283338c6648f5118a9046e0a080c10066193c32a841d0236328c64b90188237105c20e814120fe03041db813d00660164329864f0ca2195413b8331066a0cdc146829d0556179c08d82510d722e241038afc82370edc0428059014a1aa43c687190d66046c35c8d0907ca302235cccf708d631422f3c38f19b63354626834f0bce11ac35c871f073509de1db808500b2308c20b814120fe04f404280591996332466a825519690506060803300b2193c32a841d028202840b88ca3198a33dc198833503f20cdc14682770e06336a13bc0c1016a194432a822504420654113900882831074060808500660164327865515e60cd41468141198a33dc0fc8253014a40847f3414184ee080c0a089510d27095c655414184ee00cc32780c10caa2bcc19a828d06620cdc20b83b7010a016405286a90f1a1c6436a869307ca050465d43e5810a016405286a90f1a1c64353879f0e4a1a943ce872b076e04f41a7839f07ca15ac7bc82050852148c68f469381820164676834f0736337c23588df18a109de32a80c10066193c5798331066e105c05a83b7010a01643288c91044a088401581a5044e3f9c38a8253190600e40fd80730d261e3437682768e2b030405d803300b232ac6768c8b069e00e40fb80730d1e1e7438a839b08d63fb60908c509fcf194406080b50caa00cc3278331066e32441108227082e016405286a90f1a1c6436a8fe71ef23f3c2b581f9073e32ea7f3c0330c9e030432a8335051a02d46558c8b03ee40d2648c0591992329c12981f92131302e167897695e7105c06080b5076e021402c86510caa3f9c6058225034a31546598ce31922094c0fc803915e5315609e808500b22f0462a8cb5814a0d3c65a4fe7876e021402c8c23a13a12e2605c0af010a01646648ccb194e09540fc80a50d4a1e7434786eb00e609c401a8037044e302c8098c229fbb106c6944fa7883a350265accb50d4d3d4e2908ca29a47022c04883fe99f7106c67d411b8736003c1a7811b18b9347e329864f0caa2c34581850315f90f7e05286a70f3e1afc370872507bd328e0b781711a2d1ad6354878d0e321a9c3cf86bf073e1ad46518d0e87bf0f7c1f04d1b8e5610a2685c79f0e49265632986510816101c4ca4cff80b20294352879d0d1e01cc00386d8996b1e7c39283e0994705bc09e8085001e0d3c0a182cf18a92a7605290230231078e01980590c9e194432a826706620cd42e98337051a15ac2be8a9d197207e40f14c9785560cd24abc6530ca20fc604883f08da309944ab411f8122194c328841507e20d4c1a4802d00460964042803300b232fc6788d1f033607e401d83b300e61a3c3ce86790da2004c7e980e3051a047c6304c47877a108a549c2651525310e8338192985b01642b586d903f22a72610c40919b1303e0ac8c0a827b) (ReplayFast.packedGroup 6 0x301c0198be301a62f3c02d8173067230145e580df02523f640be8c03081e029435286a90f3a1e3436386b30326045c08c828d09fe07820f1c07917d5073e03c8bf482ab01f460385fb0bde0aec32f8343057d01e660c806100f202ac7ec414181be04a408b412380662f9a08dc52d084503ae02d805d189501f609180eb20fe31cc0b48c6d04b231bc069833904ca00cc5e9807d18de078c63b805f04ca41fc636901518ce08a42bf8f7881d703ac687812320fe405408d816519c6034c83f811f03c6343402f80a50d4e1e7c392834f0282107468b84c107c103ae32f8343024641fc0758ced19aa0ce41678155039d08b60d181c6828702ac057852081d7048c32f8343045a41fc032865d028202bc20e8143008603aa116d07f02aa09ba075c0eb00f5078e20d8a9282df023c7a64123824600cc1168bd28247048c68781e302dd09de13085d2840f0184023807a83c710740198beb00c2193c3289039017a02ac2e9839f10b505be68b84c10cba194c68985330a56296a091c1e30caa0984328808f044a06941108227178205bc0428207197633b464c805d03ea0ce406981231f9d081e32881e3011e098432a8225034a0654010801b0c9e081c05580bf0ba609dc183803317b6034c835805d0672266213bc021003600cc1838be2840f197c328808f04c219541108225034a0934010801b044e2f040b780850066048c103841d0186036413b8be2840f197c1a18bc102de02141038ff704ef00cc5ed80d320d6017419c8fce840f1974329864f0caa33dc260853319e214ac5988b0306022e8a0f1c1e3040e00cc5fa86510c9e02fc05e85d3015602dc32f8343073e0aaa103c6510c9e078c05f80bd0ba602ac05b865f0bf617bc1a1827703020aec7fc8207059e0e7c019865517b62f8c5e7833905222a121cfc043060f165403d41cf8ca61954572864f15de073c69c42ab99aa33b432f865518250a3e35580a484ef197c1a1826f0412050e32f86550492303c1678c0d028613043588c168287194c32a814284df00cc329865517be2f8c13682cf0285078e0f1822d9ff2082602180611fed078e0198bdf059e194c32784bf03c5081e05580b700663f8c5ef41e38cba14cc01986530caa09b46018bf90a562c0a075c3d507f1037680b8094814700cc06a8bf88103012404040a181860094090409f8a56109a019c20901ba09bc10480eb013e028406e80a30066016432786510caa31a463781f903c6023c7f4825f044a089c1988335032a402a0f1c0a301d6027c05080dd0066193c32a81e318d903ae0198fd9006603741168209040e028c6348c6f04a603aa103c0331fb20374103826f806608b6327865504c60cd414e80a318e1081e0668033040e3f64051889918d1081e10480a318de31e46348207080e31ea103c1f9014631e404480dd006601643278655014a41cc3548c6d0f1a099c36a90510669055620e8140823710142068a931a19037605180dd041231ca06ec0dd0236049620b81408237194c06e80a30066193c09290010235049606e8bc101d719443298f7d014600cc02c84171ea2255c01683531f6631d46378c7718d2405401d83b3019e07e4039868f0f3a1a94052840918f50376051803301ba03ac10380dd01d608245e080a30066194c3278c7918d214840518c7715fe31b40cd89110b4a169c0448c6f03f2033c5dc80590ca619143278655023631fc55186d9014a0494354878d0daa3f347e982050c4a0a3c58684bd096e3d3a075c0331fb203740518c79014631bc01986530c9e1484051840d01120954067805902360294352879d0e560c1c63d40dd814600cc02c86530ca2195405a80bb0182101420e841b019a046c1168c0702aa00ac06e80ef044a047c0758ce91a4a316c61880890256029435286a90f3a1e3434786b320a6045c59f8cb881d7195406080b50ca600cc1168155005602ec81680ea823f42743568cc881d719540608651016a194c019822d02aa00ac11280ef01ba301c051841d0236033420280591782047c04380a50d4a1e74347827701d633b465d8c5d04de30ca13bc0cd197e318461d8cf104df04ac82940eb880a2f04051841d02360334075422d8146107408d80cd083610146378c7918f631dc12a80ea841300cc7ec411f880a030405a805900d2047c6538c4d01120a44052902320d9081e5498fd918ed04f67ff868e823f028c01986530ca2195463c8cd5206e055208dc17302ee31946038c7e81d7022425d40e980b20224342839e8147033407480eb023e046c3288405014604f404286530caa33c40a08cbf03f21a044bb8205132d046e08d8cf082870ce4572411f828603ac07480330ca61944689811f1a523df469a840f2095047e0758405028203a420684111a6a047c6a041e184de07820a1c0eb0246308483a840f11c2336a091c4051ea22bfc5e1411b99b2097c08d40eb81d6048c07480330c9e1954133833502860944103828d010a32fc155814118c23f747d380e302da2722103c12302860944019864f01d619540f1c267066a0a34198833700b2212a0a1c0eb04ce048c074811b8066193c32a8335051a0cc419b80590ca233640478aeb1fd2089465f8227032a07e4129900881d703a408d808500b2048c075907f0d5a0294353879f0dc21afc6208d1301d204f404286530caa)) (q (ReplayFast.packedGroup 6 0x316e81384c698af0afc3214c5589820f82628c3c1077a39ba626c0510211312e5648424988f023c12f80c2988319f43484a9d80b62a7261dc19b206130ce2b381c698630be4606c0990491082e12881990452082a3aec17901ea049a3adc41318191766275852f0eb61d7439b8793089a176431c4c2d86160a04175434185fa0d02613c53b0ab1308e3888762984314ec8264c1b8e721ed260cc4f70ccd305e27b845a821b03bc0a64107821a00640834c1588721be2609c43908b51aae13086aa981f128c6014c0d86b20e92605c55718131d2c3bd4c058e661b52601c4f3087211725adc5b916b52ffe39b87650aae177c22544cd8a0a13325fcc43908bd2fd618082d697e719443334beb89ea18541f68beb09b12fbe21c838708bd2fae27e866a97cf1ce42254be38d921ca42d64bdf870e15a25edc21905e11bfe39c86fe97af13d41f684d897a7185431c878f179f3cfc3354bcb8a0213225e1c7330f3218e25e0c73908992efe30a8638977b10e426c4bbb85ee199a265c4e709952ee62e680c285b70b6c3334ba38e521b225c4c21905d52d7e0d2821e96b702240438b06967f1e4c3bd4b31a0b218e2586c6b30ea62c2e3c98638960f14f42d644cb8862132a582c01903812c0e33283f895ff13d426f43c586a20f147b646b98ae61c9435c4afd87e20d4c7ac4af380a2071a09ec39d027a01ca577c60f038d2bae09e80708a1f0234287850b01862b9600f814e954705e407a814c89ab13543544a9380923d5208bc1730522045a07ec14d02a203f426c4587808e0f5c03d458382fe0482137c54d04dd0d7601680f101e6047c2c185870c050a962a7860285370a6c152835b86ba0d6c3014a8d89f20fe2542c04b1ef527261e6807a9333102c378499780c605fc0614995878201c434c8707085125de18780c291c3060c470495386960e6a4a8c5c3018524fe1ab838c9223106408f48e184ce3d8a46fc419075122662a185b690c30d4442dc4191ed9212e01781c68f6315f408f47ad8486199a3d5c6fb0f411ea61a88f6c8f4f183433345e38e02178a3d2c28902091e8e133832a8f3f13ec333479da0ca01ca3cac0471eb51e361a883c707191e2e33a826706651e262b3838c8f0b05fc831435786ae0d54301478382e21bc23c0c0451eb51c160768ff502411b8e076812085730eb425842b1856217d415c43098dc61c1418440dd8106037236cc05d0db11a36323868c81d31034074467b80be19ea3bfc167201d1df60688c468eef102c7fd477584aa426a3b9c647209d0cbe323832e8283059c0a0430780c20c1a3b7c16718351b5e0b386d6841b020c10646d384ae1b4a3b4c64d12a509b6019826c8ecf191c7a047618c8e3e723afc6551f0501ce02c807280df0164037407580b201d2038c05900e101de02c80768b5f19242d745ad8c9216b22d5c6490b5516a632485a8899b192c26644c98c961322262c64b09891576304855c8abf18242af41dd80ba077204ac0830129082e043820a873b017c1ce43e381120f8a1cdc05f07350e8602f83a083cb01740f241df80ba077a08cc05b0231045e02d811687c302241f0444f8c16113a226c60b089918ee303863a8cd7191c33542d38c9a0b4a265c64b0995131e32584c685b3193416c42d78c9a0b5a16ac64d05a918fe303863e8897182c225466d8c8e19b22b0c6090ac1155e30485568ab318242ac475780c640a23a7c7950e9d1d563ca87728e871e543a1474b8f2a1d9a368c7a50da11b9e3d286e68d831e9436040138f1a004a391c78d0e951b363c686cc8de31e7437846798f3a19e2386c79d0e451c2e386870a8e031c3438046e98e1a1ba235ec70d0d791d363b0875e8e8f1d843aa473d8ec21d1a399c7610e791b163b086c48e531e043be47258f021dd2390c7810e411c663c087688cff1ec433f47158f621dda388c7b10edd1c1e38387328d9f1d5c36747038efe1d32365c77f0d9519f63cf867c8dc31e7c388465b8f5a196a36ac7ab0cb51b463d1865a8d931ea432d46bf8f4e196a2f1c78b0bc51ae63c485e28cff1e0c2f140138cfe004a33ec67d002519e633c80128d6b097c2e0831104491ace32590488cdf191c33746b1811e3e42356c08f1f1d1aae0478f8483d701940f541ef80ca07ba0f6c06503d907c603281f0844b023c112421d811e087210fc08f043d088604782208447023c11142ed8caa0bb233bc64f0ced1176308845c89b7194c26d45b78ca216da26ec65309b9137e32984de89b3194c26c43a580ce0e92093c063024d01fe030807e813b022c04e412180c604822b4c60f0ad11186308846088b7184422d445f8c22117a03dc06100f5190e306864285e7195417942ef8caa0bba175c65505d51aa60468f3a829f02340a7414d811a05320a9c08d02a5138632984e0874f019c1d343a980ce0ea2353c03320c11a961ac8f6683e701940f946938066300a342c03317fd1a060198bf88bcf00cc5fa45a780662fca2adc03317dd12ee0198be2896f00cc5ef440580662f6a1f2c03317ad0f7e0198bce875700cc5e9439f80662faa155c0631fe109be2a5803083c7033c82941e185f209120e7c33904e505563958426823f019c1d540a5883a146203ec7070e5101e6052812300f201f2052c07d0066078c03e8033039e055483f811f0cbe0d0c03e80790112) (ReplayFast.packedGroup 6 0xbd41a1485590b21f0a3fdc8550ff522ce2cf8593116522de033806300c239940978d9a9167019c78988b3116b1f643e583990f991fae3e087f3022a1faa442c1f903ee3aa2426c84d03ae2212459c06300c222c6733812f1b3d22b603380611b3607dc75948a9802a229e01081c6914316640e3489f87ae01fa44dc6950e360edc1cd800900e11b6612986d88cf719ec0ef48958bfa18040da4891844a087c140888f85ee0bb2446c1790241222e1a583b107351e76211879d0e5d21a60218868910f01247eb4873815e02b433a85d290e306bc0f5486f86c2180a435c01b020921a606c807a90cb1b2439485a890c72bf47af485f85ea30b242ec8f30206290a42cc103102d215641781b90fc9028603180a090a71e443b2855690a3195417a8666909f01147e04849894a1be2410c36b100f14f42ab48038c620c5c33b480186d62ffa223c5df088e157a355c6ab11311fe61f684008fdb302c2d447e98ec61c542d447df8b7a06e4135823a8fab00d406e4597997608c6118859710e2181c424880119a21c04432885f0faa1e4436886470c9221cc2e0886e8fab13ac272885d1036218a3d5c56707f9165e11888011092165c00b80270f56164c435859910d207143f681b903ae3a721fdc4ef0206336a118c7010462024404584fb07fd08c611883fb112223042758803100e332405980b10122022c00b808f004e02341ff84f5116604fc3f488cf1132170446481c5066a07ac3fc81b910421f7a3e8c2331bbd1f3e0dc856087f70fec44d818d0f9d0fee05a80b107f6146440385971992023442787d1022a392c09f818d11511f463e884ff0fa9213e0468e93109e04fc3e8484f822a39aa3d5c0b3004e07aa1fdc59710361eac32184f50122022c42783d107f5213e048808b0052005c2cc838d08011ffe14586028f5702d40588091011a17cc314851f09c108c63d5823110aa1c0627c8d22846333242cb87ff0f56213c40d8231190622a2118c6070166022c0478027011a13a409f827b0c9a3a146e68e4b0462196c38082d5052207ac740484f9a461ffc3d584f909c609ec30d86070c9a0244047888b09ea22a4218813f0fd222f444c85b7116e14e42de8f4e8fd309ec2dd87e8904b1ccc22547ab8ffe181c32684ed104a1eac651884f0f42206c37b8853027e1acc42847ab904a13b43ff86070c9a165c42c85bd0da21e443d58f3908fe221a3d5c5970ffe209430384ed0c9a21642de86d10f22196c380827b10361eac16a813f1e7211fc44a47ab9036165c3ff88250f56223409f888e911b206c2cb87ff104a1eac446888f8b8222d2446c30505fa206c2cb87ff104a1eac27686070c9a21642de87a10dee148c05a80b10122023c35988a70a3219dc2f885b68f57181c276864d10b216f43d086f704f6186c3d5881b111a22c465c86b31141223632685bd0f421c5410288898a7a16aa3d5c64d0b7a1e84048808d111e081429e87ab0cfe04fc2168aff1111216630d84ed0c0e1934048808b011e023442c86d10f2218e423f888d1142226444f488d840a3a140ac8dde90b30244045808f0b76216444c888f09f60e1c20048598a4602d4058808d111a231440d85c1115a1474466813f0a023a4a412c4ed0ffe181c326848b10b2322c30d86390f221e3c3688f3f0b7616f446285c1119a20943364c8b891613b43038ca30da21e4431c861910a1216624584ed0122023c44c86070c9a322c65188590f421b4410287150f2218e42eb85aa9917024404788990c0e193479c879119161b42671ce0102b236ea66fc08b002e023c01381c704953366250845a99770be465d485f9e7211fc42f4cd18122023c2dd85bd10de22644344ccb89e2199a641c4f71a45215e0ac8db89073181c182832e904b215c18288cc904320841178ccb1cf520866e28dcb0522373a40ac60f0ccd165e2cb82c48fd308143d547df9d4a39441488e9a8f8b10c422645978166009c0f58cc90fbe201c00b80a71eb61f1440d880b0fd2209409f8597022a20822cbc08d1c9235940eb806d1072165c40a481b812202342798cd08fbf206c3ef880690371f14081881a8fbf206c4058025002e041466487df0f8a02344128821027e04546f947df804a005c08280b30162024404684f509ba137c27e842d19b2142c19a8cdf0fbe0c146414cdf99aa208266cccd90faa335444d4cdb885e11ec2264cd9831a1f1266ac4ef0c4e045423d810308e23e642264cd18872137a666c017004e0702665ce770522391a664c0b1004a049a635c5790c051eae326808f011a0b6463587aa998b1b2438c8556997f1ca42d548b5916a0c144294ba3974616aa65dc08b011e092265cc13f116132ce32686d099171ffc2dd883c9907022c0468c83191532ae30d8caa8d0f1a1c3da42978d160a5a655c2970c721a2e345879a9947024404785bb0b7a328c42c4ca78a02131a651c89910ad3276344844c97832f0435f4c99980a112a64bc665068d324630386390f221d9436885db0ab1322e701815d1b9d320e0ab81591b7931fe12e81ab03d931ee2eb85df08dd31de0d881b30c0531d604382511fa131ce0d181ec8cf301740cb867898e3022420786f098df033c0688eac98d305ec173814c98cf3c341de8f1a98cb106c1d447af8f5e1e3a630cf490c75317662380c3011a3dd2575caeb0735)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc03280630ada19046fd8e1b187230d40ba80dd1b820fcc71f834f1c46022412981f9019e015c037904700d6411408883a1001a076c82d40dd9c46031c01a80651c36015c00a802103f2094c1cb80dd1c22089c2b381c48adb01846af4427833e0edc0728411118e01842b680631a9a05d402b80d5084e1cac63886f11aba020c1f98d44918f14ac072419f81ca019c0cf8e3b0a56019c0308d5b119a018c6fc81750816034402b88c702a9233603280671c32094c71048c780ce020c0448dbf07e638e20cfc19f0db123166aa8e2b076e38b2454c6d91152067c71648a99152018436c83b7033e3552454c6d900ce067c715487d90fa366c1df8f0690fb0ee41d88d988fe70e6477147d78c3218e2037c0cf03f2094c3788a9d0d1e001403746d990ea019c36c87d71c7a0f0471d47d787720edc72046d980ce018436c8d5a8f8b11ac3f947bf876e3c6a3d7c3c11e25176669383bd1a3115be0fc8cc888d31ebc63e44379aea10d617b814c872f094c0cb823301ba02541cb869f20de077a15cc023002a1844307838c82ab1bc40aa41cb839612da0f2c4e70f89039643a80e4833f116446640e581ca019c0308d5b1c760f041de80d10fde0eb403080671ab6018c6fc8e3d025e38ac32080651c321f6c25787bb00ae0e1c3e687d70c3218e43c8878f0eca1d0463d846f0aba10d421b8039032e31041d1419d83f21fd2072c0e507720edc15c80631c8638b47208641019a22cc61a8c3900ca386c71680631bf6015c3e687bb0fb60e64234846d072a18e43c7819d03ca096c7188767115103960308d63057201840328d5100c635346aa805702ce21f46b08d5f0fde10241d780d50c8203941cc846908da067c2b681e5010602246a283f31ab915b603080651aa2094c6a941e582ce0a3c7e886cb1fca07920cfc0611ac235543208bc900ca35445e38197033e06746a787630f1e159c2ae8639118d07960b381e5051a04541638337032506760cf819d0cfd03960308bc900ca35440318d4d178e015c3df88a30bb2096c148904720b6411400780e501ce0e842b7856d114917660308bc70bb1229631c867f0f1d21f6098884d88ce1f3236ccd61076a357a2eccd57065e19d445242b980c2148c2ec813d0db221d415c8d608db3148c57241dd8a7a16e42ac411184a6015c8418fd10db219f47f2856f0ada039407381dd0cfe04443c786390fb51766426841f10fa0ee446285d88fef14ec2ab45d990fa0ee41d985d9083e04f403280211e4e1fdc2b38af28fef1fdc76181f71dc921f609e887d083e019c79548a98cea1f722ecc41f0bb2019c71d45d9883e0ecc1dc8e370bb20e1c60588a91c21302e0328e1b03ee04f43fb88c58c7e23143cc45d987720eb41d98e3700ca386c09e87891c2207dc2ec4ae5827a21f245ccf130fe30ecc7854789804600543c445d98fee17643f848b78ace22a2456c15d02ae374220fc41f07820eb409e84b119e21f0a440c6150cd5107e09e841f10fb125423e88a2883f019c20f8061109a36ba43dc3011f51107e1d783b7076a0eb4030841f0f8e36aa3dec34f07c1107e1d6813d10f612a420f4421816e2b9220fc023002a0eb443d838d0ace0edc1da841f0842018467b8d7f110219d403280611b12065c0318d6f00ae36940b9829104b636540fa87bd1eed21ee1da80bb016e213467b8519180621d600f8015020921361d687c7896204f6030887b0f8e190409e83ad109a21d41db83af1b321164089887c90eb190403380651da622dc3e08599115222b2426c3ad00ce01840118015109a21d46cd484d875a01840118015076e0ebc42648838fd6366a09ec59f0f961f1c320801f002a044c08484a510250046008800702791f3e2de87ce90ef0be41a34875876e0ef42cc838d1e0d21366688d988fdf019c3f783b7077a38d23f7c06700c2356c1d78d588227018c0308c0a8223044c0888c2a8fd70edc1de8f068f8f1fac3e38c830fde21342cf87ca909b0054010888303ee228464547eb8f8e320c3f5859f10e91fae03180611ade3e7c3f58f9f00ca01846c480150042213445c47c780c2320c43d806500c6005401088771f3e1f1c6b78d890fd6166445cc1c71afe07d46ca47c79f3e1f1a43bc06700ca00540108877076e33c47718ce90f8121de1d6806700c236bc43b887d8b2622d243bc06100ce36bc43b839910fa164c45c487d8322164c43e47c780ce01941db8cf11dc6164c3e34cf780ce01846db83b71e5d33c60338063076e04bc7394ced885e112a674c59903ee071c76047ef8b3e1fba668c59907193326033806500c2361465cce9f03f63b2a426c58f0b3a2132651c1f503ee36524a5c94b04e121ee43d87c2910302ec05b851e90f7166443d8061002a00840e388811906322c6d981f70fc9322e03180611cae04bc6bf4c838b3e1f62440c88311022072441c06500c601846c4812f1cbd220624088288fb31f644418897092e2202441c481090a220a3ecc7d30f9611f43e647c78f821f643e34c2d9b4204c46b34c0b919e3554031806117ff04a46b348cf825e04cc6fa48cd803e005408448c98ca61e1a3accbcf0eb123163a688c189da14ba43ac8830f96064443a48b3825e04cc6fd4877912e064443b487b8c8222ca3ecc1d70fb11f263e4818b031e1f4a3e4c87b031a1f2245ec31110b3) (ReplayFast.packedGroup 6 0x42c45a48c78a7a2f8a45ac653116a199a460c615166122e682c863e916f317c65e8d1119de03945fb48b598d2179433b860d04c2174c2ca88210952224c69d48b38056052c456c2610449208629688210a523ca2454c6150c36280a44dca250b72288244bc64d0c92284202bc60b107620fc32480571661224e2958d42911b12242458a3890a7191c3248a80909b289c5128a2114522efc29e8b3f0b59208622485291c851fe623f8b308feb122c24688f88fdf20bc2dc883a8f3b03443ce450f81a2143a3f3c0d111350d7620d835c81d3034407446b78bfe1ada06ec03d01b91f762dc88208fb713d43fc47d9885e3352266c43309991f4e2728bca8eef03543bb477581a61dd2197c607065d1e2e27b8cd8884f101c213475f82fa0762358c0f5111908360c1878a82a7031c106411185ea1d7a05dc085011231e40438f5118d902de329865502a600b43288151017e0fc40bd807880cf02dc03080670b4e194c05d864f0222148434944d582fa13522d9c5b30d611f361a9845e8f8f136c3008f748f8b107413080c2878b10641e247c18bea0baa3ddc6891e791e2625085308eff0a0415946e58946190a36cc1b90fcd1b5e0dc85bd184d1b360158019038d1ade17682f305ee1ac2356c26503e119ee0d181ee8023033c008867a8d3f10740c186750a3919e64678da08bb313dc22e456d8c46186430f8bb68a1f0f0408d41c5834a0712236c43909b510de0be810c886b180c1ab85490061109e1a683e0884315f41d343a383561ab21d0ccb903f2109a1c9c393164a11e459c439388ea11fc59342b9809e02720edc47b0902121c5bf40e180fe3f04057801d1ed901ae30b853b10a618ea02bc48b08f2225a006c0e100ae01ac00683a1076e076c031839283b70ae41fb81da85730eb41d982b9086d0e86006805700c60184210806100ae018c5e680e107be01ac1d081da81c3015c035800d01c20e8a210c15d1a8d0e8e030805700c600342b684211a8d0386031810100ca00dc1db81db1cba22dc72a81f7116603341d1868f01c239821c9c15d1b8d0386803806300ca39740cb825303be0e4c0ae8dc7086a393c04280e10cf110de031806107be199a15cc06305723162210c43502ae35921cbc69f0d9a06ea0edc06303b60ecc1db8e6c822713ec22f4057801a04a40898057072e19043ed4397822611cc03583ad0f9a22d4235846d072d107e273843108950e5e31c878f1e7e19ac2e387dc872b0e1c25743919f1a12ba0ecc4d7029d074e0e08568833b184430684a8828340c43728c748227045c089413d82ba055c6e941138282044c006812b027a1f6a0a0c06b02260edc1dc83b31e4e0194772800d02020eb405d80b7028211ac2368f310c7214643cc8c030e9a1e2476181f711821fd20a0c00d022604ac3e64113801a044c035812d1099044e08980611b6606743e9811789f214da089c129001902a62f986010575015e0068101022607640308d9f00d6102400680631ace037c0328d83017202dc05480570f76059c06a819d0fa60e448128117028204646cb828d08d6368c0e9828f0d96064c19b81570666143c6b941d380c201946c181d30f810e4603080631ace059c0328d8300ae007c823825b04ae055c6cb83971b1907660ec80cf00d60edc77941d980d60edc033806503b222e476b83a3116e3ad20ecc00d00c61eec34790110d2201ac1db803700ca015c7338ed70282059c06f811907220e540ec867c83c705d4235811883b30764378419d8a46107a035c06b001a04cc06680a900ce018c00a815d02ae06747388ded1d32059c04e8227003e02dc0a682cb00c6019c73880651dc23be421081e303f21adc3478f210dbe31a461d8eec87430fdc333419d801a02dc00f806b077a0e840a7815d033a019c03085a7086e30443c3456f89ea0ffa21bc19d00d610dc05b801f029e13d403380610b4e0fcc2ec8666886f02dc00f814f09ea019c03085a7075a0fe415c86668843019c00f825304b6095c77b8c691dd10e860ab8133019a019c032806300ae22b47418e4d1d2a059c1f98e970112101c74481e304a63f2a0cec06b001a019c054806500c60054332819d0a6615b40ab8421077a0e844568e831d2a02741f9824104863a5c7438e7d0112101c726843704ae1dfa210c0671bda10d474c43a1884210d426b8f5e833b06740068067115a0674332866300d6019c03085a7001a0e842b7841f086e1fd22b7c06702ae3a620cec06b00ce019421a856d1bda377420f819d1bc915b60ae800c886b02dc054801f002a10d404e44378ade019c664842783ee3aaa20fc52b083d01ae035800d084e01840338bf10b4e3d12213c06700c205746a480b70152019c030801f002a055c21b809c8743005401087ad0381067e2fe845e80d7018403383ad0fb21f1c6d7400d80d6003443a819e872f31a46b9406f84a601ba0edc06300c235a41d78d6c833f01843f78d5e822313f405d80b700c60184011801f0ca60f7c4ab8fb308d609b4449406f84ae362a035c06f077a01ac03388751c75039614886d681bb08cc04a406f80d6003403388751c6901ae035806d076e0ecc072800d00c61f14736406b81ca00341d9806b08d61f32035c06310ea37da006c6d9003e00547df8427033e0394031800d08d637ea006c42701ca067c20888a90db2)) (q (ReplayFast.packedGroup 6 0x100a636c14f015e00b41f84b878a062e1a585c615161530e617c87a697931dec3a588069423117c448c0ef020920be303860914e9207627d838118b203bc22f41b398ba207421c84fb09b631745e483e90c22194c0488c39034a06cc5ef8f6f04060f6c2998a11112220bc633c18f144122de45b8a2098bf289c0c78a6c98bb194c27d86111775316627d8381020a117a61dc2f70422195480185cb0cee0fc4171832506be0d841a9860318ba198404c84028ff318643fc4b078b722c1a5f1c2c919192c9e31083030cd92c96016801d0211226e1b083f085af192429f86170dde226a011c02305ae2b961308ae495e7105c1f84ae5882e089401783f092ab2bcc3da40f582f203d40a745e38c8e178a450c47914a9226e3c8863a9123063c5124023882e008a410c44b08de0ebc297430788ee293a011c30705ae0fc41b0835f0046183c59288210bea19cc44748218caa2082011c21505ae0fc400e81c70045208630182e30ced19e632a83250c09008e1ed82d7061e0fc40118353005a007408583070caa0bdc10a8679049a0fd404882110132030c2998820909b28940c78a6a904321340c282fd064a080c5f188b3040620844aa8a6114d629fc540850108d1213610a82f704221954101810f02fe223c448860504f222cc4508be312aa208644d8a1f10422132450ca47144a29ac53f89ff150220841818caa8cf31e9c1fa88a104990c1e16b83070cf1283e6338da08cf32bf41f8835306c20d7c187867892ab233445bc18f14cd19e617b824d005a053c0bc80ab05ce0ba400e810b042a195420186610c0615ec3098277176e18c435a859b00f60b042548679116e063c52048b792aa063c52d88f10c7b040c31e46799432287c33c88e68d6b00740e3430785ae0fc4016814f02f202ac173801d06a60d8417b865507b608fc1fa8569060d181633b85e50ccd0c1e10185330cce181430685e50cee2c9c13b84a9060e15fc45b889314d62334533430f842a0bdc1088655082e0fc4011801d06be0d841a98a0f061e0934201866115ca0b8c35a8603181715ec13b4ae5842a223c2fa8677164a071a187c4170caa024404c83f501863dbc18785ed111d283e173834285af13d416b84db0bd617f46058a0f09ea194c1ed8c3b0406171c333823d148e28f4522853f0c462b942d785690ef60e0c3aa8a2b18230e642b84a0f85ae302c27a84db0bd630445078c3a986b14fc2d74a0f87b6194c1f484f509b610b42f585f30bfa302c5074c2b86d63e22507c2030b8e199c33b823d04820bf412f8225003630d4615856906ca0e0c2cc8a0f089631644468a4e98b33e2423a8a30941f1cec39a87290df616bc2f0853f05a6283a615c2030c1628444668a5114e211d429f85af0ef61ce46154c1185ae302c27a8c1109b531063998799177d30ee27a86530cce090427a83e707d230ea61cc225017302e40184c118bd613d41f383e9182230e45358f47048230ee5928403164e09841c6801b044930e627a8653031e3dbc5124c118bfa17cc2f5842d09ea0fa4608867704be3d1c1128241003630d6298840307a20e342cc84ae9823295453584f507d2194c3338677047a09046084c2b9f5a112a608c4750b8e29e43118c110ad20d942cc844b14fe1ccc3cc8faa9823097c112801b08060d941c6859f08962f0c53f4c0b89ea136c2f5865317752f1e1c2840292ab29b433c88f885af255416b4af38f2631f24aac4f50a65231e3a7877a9167181c3058a48903b00ac45645e38da21e4463e42d7903a04ec27a83e70ca602444598a9d15e6231c307866705f2080c5058897148229ac50f8bc714da178c53786150602255416b45e38c1619dc30986310c5e27e45348a4f04f63cd429f842f0bc5231e1ed8203142122ce10a814b05ee207445984f507d202442018829118e00c25f3c6471181204e00688129147122c23a88a297c7290c523882f8c12233240ec81d153a2f244174489891211d45164bcb835609741124bc98036006411280bd02992a7605680ab044a00ac0a6482f916613d4201881d07ce194c417860f0706199c17c8a9c978f2c945dbc6290ced2cfe077810a953b2a7459cc18f14312a760488af315462a74592c2610b1a174a54ec60b112e19dc31482610c2618bc3188225095200ac08582c100f619e447b88e511aa238c47a88ed04f614fc0eb842f0d7120be04883e715e622cc27a8403103a2a8c1f48653071a2c9417c882e916b11fc4934679891a19e2417c20307b6225c4178a43153a291a417cb270c16225c33b862904c2184c31882250fea00ac08583d107aa22d4160885d0cf223dc41788f8964f165413b481d916613d41f486530406024417b814b042a199c40e80310806231e02a824c903b0f6c2018365103920be2dc8b30903b183c3068817105e1fbc3fa883b103a14f42d6842f17ce1dea459c4f507ce0fa41f982410136026445988c69423299c44b8a9d14d5231e048865304060f6c33386050c1e20a45088a67112e231c5354a118422052406148b38482194c4598a11164925564aa866c964b2a8c0488af30cce179433b860d04c2174c2bf8595060e12a445b88938a5a224a579c25f18d205ec00f80c295cb290c5238897153b18244634a118122052c10a88170061233632488c78b72231a45ace410a563912459c2411166) (ReplayFast.packedGroup 6 0x1afc3c9883511e63cf452848cd89da29b23e0c4ed143d134662e802286470154028845e80470c8c52384d1004633243e040239a82008a3e0c32309a228fc2748a430c123422187c60d0caa0a04316860280470c8c26883db00461f04466860f10a20c3c27c858d147e292c4d68a41148a16ec51248a38b761b42187c30f1145233601187c1064613441ed8a3f1492292c52185b90a7a33ec520850111992896280860493ff13a42768b748cf319e45be48cd8b523f84440474785020bca384c5b918c2201a33cc47f16dd13262198b7280af1e443bc85a8804733ec1918a4909a228fc1ed8a410046171c5228cd90f221d447998a3c804713441918a3f1482139402b80231991015e1918a4109a228fc52585011492185427288b30c920f6c52185b90d1a233402b86d505fa080c140874709920bca302ccd51fc234c2191c4d1165a19e43028b2d0f82182c26889ff176e33ec17e8b9f06461c2451249ff99f6134459685c7191618141918b9f13fd30362de86d093ff298453989b914fe29e44ff864b0b7a33a23e0c4d106461f02412c36b0fba1dae412876a8fd310bc5c54605965a1344302867986463322302cb2d0fd20c8e26890030caa024417b8d391776172c30286790bca0c8c61d8c0c8f830bd418887c1082e173469283f09907320c31c4d459ed2201a5cfc4e709d62e7a6a0c60d177634e627180229a6b13e45dd4d318c3a19aa694c505171932260dc8f4a972711e45c94b2d89a22cb46648c889a4b00bc10f4c899912134459684ef0c160f6c5308853150229cc4dc84310b7a1e8437b902b0989347e015821e9a33122c56549d58b762752687c10311f533ee27c853299ef13e42984c8989de182c1ed88350c9213bc30584d107b6008c67b87a10dee33242778a5d14ee10c464484c499ef1f1c664c1d315e532262828a5093fb140c33549b5895e14c2432c399090621922c7c149064a136c2f9867689a313442c78c8b0b8e33241ed89ad148e29144f985bb0a7e18942d4877b0e961d544da8a430b3628ac6088a3c936b171c52286d712c113462c78cc909a2166c4da8c8b0b8e28dc52a89ff14f211dc31383990b3229fc7d587970e4a15dc0eb896c90cb219431c49b589de171c64583db136a16ec324860b0d7e1b243c987290b5214fc51a89fd19f6166453d49b59916171c4db89a5135626bc29f8399136a16644dd49b58c4a33ec432c7970e4a15c2268c58f19921342410c53b0c2e3d2a268c4d11916171c1f383e90fd2289453989b913fe29e44108bb70646047c52a859f12da07c451b826b03ae0e647654709937229cc2de81c312da06e41358c890e11208629d8625137216f453f8f4b037225b23f4c4ef0c16171c1ed87c7106a21923e3c5b90b7626d23a6c48b14d1163e27a85330b1d1cf629f8c108b1f163c27a873d0c1e21443e3473d8b1e33241ed89ad148e290c3a685bb0e791d360dc89608e7b14f43f481dc8e671d3439e87330c3e10bc28188208b1f13d42998cc909ea343c67b84ef0c1e214430583db10a634644d48a25144e16ec364872919aa163c5114d1990a6332467b84ef0c160f6c68b818f14d616ec36487291a2733542c68a689a2311e42478b529a1f332427a8cf70b3613bc30788510c16343c6898d17031e29ac51885bb1a21345e0c789b29a27214c30589bd14de2a042dd848b0d7e1e4c7d5858d14f9343e277860b145226a45128a1f0b76122c5f34c998c16326267bccc910a633dc4dc8a8114e616f4277860b0d7e1e4c27a8d0f14fe18344288a25031623da687c4ef1a1e344c2ca8a369a27182c688c48f17cd343e53c88a11f55343630688509a130f6c41a4cfb891e3ce267bc4ef09ea0f6c67d8cf710a613bc305865514ee26d451085bb05ea1e9c53a86151662124c4794cfb87b633ec6784cff831e062c4784cfb89de33de305883499e3062c4794ce98c4a182482e44d185ea1342432c64914e214fc4324cd98c2e18ea437c35f10dd074e017801d03a5335629f85a899a317ac333436185ea0a0418582ec83a70d841a981d29993008c2768b2d0046138c2998a40965b13bc011439387262cb265cc479149d32ae220814b09b5134632a83110c0a19dc26881118bea0442645c321180b18c433b444f980a113a59cc4170ba523061fa82488f831f0433b48a78b721b42264c13b0991015e51f8a43143227cc5208a49148e292c28085b906061dca011c02300ae228e17b8655048a092420b83f50f5a0fc42f6802d05e2210e175817b029d015e27a80570c1e2eea41fcc8b037a091202bc4f50a66015a3f7c6490a7a16e43e4cf690ab1015e01188a700ae1f1e59c8a4080af008c17b84f500ae229c42686550f4e22cc42987c714ce14f42dc86c9048a1c640db85588f8f195417b84f50f4e22cc02b88530f8e210c3f7883f114623023e3c02305ee02441f483e709ea1f1c0a58149114e1f24175826718191f2617b82870f92322e018809b0491229e27a83e705ee19540488f6f186217ac2f682450492136c175809b02920c3445380c280af195417b84f50f4e0f9c01180910cf2171c3028323181a14cc02b48358c9214f42dc886480af205c3f7883f106a185c02b4c0d981a030a636c0ab18d9320e3c887511e6531ee27d8611177719545dd47cd812200c408287cc98f302fc1994c75847e))) (q (q (ReplayFast.packedGroup 6 0xf9411482331bc10f966eb822b1d4d072e25d807903960f92718c51f09b9388e0248fc09c43074c1f84e1b82f63d0a582c02b160938661a9803097cf181c5f34e039636380613390569bdb37b46b0812f1bf937ee06f81189bdb04a40998d6e9b1f0a240934ba184be08925cfcded1375072e3288fdb03952e2e4ab80788b070adc2c182b296f32e7c5c5850317410d8e30085ff06c52c6e13385d295bb2c6c17f8adc954b150c2db81a51bc91fa61f483f8899313243f48b78852f185414b8bbe952b2a545524b7586022a1a442cd8f1aee221474e4b2d96ea2cb26fbc2b71beb03e43014df3815a02ac1984ded9426081453f4de58b6e171410e4ddf8506377a6e8c0ad015e174a16bc60705ad363e6e88d8e9bbf0a140184aed84ca07b2552caed060a2a926eeced91d6e07dc6d04dd382fe0cc26e8c1fb03ea360a6e7c4330a0a3e926e5c4fd12592a2e18083031515244e18082d289130bfc489447d891211f26e3c4ff1279363e76388851b1d3706145835695c3014c0844a9995c20c1454c4a9586060c0454a4dbf8c5a2eba078c0f101e6180a5d7c285056528964ce81d7175d25de30b8b9892ab18ec63e8a24925b2554440430d861a25da450c8a112592dc66e08dbf092211ec5ab4afd95fa3d7a493c48f0936249a496cb71090e24b26e2c477092223b26e0cb73125e12145a74dbf924611dc49d4dbd815a02ac199436386c6279a6ddc53d0b510a4e20b829281cb35dc7298e9d1d5203947584b85822a39a2595c6470c922e1219dc30306752c66218842f16551bde37b87a08edb187c58c866a84771db411d4afd882a2bf26dcc4a70a6d132621884c892832e3424389409b4b11fc24c89368ff3181c3fc4d8d87020fe26c5c37b08bd2c6658c8470991314f42dc8c889aeb035425c4b0b8cde2c2c3da4b0d88fe2c3202bc43300ad2f265e488888337066c0a0c251028127862de85b913c1015e313811509fe015a6b6c77907b62c1a02bc057098d316e30f84330a0a316c7cd4d69976e358c28c429381220a4a6b3c12b1cc535163248d448edb1ba43b649eb8a7e27aa65fc6c90a7a32fa6b2c1d70ae5358e20e8bb680af015c2384d5f882a14626aec41710de0fc23f7c6090fdd2d4e0258108928b19544a2447d88fa2d0c2408918860f0c1c5a9847b123d2c3630c8b0c9ab703e484a4d5987b60d941fc46f78dee131a23ec47d092e249a4fec61f13f9355e27e82fd176d332666484de9a9300ac01784429a8f02bc28f4d418da21ecc33549d5862227525e1c61917863e2269cc7970e4a15ca653c26503d52e062e5851896ef10c465349318c9619245bb47cb97021264498400d801a1f2a688c9e705d52236688888d16ea24bc0ed8b729a2335046888d389a832dac5bf8483168d34e65b1847717212b6630a861b0c2e2b62698c1210561349623e8a569a13192c3248a6099d3186c30c89f49993105428f4cab995623a42408a2c9957125c23e88ec98f731ec53284ff14b131ee28185011499318662e88f1090e293a62ec49908fe23b245cc60711712e3e17682ef011e279a5c3c08d011e0bba5bac49908fe125448d4b2d965a121c24d8b52965b247c241893493cf0a1c144803093ab0bbc04789d48223044442649d586223e5c13082ee928b0bac2d9c5b30c05213618886769093141444047ed835207023a9c28106420bb23a1c28106420baa02bc7430ea5008e011805709a11f365c784871289015e01184f30a66008c02b8b3110990b6e2de806a80af008c02b82db0c5713dc251853085b7008c16d84d0898b10cc26246058a022e1a268d00309f6105c1f8802f005a00741af87cc85b7015c0118611087213cc26d84d10c520b6a268c02309e6015c3088b311776166426885b90b7627540c789e689a3008c21c84f309b6184402b86550cce0b7c4248cab0122134431586050712204c21a44d180ae16641ed8b2d06ca134429e87ec89a329dc5338a7109a22942596c023087213cc30284da9423063448b4605965a2842268c5030c09015e01184d1004613ec3088bbb16ea29b402b8649137616ec53184e507b6332441787a10dee3ccc52b4c3b8c6615243014b9f8a0a14045c84b7d89da13a45d04b75804631ec011805709a2181c32483db19921f1c5b788350c0e2dbc3d086f714ba299c7998a5096df13b42748a5a9663184427d8850944b185c30c8b98903b181c59846d58bfe0baa362c4730c7d134627d853280af008c30884f310a2015a0d9cf490c71015e02b8a250045015e2688023036610e4279838708b611cc2c6865907b614cc2768a6916de14fc02b41b389a2008c0d986490c0e1b543628387087213cc22f810109b604ec40e4b6f9f5629a240ec1610126100a0d9c1b309a10b6e32a82db0ced06ce2dd8023070e163421c84f308b611cc26d881d036626dc4d5853f0c2e3eac3cb87250ae20e644d7483f81263d620d9c023087213cc26d881d07d232ac04882f70366204c41f44d180461344512c4f30a66317a268c4d1144a008c279865909da2dbc5ba8023087213cc22d83650a7a0f6c3f64b75887213cc26d881d0a6614f44d98a3116ea29bc2e38a690c2e21945274b7588e614f45df87910eca15640dc896696df14cc53349d58b722752512c4d10f8e289240ec381103a2cb622f804b08052896303864907b6) (ReplayFast.packedGroup 6 0x7b27f2c5430ad12c261a88b0898e305ac6384e6f8b6a22b265ac4b502852cce33a81428e3f02bc7b6458982e2130465a45858b0a16221d1c88f07460bca36dc16b16650e760fc8e6e80eb033409b807080131b6c803871f0d1e0e7400480749fc71a6438387769fc301c4004839c9fbb0ebc4a94fdb98ee08927ecc407069a0f8a4a7c1fb129d09c6128822904e137d607b8df48333066412b81f703bd2cce2058b329f53060c33a85b51f5214827ebc16904aa1bc2793c0d100e5373606b842899c710541af46d383ea08a43694c6b89ae3df258ac57b18d52c261e3842095d32ba46d583b71e4d2ba61d783b31b652b9e3248b08952b126c24a892895233734671491795aa2cf417f8b14921b2434550830515d1243618183011521122647e8489122d23f647e890c92ef2a544bb4a9f953e0c1457342f185ee0bc27e9cbe106722fa27b3c8dd020626b2584c64b0c9a2c22725c2090805162e20d8e4b0b1600bc08f411b8812046a695cd2b1a7533f630682c919f92f8e2038c4a96eb18345f14b2f8c22041a594c60d059230a24cac0d113291fd63fa860d0c222ca423a847f14912ca63068f6708f229b2547d00d084923fe30682c917c9003e007839a85e30bc40bd82ea91fb23f447f48d991b623624bcc30106062a3a46dc18d031625e246cc8db031e2362580c0fb02992bee1818b74957b2af457d82ff16512b1e5808ac705fe2cba60dcc1b083d07261c6802f03913f3e00d802f07193f2627c87a6889b10bc23c844c9f7f0244047808d05de0bcc332860109bd370e2188103089904f609e8dc29f5f128429b4e3189f60e1c2004dff8c2a3ed205ac0b5016202440468e30906b182441a485790ae37fa263c433098d3eb6047808d05020bc27d4c51f09e2137a7d3c08f011a3e7619087469f33024404785b69f2f11641c64f91805e00b41454f8f89621f9a0cfc4fb070e067a7c2c02d087e3a5e57f8e9709b106ce0d988069f0700c40a58b8e8a130f9c28484d89ef7023c04888989ef3151c0de8bde99cb13b4368478d8c1e1844672878d19cd34ae1db8d2a8feb183430887f51479033e06880cf19dd3dde20484248feb1fd45274f6b92ce299c0dc89b290970154425838c9ed33ffc3a44f678c2229027b1c61111da3d1c7aac493147934761df83c11a393d4e04c824c9ea3281c7a7c13f145d3d36294852d1a7d3d2629d8cc48edf03443b74f478c1a295a6a2c5b91a893d0624989369e7b081416c4d658c4a359279dc2e909aa2512269c1b903b90d7e1af84d307e13ce607880309bef0acc15b817f1bee048221bcaff086e1362794cd7d07723afa345c4fb070e116a14ac3050c360a543458c7c9baf05f46eb429583ae0a526b5c0591ad5072e32f8245039535ae02d805f1ad50a3e02c80cf04a20a3a790c6110ca613cc33348818a022202785c4f1029d3be633282489def2e2c1a980789ddb185438447dd8fba123c0d942d3860a09ec1694eeb81de03cc26d4dcd82ba373272ec62503ae3972774c3190ced118627d84609dcf182c27786d09c0b007403d4dc39b8605647024dcd82ae3732765c1b914e91b3e02387ec872f00f4119839701b91a8636786a0985b00e403842a3985a04dc0978e68823307c40f682a3035d038e07181189d5b03c40824eab89ee3eba753cc7704393a9625a814e90ff095443f4ea3816e0eaa74fc46709393a6e01a80709d330f6c26c42d584f60b5274bc17d02993a560c090629b8300bc0168dc084bb23c4476850311f507ae0d5825d03d53a4e2098359023d28467498a1116753a4e0c7818b1291046e1da811a9d130fb457f4e8789e2142c26d494b819e252c03946898d121f5a742c4070849072602a81c8961711fc585478989ee1e22620c42f08f231042264c918c1232442eb85d50f91395630b866a861313ec20142cd89d21b420d0c2cd03420c2481847298a7a1c643948e550ab13a0e17c83429c9f01546f04cbf8c1232fa6fdc4791c9e2efa008c25300211a1e31086870ec11f8e047808b048e1f8a379c0d704e2109438386f288cb05d42328dfa911710444454e7d881a0d3c1cd4e7b88920dc2236c4f308d939ce76c82911e0939be0678072905320a40c687c29cd739ac0978da29cdb08142d646b389ea136a073c13f0d65037e07380df089939962798850852b09ec14a4e6388fe2f4a730c3d108bd327664e86389cbb09ec17f82949caf16e43b28779184e395644481b704060912727c7911c9b1cdc6764b8985ee2e220cfc19f0ad1392e2c58aec9b7713e46dc4d8d8b7236ea444c5b91111304e27d8d8c95d7193c40a49ff89de27fa572c5b515c9201e2dc880681bb032406e47e789e6304a3b7c3bd007601c2002c12f0fce0edc7b5876f001e00145754c0d8c123032227c60b089d38ee2788e3a9c93011403d4e478a2214ca722c4f91c87193c3334bb98b962ee271fc3e709b130663278c1886330c6c18c80c29c77142c2994e398a021d82200c08b0122100271bc08d0122137a71acde109bd02e61808a06816702cc05c4e198bfe17c415a45898b12180a47ec30111f92d060c1833095bb07b4158497795ba2d022b6c56d12ed2ffe520841f14b5233e4678bff1aa9379e1c3840286ff0dfc21d845e8fa33b9c3e88ea29bc3024470c4dd783060bb21f2c3e51dd6379c1178eae87cb)) (q (ReplayFast.packedGroup 6 0x30246c6485790ae05740ab8dc898f731ec6948a5a819303246f480d71bc5032606480cb1de53f76053807a9bab08a46ea471f86a20f2438f422d845a40527a1cfdd1e8531c62958c70a0a704fc62d500d85ee0baa04ac4070846403404a48b59e6e117a0edc1db1169068e0d18aec845b166c1164b2388662c8a828c6530c06413e220843f0061262e23c848b13153d8602381c6845b011c1164c4d88aa3d82390cc4d15c215a21e1c7190e421c942ae83c303ee15d2826c4171fe9411e17b821904913f760a782f28f8b023c3e24783810a1e0a638c40701aa31c468d4fd582f60b945804011876e0042694ca6f0a0a293a5d6cd2917593e96308879e9e730c4417a82ea96c7424c15d4b5780462ba255dc061008a3ce255ac971037226f2485ca5908f2292a481c903156a242c23c8904956b11ec2498ac49207240c55a848715750dde1bb87e89247021c128904689032cb45b18481124508ee2de826b037208ea24bcb2d12762d5c24b8b909f0b0ffc15c83f89e571a2c2fe8bde9e4b192c3268a089e4704fc61d4f13943a04fc5024d458c1235126fcc6651bf13be60be81509d370904121856907e616da57ccafb15f138d624581e49b87171c51a4daf9d6e3bd40fa8ed89b5314fc6b24da78cca14da6a6c1311a99343e6878a4a9b1712344774cb991f2040c5244769940a1da44f74c3b85fe0b525e7cb011f2a05325e4c8691c46100a5e3c09b02092ef612d82591d89245e74881591bd5243648689168bf717d42f685fb0c023f6a5d3c0f720f111be219850508dd2e165bc8ba689cf139c6e141e788ee079a08dc0d502352dde1f48f84839719540e5428f810e0a3a3dec40d0f7926e62f489b896e3194461c4b6b88123f72284c4fb1b1511962788508818f031c74d412d825a1192445c463111515b631b856c95d313cc5de417982f23f52432c61910c91fa627a87e88adb18542b64a8185f2093223ec47d16e129fe2dc8bc893ab0bd44ea4a7989ce2dda2c7c5150b1d29ce1418c3a94d7025c5e34a618386071c0d28ef886b7135c65c416d820a041c02987e681c705b407142af805a425415482af06b5295626b8f64948f09842da8b5e946f28dc57483b9076a0ec46d44a37946e291c1df83bb1b59291e79183c11b4d28de5b58f249107220c78949b98be217fc2fb902684c7098c0f848f78c4e0e6429d81d70ae90d7e1af8a6b031a23da4b6c2fd1d0520f6847824c8e67129460a41e789d61cca0dac1e7036903e6251812101da03e42ec46f789d204fc37b483b8d4a0fe22f1c6070bc51f5e29d8d648f9f121c5c247bb8c8221da3a2c4ef02061eec226435f86be33ea39ac4d502310d7e39a8a7f09fa13e429b84730e8a13e429b8473083a1cd453f84fd0a16298452a835f148e139c3eb87910e6e1d4467684c508e30d941ed8a8c86bf295453c847306be0e1c23984a106be0d9439a8a7f0fae1e3c3a087910eca23dc30c84f709fa20ec41e8a7320662a041ff8869146e29842198471021e233c4b682c90f9e26e4741809911c128de39a8a7f09fa28da540c73514fe13f451b8d5e86bf1cd453f84fd146e13dc1fc835f02261d341f84a7989ee14da51bc50b0e8b2f4c540473589fa295408b84a3094e291c51b87450b8e2a0453c8bcf0e6a30ac2c68a72979f187c5e74a79822e128c2778a468e8b295408b84a3148e10bc2538a3708e613f453c862307323e943a2872514f236bc2cc8a729b5f14ec2b84afd81322bf23ebc7d714a92dae6d78f2a867f0be419f49298c020a04141814d1c69249e1c6804f1ebd246e304860b16912466126824705ee22b223ec47d0906249a23ec47d090e124c5a1447d923211e448d430788fa0c1c5a38929090a2daa819c45920653e5e0298f96a09711640835049856a0adc1318fe6a083396c0978d829783182c5e0503f8c3640ee303905ca073193413d86ee9d633fc42fe8e889ca709bc2db42919d3a3ac41488e52993b10bc30c8c9c800b1024002486b8e9a153c7c9886aa06f10e41f6843708bd40d62bf86ac9abf10546af503380a62c941c65031812608ac3e8502f86b63db2522ca45020623d249fc04f127d3da620184f507e20ff2294c4110a52118c1cd8f69093940b631786768f471e8c33b4b1f85fe0c1458f4c55881e3152815c6bf0bb6155a814c2f91e41409e1ad83a695372a2c54d424b8b6e0fcc125502396f22ec2810c02f04c2087280cc48b1039405e2a68ff0a02b011c7e0423b84761562807c64d10393c2e7858e42a01713ec3d34cbf8b7232fa804ca5d12ca26c436b8a5e92a317144a850078712044a801c5db1e954006123824d0cca0bdc57283fe9bf3100c1ff8d5f86a60fc23a6c02d003a0412246c103147d076e0ed848d092612645b546798e9a19e25b9c05b00be37e2246c1db1722076c2468b72916b22d44a3892f08ea24ea65cc17d1abd22d645a8cb9125122d624588b49ffb17cc30082b49b5f2ba41de8dae9ff70bd40a64c038d620ad20d9c4390c2a300c22f847306ca06ca7fcc38108c10a5e182827b022a121c14b42d3840a0b4a7fbc1830a3d3fd610c85b69fe700c42a6821b1fe30fb42db4fef8bfe17c4159490f820e233a47ec0ef029d122647e848906060c1448749c9808a27224ccc0d513313fb60278de09e4f00ec1de8f269fd30edc7934fe7835e) (q (ReplayFast.packedGroup 6 0x3fae63f8c7304892c4e3268b129d5b3ff47f34bad975a2e72435c86b1d593ed621c84f3086d147605580af0a39351e0558d469f070be441e41e98c6e12c2050c63305660ad40f4811d01413d3e022845e9c9b39343d94983930211fc4c14327864e030a79dc31d063e030a785c2b3056e0c744cb4e6386a21082729c51f02fa137a728c4f50ade136404b8c46980719841fc43a385021dfc60183a2927f0fe449f83fe8f8f1f1c1af4b5989362d6270ac49311d6121c51e449388f2124c4764db98a0a21ea6a9c64d181932ae27490529257121c23c892a976b191c7da4b658c8e19245da4b138c922c4a5a2c0ed056d2c7e18a80c295f7140c7314af9861a2d2a56fca3905ab27c43948adf16a22efc3c8878f0dfa281c18282d504463d3a56fc47d0e5227c450383050ecd2a5e53c815703c9251627d82f917e51d862188d528e53015c51d46fb8b721ca2343c4fd19f5088e1828f3f0df61d8427e822305a90d5e08a85050d0d088e09d846c823313bc2748b4481f303e454b80f9163e2b7a07ccaf905fe2bec55940579ca603e470a83571ca603e402b82f51e4218a431583110b8221344a2817d1d06275202bc5c106ae394c02b8db90c52193c4af8ee920c6184421c8119038626ac5b289f104460d7a02bc3571ca618ac5038a3113e213b402b462b89ee0c3e251853680af28b451788e91956015a111ca07145a23a408a82051ca1046663b822281f3394c31483570c56173478583211916171c2e080f90e6a0a0419086290c22193c6b48439061e3e4c09082bb02320ad239ac281030205f4288c3a3057503e614083210c52184432784a30a223d5c07c82bb0e6a0e8a79bc60919893c2e729862906ae315c2518df48c5718ac1ab8e530c9e0bec805462b86ae394c3158df49dd314545db817b08d918ae24b8afd0c553b7e18882f50c62200c79d885e9ce70c5c7414e538b8e16826dcc64f06ae36e4727c2f91f493786276903a9bbf0bec3334db99b7223a26e1c4ed146136e60c58a1696af17042858b569aaf08144444057827e015a38ac7630e2a22225b2c1b9146508c618b823106312d56288867696a328e4490c8e9090e28b248ecb651242121c5aa44e796ba24742438b5086af0d5c45e84e697030c4474149459702213245ac4d5029e0a244a241118a1604421abca2b142e0d5c6e1400d801a22d23e2c00d0f8934460069050988f00348274929801a24a25e0c00d1ca525460068950977300347f64b8f801a393a5a7c00d1f052d360068ee8969700346884319801a0c625a4c00d17710d8e0068362968f00346f0430d801a0c325a1c00d1bbd279e00689e6954f00345c74435801a10d2470c00d188d1f6600688e0818700340614031801a00c23a2c00d1e6d0d5e3a286290c1a139c3278cfb0a161f6414085c11aba2a341ab89268fb333ec27e8a2d11d21f644f849b58ee235923a2c8e914721d14516491b8a16322a37fc10311d1139e51584e709ea28cc37f89b5140e139c48d864f1c76164c61c8b43145a2a9c51a4b4389563e7a553c623085e257c29d8829135627c436b827b1fd526d62738e3b1be925f60c78a168dff139c37f8b490b822d342dc89b5168e13b44be46ff89ce17044da891b111a28cc51c84ef10520d7c2dc86bf0f261bfa4becb47169e20a43fc8b428d7303f426e44e7923620a46ab8db91c2a171c50384e7168a2d244be8aa716962f0435c44e7940e355c6dc84e71c2b0af418b834489cf28bc4748a2d08f6139a6dccdb91beb285c6e1c18f14611ae629d827b0c4a075c35c4db99aae183427c8e4305f633ec57ec00d0e0214442e08afd1771359e2dc835e9aaf28ac519847d0b820d7c2dc882914723b9c3c886ff9f56370a273c9f1145a139c6ab87d889cf04fc27386ff05a9354e81c8553083d2f062198b4290eb183c43a85f3178121d600683ed0a8616dc10d8e8919da3e2c170838b06fa3e0a1bdc4391f160dec1c4887499db0034744814b17ae0fb41738e5311c2025c2b748299052191c51d46d584321b547fa4bef924e3e2a5e0c00d1ef6150c3c38f8b1fe20e2c10d82dd20a126d6278850b136920a62e0882890eb0034744814b1fe521562798bee905319241af449789e6128c24b426f801a09ba24bc50b0a6112062408496822321342f282f50222052c0a48f0a90270b9c0a8411f8c66047a3fdcdf502411f961d98ede80cf0d2c1b84065885e2f02006c7e5001a204a030c42f207100860fa8bd8803f361c6be81f51b2500561628344801b20a40068067002a0be475584f91ace21d442a806500c233b400f8d5103ea354a00fc1f703f6385200ac015003e041401081c10b361fec6768faf10a9359e00682f900ce00540108aef0ccd33b603280611833381c6a781f91c112fe670a8d5303ee382240bc611183120362538f9e8f8713cc5fc46899ace3892031cdb905910036406818b001a167c031439b88120e6a031c2c900c5042623c868909de33b2031c7c300c6018400f8015102e111408488ce902f205c4098e73094220a2739c06300c20a8a734ce731cd12b8622c8ae09a7314ec69c48a5885e229282bc4e9196533b623c8ceca0ab07ec6c44faf89ee3eba753c21b1ee917ee30182e91d4d097e12f85fa9de709ec4fc4dc99d2a1e145db43c38a760f0a226c4ef02061132694c8071813) (ReplayFast.packedGroup 6 0x2a2c5714abd8c8e350254cc6470c962dea544cabd15320c041818a889a0b14ec3e44ccb8ca6332a3e4c6090f9133265bb84f5016a00c25d2d03d1749328e1f585b6970b332426d4b7996f2408c5c284ff1735314632e8ef708050cd60c18334989b0ecc75f47bf8f7e37c2603c16502ce0eac60383de981310442058dac973b353c0fa8d5096af39d46288d6e96a3365477e83b71df52aa62a3856886af0c1413d83568f7f0f041db8dee8f5f1ebc3df448596a2360a240c481165a121243ec87d15511efe78a87bf1b412d4676983b71dad2c865908ca31afe07e47574b219d9a415475046899afe3b0c1db8ec0825704ac0fc8688825738740958e5e96333acc1db8eb48393159c0e44ac19582361c1da8d8495830ee41e08ee0957f362477183b71dc92076561881c8b03160481749479af635f41d78d78910730240ee47e58fca0ef41db8edc8fcb1f947704193819a064a3f8c3bd076639c22adc6810ab60ebc2d347eb91061fac3f88d9e890b34944a3848517211ebe3d78d9f076a366a3d7c3b90f5d2aa65548f0c956f01b409c473d8c3e1cf249dc93b031a2e423f5c7eb075e3662554cda107663c521bfc37f033d281657e853286ff38c41c384fb06fe100c026800d1ef2027405783f11f1924de2748b7a9267126c2418936923b13a4532490989de13a451f490789de292a482c7650ef2201c6ac8d8c8f130e043c4490385022ddc5a149019a322ada453c63b0f221e4c3b290028ec31cdc3b047e990d2360a3e7c5bb11711e6e2748b9c8aeb14fc2ba470b90d2093237cce9307b11bd658c87ce8bb313a450e44e78c92176219dc6490c0e229a14cc64f07021e247d2414586be051431b82991206139c14c833b028a2414241859b1201139e14c833b1212051423989050c3216e4324870920760d94274890686770a640a286371206051414c833b0936121c2cd8aa88677051414c849b090e11cc554833b09d2305455f433b958216e432482c799d240ea161c64920750a6614c8e1502890a660a282c30532166c19d4299828a0b1c161861b0c9211cc31b829911ba120c2dd903f0dea139c48e46f5982a1cd2273c64908e618dc2dc870920760d9427487e709ce120c49942c7828a0b1c70a84730df20cee474848311d90b1e0a282c3090e3d52161c1450936121c23986370532166c5a842998c36192452885b90e120d943f38b2114990a5e0de8568828b05141af426b86fa1fa20a2c14511c6062c4f781458586186c31c879b0e161e443248637058e34148158145052e0a640c588dd0b7609ac773833b11d623ec62682fb16ae3e340e9844d9eca008a14bc14512ba26a450b85bb11ce01b430d86390f321aec3248a1b022a04e40af88b8828b40ac307861b0c721e3c37a8f3f052e0a640c584f9164e2eec47d88e50b8e39740a242998316235214bc61b0c721e3c37a87910e6e0a5c2268a1a852f239c4ae860f0c3613dc5dd8a05143609ec14b811514520a642e38cf0a0cf075c2bac3990ae940de2dd87c0a05733fc50f818d11cd40662588f2a9a0b166c1614cf183ae288a5c9c1f91725313627b8eab189a40ac68242c385864064678502b910e048a80cc2c30c3618e43c8876519fe201c1b28779151a0f6c6c648f791aa06e446e47c189da22e2161ca210c3618e43c88a1b0e6e0b0c226c8e7089a2862161c61b0c721e443b290190c221f0427b8bbb0c3618e450d87970e4a0b0c50b895d11ce281447b82971446171c51447c18f8216e432488b8a03328840ee8fbf92ba06e44d44c4d9d5617e4091845f0f16213a483c7e7120d1e263c58b0319c61e222ecc5bb19c90b0e31b82c30bb2239a39ac4e911dd0516511818b11e900960128144863f0c7c39a42d58c6e0b52118c31104612bf62858afc88df187c2374ba78baa3efa002c0cd0009204e0bd88128dab0bdc36a435586aa31325bbc4f516ed097e171825e854f0a9c5d34509887614225d1c6491745400e304902a92530a144944fd789d640627d4c41d1f5132fe3248cbe9f7f195c8014da589ea40da5c3c0d31fad26660b58998969f3efc5a741a184b206825a5cb8716952eae24d848312712c8e2768baa964313a481f49c589da2712587c4730a6e076a3e7cb231641176625085d90f9d29e60ab8a78928336944a046f789da2c3a2ecd09515b610f42ec44338866141437b502d862240b2830c9f9091627ca5e3c4ed15952b06560848712112eb630c861b15811be61c084fb0df23fe421e8bc708052e4e129894a86f304140188379001918163028bac95a706040bf8676954f186c30b8ad28f971f2c2458b928423052410884dd0c02375a108c14909bd051617b802d00322d2c5538211028a030a82ec02309b93c4e2a28f688b1f13d42c74b838cea0d0a561c61715852b36789876895732b342458ab896db01345b64af980a200c24f0c2f515f1277e4f089df0b762e0a82dc6490b761afa561c6190c362b0a82cc319163522d60be88b4a0a318543364a538c32185c529504f81320ffa5b1c63116c6200a81cc18105753a6627784ed1481335666a84fd1d31262e05e8b5e9307262c4c1433d867a199a807c4f10a1a14ca288c0ed01de14427fec4af022d3d06130821e96db374404e49438316063c4a14b558c620ca45aa492b92563d045b64ff38b7a403a7f6c473022d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29bc4548de08273044427d861105b616e4324822302720be47b88ccb1152247481d413982222cc416d813919d218ec3c887790e1216e429e83650c9240ec2748e3b151a28244d883db1cd904e608882db0446280c45485b90c92154431d870920761e641b2891d0d7610e43e187e708ca29643c5810108e61ca447d8adb0e9a04547b687f10271044616d86490b72044418642c39d321a82088c2c705b616e4324822319d20b0c5258111121240ea161c2db19d213bc2dc82c2858f0b1c16d85b90c920c3674c903f20c21f044fc42c785b616e432482c7061a38ec19a430d8c360b6c29e864904460c3452542c785b616e432489f309de0b1a186ca1504f6229452c42db86be0c34308894505b5170e27a80b50da9152e27a83ed119217ac26c8aff02fa413c4a8430d85b60c341af433592120b1a186c2f9044632ec2e089071152280c525830d14de122c31d8791066a285410c90470a9630c404d85c313c10cd637e8609196609ec3b08a65119217ac2f48e891fe204ec10182d8861b170465d82f909f22fcc2f685e90b8a0c34741833519f5155e27d843907da369474b836500562b8c2ab42db8c7a0d7c1118ce90b8226f42de8ca3166240ec48e8da50b7e0d9416d8a7c8c7b088c31e835f1d3217045378a4b091618fc3c889cb137a195c60649cb94de122c5f3463d8c7a088c1af8ce90b82272c532890b149618e43c887371a1e07924e5c65505ea3d142f5870119da0d0a31ec2230c7a0d7c74c89cb0c3617045378a15137a292c2458ff29397269483089ed13f216f432687c08c7b0d7c31b89cb121233a4792903b0b7a23744d6863d1361272e27c8f8b022e34f425749c585f21bec3cb47d785f21bea111c2230c6e0cbc17e8553858a0cfa169c70d1a35088e2a989ff044627142a889cb05a61f5c4e6c7c70bc5088e4ff85530446271659889cd18fa1e4432386091d321b42111cc7d0f221e3c323860913960b4c4e68ee70da2271411184ed13b927362a887c685a731f43c886fd0c8e18242de8ce506be0b4c4fc49cb98fa1e44323860914f227344e585b919c929e663e87910c8e18242de8ce5141527fe27c855318fa1e44482835e93cb026c1c287da8dab0fb47fa86d50bfa33b2186c21917124134618830c8faf13a427689e48cf329e471a45538b7e30a43288c7d0f22191c3048d9505f23e946d6855313fe1b422a9cd9518520be46d686511f4a31f43c78f3f0f2e1c946f28def0cf222042a98a408cf3260c3eb86788aa731f43c887370f1e3cfc3cb87251102107c53489670aa635926f7ca5f0fae25926f2c9f9110227da6d6c8c90bd6361a6cacc2918fa1e4432386091b2a1b445b78d8d1d3136562de8c7d0f2e1c944d289b70fae2532614cc290c6e21de1628876985316fc3238c7d0f22182461486d10eca18dc2a884e92012364627c8f8b1a7a16826c6c4391b0f372c5eb4c298b7e16f431b89a51b0e2cc46144d87936e253414a89a6985313e44288f67058a041c6144cc586d61f8a453c02d029d175630388a70bae17546624c918b7e0d7a5f3cbe7156a3242651c6110c9619345328e65142928161b28f4890eb3dec43a454989f22812008c1f9002106d62a481b4958f1844563454b8a96328a5e7c0b7179d028614280a09b0b029c72848758ca221d22fdcfbb0bf513c627885369aff150c74d41b389e606ca36dc0d50db51446144851096c70c5c5b143619dbe0d82008c40900212f0e7b385bd10b9113e22788b89273081450548a58c0e11e445247cd97f633cc0fd8c9e89331f3423f849912712e9e6eb851e8bbf177c6b24b11974e2c4481d4b5997e60d7a437cf9110dd1376046809109b924f62478bc2924b31ec43d40cb9ee61f1204ac0cb0129121e49e84870906249249ecb59127935f6527818f14352e5e083864920be30fa390c0c11f610e861d08b971af503c607887209af3138c45c41b5850606d26b7c41d0a3d35661858ba0975f2ebc84982b09aa3181c6ff4d3d87a214da696c27b05b12ff675b8da103f63bd2350c8a92075092e4148bfd1a5a0edc69e41bb85ee0864125415383761a840a94d4f8cca093254cca99091e20a2692c3d109511f8e247841e87cb022c59083e50fc5221e4438d249a9713d47214d4181322d22193c329064d34963328e4a9a3308241244b97874236140fa8d908e2b1c540ee42f185e2053a152c1a905492b5e13d8f3c953f2a7c45c4ac58c9e31dc4564a9f953e40ea3e4c1b90f9126d629e8e571369215642a8ac50c462b5a42ac6250c4e2e5a1bfc85506fd26764c1899d132211d44c346ab87da1aaa3cdc4ed0f3515661cc8558856b18c415a90930ced31e674a87a2962f19343248b16987712cc4468dec9137100c025809d07f202bc44d4c2380723fa25bdc091014e3e12568cad11f310fbe01883ef17812cee1ea845a9623175c3e44ae38a72379249bc4ef126d2b462fe8e368df31be41fc4a8b98762a2c79a4ab987a23e2a54fc6170c362ae24bcc3651b490bfe17f8979153d2a2e101813b1d610c261c0830886670bac19982eb02f63dd2544ca89151604244bb4ac789f62fca3dfc7bf1a9503fe0a380fe9203030463c45598a7615c46118558889f40fc48044478d92113c64c8719088d2a6e2a5902119450bfe5888b3b05fe2b4207cc7eb01f12a2e5638a9b060a) (ReplayFast.packedGroup 6 0x100a1f7c14b07dd25d632984f5102925ce12886da921b140455e4859983638e2400c85d022232e2350c977022224322a2c3ad0ad228dc2a284208c8b3b9477e81f91b65068e2bf81a288f7157c506447588f611d447845578c12200228ec6171a723362261cac1157d0eae25a8516860b0c2c42c42d580aa0ff2168c96f1d9626ea0e5cab514ed01be2b78f5f0a3900a600e802d005200bc32a86510c9e194c0198b5d05a2329c202805d05aa01e42f3832d1f8e38045d08e1b011212ec19b806f03963edc11382670fb2265c349901b01a6103c80f42d58ca6194400e802d005e3df45a3855a85a30b5400e8b5d0ca6191432786510caa00b401786a115be164c0f7840512ea0c14556897315622acc55785b90c3a2f1445684bb1f6612dc0fa83ab05a2155c44184c315550c1600e8b5d005e07bc2028a350caa25d4327865103ae25fc1828e03073d25d6543897503ae2bd25aec64f0caa21a403d80af1f8a3142350c6530caa16645ae86a116cd0b563298655003a0b547a88b678c9e1944751807b168b16346e841bb8a8606ec7f24b3b8502403259bc60914651a263448f2907820ed46bd4017802e3f72593c63b18fa185c5b3494b9dfe3b3c7808d971dde00ec12983b303f2252a05cc0b9142d279e0df81bd006104764f382f281ff047407f4b07819a01da57bcfbf14412ba61ea8e229287250c0c68b3682ff18a474a817f176d2b8e02a804f049927766ce8da3098235ca302c9dd0c0a2e5256dc6471aa12b3630a903a88ff11fc6414a999bae1482545cbdb0bfe3fd23b6c4750a0613ac21789fd0eda1ecc39b812919b52a263528fb907f129e627c890493ff12847fc417f82fe31e24fac78f1e7e22024f6c57d18c91046203877c83c70ebc7bb400fa0223ffc2358411001e078a4f1c03b019a01c24f0cd49035127763028ba493b74254831801901563d6a4ebcded026a04dc6a649d383d6091a4e8c0ad01560cac6b449cf841209324e5c3b51b25271e1d483a7015e38124e1c74d020a2d0c5a249c1850a3e524dfc3d7167517762f985dc86ab114c1aa83d888bb398422e49458b6a174a49cc3db110524de7168e29075e38aa497c07b15263d3a493c1bf01362a0214bc547052d247632984f518711b9631686e4920f13d41f68e96919314fc5d148a9875e15da452c1ed1a923f9a412c37d07162d0a400c60b14851fc633184d5035d1f2627a86b88d1b026406d43418a06187c1a0868c888f18241b584468f1718b43068ead05610ad6015828305691dfe497818d16fd1dae3fd8f9302411da63a685088ec3092412681a51ab11aee2518f9e8bbb17f43008df688ef10bc23b88248bb739344fe455f85022e22223c4470bb617743b5855e8d6b3ae475d83b7128d10de31884368bb313cc2ec40259e760092350c13f15ed195e27d83f88c7b2f5c7f88e891a8e05f43e245d988722e122e1c4ef11d510ce32388e511da10cc47745578c1230822a5c01d087211941c48da5200e012c7b445138c620c841d1448390d2100a237c0bd017e174a21bc3210efd0dee1f68bee8667144c71f42ff805e1ad2161c5bd0f91086617c854a823304fc3e94111822205142e0811104320464454863b0f1e3cfc50882c3031e220450e42c3943e2c9c4fc41198222086408c81450b860fb42df8ad90c761e4437e82c308722ba474484fd02760bfc508430d831e28a217fc4690ed2063c17f42c3822208640a285bf15b218ec3c886fd0232170c7c583650c6e2a240a282c3142a28a45458a0285873a646be84691bf6140c5204219823204440a285bf15b213e410c8147058618ea163c399090611ba161c78f1e7e1e4437e82c3058e0c345938f2314290c3650189ed1b7227d2163cacd1451086617b8219177617142f6833285871e3c79f8a6513ee2c9c50e41478e0213e41f6854b1f160ffc027809904823ac45e0814712a1046608c8111027317040a2411982220514454811902720b0c4de84fb0c761e443b285bd058e155c05a837a858704e408888a9023218ec3c881450586191c6068d8d16dd04e608888a9028a04e431e8f8b06ca26f42de8a4b09de175209cc1111152046409c82c39a2e26a209cc6470b7a0b0a08cc1191f5e04440a28119158e0bec380837b027226f4163c63b0f22247421b4139822205143808ac705f60dec63e878f1e7e1d0416385bf02710b1e63e878f1e7e1e443238111181a0b1c59385d8858f13a44fb413982720c344df4139858e120c09c42c793a22c9c4e0413982722c9c4e989d71b9e274209cc9c3138e373c4e041198222051431b8551023204e4163863d926e18ec3c889bd086f303419ac64b14c90b1e63e87910222191c2a88637028a04e44848c0d0bc60b040e182c71b9633da163c3d1020e3d9c71485551c1504e62df8d90823304440a281190b7e04e208cc111028a1544414863b0f221e3c79f82c7023230344df89db061b2c9c4e742c787da3e2c493843f1b0e1ca209cc111028a04e416382db8d0e24b2163c9370c761e441638a99091e30344f142c7937a16f44008a4a844718dc2d041398c6e15446c84111861a044427d86111ee204e416d85b90c92088c163430d82222cc467482db0b7204e4088830d09f616e4324903b0c761c245b7879106ca10e43bc8113160e0f6c21b430d8c92378449c89b2858f)) (q (ReplayFast.packedGroup 6 0x3b1430081c91d9e097c7d480fb18d1076603480031dae156c0d38c32839301a41e28ed31d8e3b5c20481c51cb6059c0778059013e0ce45c3868f0d8e156c0c983d10ace148c02b8d46838b000c07b909281df000c2ff85f5015632b465787fb2081037625a80dc806b000c2ff85f50c0202b46568227045600d206ec4271da900d62fd8ec4801714b409b8c4300e9000e76b80351da6102406e8ed901de360c763800b013e02bc0e28075000607247678675166613c47fb41c980b22e1c14941c59dae00d4769840901ba3b640778d830d321c1c2874035806a3b44057811b86a20f1c7b6403581ba3b640778d83006a376409b8ed70a5a002c04f835313c61a6438384111daa0d642be8910806b03bc6c1803501ba3b64005809f1dae14b403a86990e0e027c76b80c5015605742118e17080e0762077c0dd1db2002c04f8ed7018a02ac06c8dd90a5a046c768815d02b2385c74080ef11fa3b5425a840705a6109a08dc11b0e3e3b4a08dced701ba3b64005811b0e5a342c06c8dd902ba385c05581c902b212d40bcc8fd1d0103760058ed7018a05e4769805f081207146ec80dd1da208cc76781e30e5a342c0e484b5166508ce7638083013e3b5c062825502d212e206ecec7038a376476b81791da6102404f80c504663a7454780dc846708cc1e981c51bb205e4769800b013e0e7c2b38056873f3b5c204809f018a351c0a18523096a108c3968d0b03910d6e0778e16846707140bc8ed30016082e6ec8d831dae102404f80c504661c9c39784230a463dcc25a81c9815605743de820a838b05e4769800b013e3b5c06280d91b0607141a98ed1009e0d6c2ad8071006e385c1e88459013207221adced702f23b4c204809f018a312a1a9c0d91b063b4c04f80c5007601c4347869920ca1c1c76b8ec70812017c04f80c5195a32bc74284291daa148c1ad8e81010a05945c389231d9e161c76241c58842360a0bcc00b015e32b465783cb0b02237a005ced71db614ac76d800b1da607146ec808300be3b5c04f86db1dae102c04f8ec704aa09447678ec50b121cbc39690451a161a741a98ed5069e39f462a83e108d63a0425a8e5b05ce05e21a9c0dd1d3a069473782e707bd08ce034809f015641941cf41c580163b4c76d82331daa0d3c76380d91b06017c76b8edb013e0d4c0e28ed086a7102c01d84110f3a1cbc3968c7103f61c4c685825106e61c547ec41c59daa0224763805f1dae027c0e289731d89071602780d91dae0d4c2ad823f0ace07122adcd83110a308c74e423384660d4e34c870706a508ce76b840b013e0314119842886a7027c76b840b0ab508ce06c8d8300be3b5c205809f018a1cac1198ec704a23b1406c8d830d063b5a005ced71db6102c00585a71daa1a046ec80d91b063b1c12883531d8a1cbc832868381320fcc5238ed1110a3c9a340cedb1dae102c34086a30e0e1622340cedb0016169c76a8359014e3b1c1288ec50b6a3df406e815d09ea3a7470b8eeb034a2be22d3ced7081616243968d0b1d8e3b5c12a82511d9e3b142d38b091da1169e21384b50982204c7404589813e3b5c2adc0c50845002e76b8edb0816002c6ec80d91d8e0d4c6c180591dae102c04f80c50e5608ce1f18783046641021f1c0590e5e1cac8328999000601c21a9c09f1b9a3b5a119c6b11d01002e0418ed71db6102c04f80ad06a61c344cc800100163b1c2ad8ed5012a0f8c11382330456168c74e8b5f1d89156e02c8d83079e1a921a9c09f1dae031468d409f9dae02bc1d6809f1db20eec1da8ed10f523b4a105ce1703b303bc76a409f813e0eb44f6409f9dae121476983af1da23b1c02f8ed7081203646ec80830ab61a6c5c38ecf0d461c1c38680c5013e3b6c0ec8ed50f7a12d434f85231eb9076676380d91bb2020c5c38ecf195a32bc1a985871d8a082c0ec409f9d8e03646ec8ed70ab61a8c3838409018a027a2c3c5b504be338c58a887284171b7c0418ed7015e094410581591332168c7408edb09ae0fc22adc0dd03b33e0474e40ef82b23a0407781d8896f1d7c7404421a08204cc84b8e16873f031c8208133073d0f7e0ac8e80873f1b8c70b437d8d62396a167c15d1c2d0aae6c1904102660aac70b42938e56143a0cdc40901a2108c397904520ca3f820c2cfb7160a110a0b1c4e30cb2335472a41258dfe28aa05dcaff112a311a051c65d014602ec2b38c748177028c05b80bb0cbe17dc2b4838306fa1c2c751824d0caa19445e5840500ba023c1f9809900f2179c34084bb080e035c12984210fb2169c2c486928147197c122865d0ace100c05189d9180d028e0b18099044e061432986510cba159c1fc8f7d07b6049482189d909763a8c25b839f0d02028c3538405059e10240cd41858cba159c1fc86530ca2099c14941638cba159c3298651017e058c01683f107f1058e32e85670802197c4f3897702c60d0c18a897e82c7159c05f80ab017a197420080b7017619541fc83db06b2156c2c38163132e276475184b709760e7c349868106721a0a0b1c0b70b0e19540b1864f030a0cb414683df13b3166c43443df816e02ec01986a71d4612dc25d869307be3024051825113b1161e329864f0a2d156e05580bd0cba193c32a8523022e14cc2c3818116821a9c25d839f1ad6156c34080a308122e1c68d497f8b3600a24bbc5670cba) (ReplayFast.packedGroup 6 0x1f1201ac0671da2003c76a8ed701aa3b4c01a8e8102fa078c3968d0b084e12d40524067801e3b5400183c51da23b5c06a8067075a0f346c18be30edd01de729851680cf10647b680050a12027c255400f800a385c0718ed700ce3b6c295840b001e3b4c06a80f3025a1a9421183cd00ee360a033c00f1da6001470b81d902fa019a007ced7023e3b4408d8e81010a05940ac80d1001e0244000824f0186060c76782551d8d05661d7840900be35d208dc0010122046c068ced7023e3b441d7840901aa001470b8edb0a56108c0ab872f1d0241140688b6a801f3b5c08f8ed1075e102406a80051c2e000c20a83e71db614ac21181570e563a0400780f51cb501160688044825b047c76883ad075e1a94769411f800a385c1f980e281e703cc7408035800a00d2079c0ef1bb2024400080f31db6046e26b817d0ebe054400c802d01f6027452a87d9171103ce0778dd91dae03cc0218ed90a4e102c04880051c2e000c00083f31da200fc22483bb020a108c3979045204a1c4c391888b025a0dc41ba849f1da6396c1a4811108262a8c08f8b431e15041606a8ed681e73b640028e171b0600dc00181051dad03be00282ce81c705746ec40d188d60df204fcb09013d031e00280dd1c2d027e76b80051c2e3b4408b80c7013e03442058edb01bb05f40ec40d180063b5c6c1876f0d321c1c291877c818f045c76885231dae001470b8003013e360c1de876f012a1a6476a870702ae3a0403387771db5027e1e686a5151902563b78ac90821019e20c8e9318d6135c2e78520800b001404f81591da5001603380051d01019e04a80dd0a6a019a04ac09501ba019c26a8c17020d027e04a8ed101ba3b64033852300060ec404f844509ee116c07980c71cb6119c74f87491ffe40440078e7d01c63b6c25b8ed4818f019c04f84f7012a037422d80f3088a3b441a58ed90762000c29490931db5027e04f8dd9018e046c72d40c78002037476c80951da20ec41c78467145a1e041ec409f80ce20fc04aced716123b4c06e8ed9000600041da80950e5e41940778ed507e63764063809e812b2c2476980dd1db20ed420480670a4602546c180d1084503be06e8ed9076a41140778e7c82b332b4657835c81bb019c27c80dd020e128422c883a81bb000403387811b06148c0018caf1da6056476b84850812034406e8ed10336108c2b5872f20ca031c6168dd91d3a404c27c856704861e9c2d0415980ce128408340dd80ce148c00180dc82830f24430411b81da2d4a03bc16b01aa000c397873107c641943658077032609a476340dd8ede1a64383877c80cf041c0018ed700ce3b6408d8159123e050476980dd06a23b5c0338ed90236149c42d8eda81bb059c6c18ed700ce3b6408d81411da63b4429680030ede1a64383841101b9059e08d80011c91056600083bb07823b446c1805300f505060338ed91dae0ed408d80ef1459046e0338ed91dae0e0476881411da603bc08d414180060f3c6c1876f0d321c1c29684111daa15f4749411b80ce0e0476883ad1db23b5c222800302823b4c1e78d830ede046c34a414187023b441d680671db23b5c222800316d61c6c08dc7030a5a1272082c40b0a4e2652077c46308ce3b6c84b8e5a80cf3b5c222800108b23b440778067013f1e046c14067813e000c01d876f0d221b8403383cb1da503be76b84591da2027c2228003000239246c1803b0ede1a44370806706e23b4c1a680dd8d4a3b5204fc001075e0ef476989c91b050256000878080d32de40888604800f03b457040038002000c6c180071cb604a43c08e16800f1ac400380459d0200d60ab8e16800f000c6c180010ead0016082804b02b23762001c0692082000c6ec86b107bd000e03481331c2e2a148204001814e02ac00185f5000a376406c8d83000204cc1558e170096270a000c0051bb203646c18ec700023b6c76b809f006a3b14003823f110a3f8c583403580b2021c4b94007800a376406c8d8300b23b1c0008edb02d63b5c295840b000617fc2fa8601018a02b465681b1043a17ec1718e811d9e021419c887e800b057470b8005015605640bc40058002000c30086b31dae000476d840b000602ac07d8fd5029a3b3c174828102ee3b140028dd901b2360c763828f0a560ce436582ab03250016763800301f602ac0a682e91d8a3f547678bbd00023b6c0bb822b000e360c0ae80051c2d001e76b80011db6102c06280590fa9000601a8dd900023a040ab8e1700963dfc001400180023b4404f800701de360c4f1868f0e1a000c76b80ab01f6053c3af80dc806b0004768809f000e03bc6c189e30d1e1c340018ed7015605641058e811daa03ec0a784b5084d001e00180ab01b237640ac815d1d02385c5808005808a1e92000c0051b06012406c8dd900023b640ac815d1d02385c22c8b3e800300146c180d91bb23b1c001811b013e3b5c06280ab0a5a05641058e811daa00d45808407012a0b2c1748001000e0504762411b82d2059c76782a71cb5001676b80af038a396c0e48ed9000a046c769420b82ba0d6a002c467000907660ab8e808393071472d816700d201640018ed7018a0f1476984090416013c76381d920ca248c76281b1039202240428ed51d0203ec5dc41c9800601a41e28ed304163b1c02c81c51cb6059c76b8409018a013c0ec90651246))) (q (q (ReplayFast.packedGroup 6 0xbca008c11b000a01bc32984f507fe3e1400488bd0b8e38ec1fc8b09018a013c1b2871d012612d405d801109aa19c433a81490cc60b7c301853901d223641d0805f116e0d7c53f8d29010e10343de807d02161abc12881d504b23b22085c1870312287a074c96b1446063c4f4823b1751004627a8010801313d408d800500de3e140ac857f0012004626c88951b09002627a83ff07f2013c002811b00de3e140ac857f0176052c2c9857b0b2a15ac58480c506ca1c7432984fd09aa0574333814905fa004416880091f4a042a004c0091a6633bc66b8c3717ee32f411486d302be07e44ac85a50ee50026074878d19d6331c6548c2517c210340fb83b7026600240cc40e981d2329465b8bd904520edc4a740e983ea065c12981df20de1bb413a827117ba333c669818701d1004664d8bd5190e32540088c8082bb198c16f84348293199c2f682ea80df13d41f68ad11d62405c2e085b707de05242fe895109b2025c03741599ba23e12005c6630bda3dd2002c00b0cc600141f6802319c6046c1f382610ca6087c63b86711815002e00283ed09ea002c0118ce30ca6046c3d3866702b23a1c4ea8753058204b464641598ca63e9427a800507da199c01183e70f4e056413b81170b2a12ba0acc5ed174d002e26b8022800b15bc27a811b1f0a002c27a86530cce0b8457f843908822d4c08d871d087e17cc16e8851011e025c01883f9127e167c0d583d11a7a04b4002899d1cfe055c7094005800a055c60c400b8ade17ac3088aff02962d4c08d871d05ce13d4306808f1f0a0fe405680c5012e002c2df821b02b200c2005c6630686184427a821f005e0e341d683d11a7a002c096cf6b031e2bda005cc8f183a2f546438c9b193e00dc0b483390015046e27a82f7025a046c108815d049a091404c87c482bb046c27a82f70ca6199c40a812d02ba08fc2b7415d8bda0bdc66f8249201a02643ec415986ee16820a0c2ad1fcd046e09682f709ea194c26b83e70282199c17b85ed1bae223c7ba88e10132046a0a0c12d07d20f9c26b82f7005600641448b4f1bae3dd44708099049a13d432988150d9904b627a84dd0daa008c27a865305ee334426c411f83b638ba08dc2f7049209342018215171d04160db871481eb187c281860b157903ce08189f281c71c241af40dd8c3211fc1ed8f8c81ab012c44840c781aa038c06a80c711c616e430480cd11f6188412e8abc81ab031c27680d511e1031e332866301ba23e407984ed09d223c447780c717760be447288e7008a38ec47d40f381ba23e42dc85e301df033447d40dd8b7219242d1860901ba03bc47880cd11f61b443d989fd11d903be2d180dd01c716e429e8649106a11c479b40dd8c5a198c32f85510b8613b427488f111de1aec2518439092e303c0b688fb01ba2702063c0d50b46170c3c484e911de038c47688e90b720bec48d88fb01ba187c06388f481ab168c2e184e911de038c47388ed11c6044431388f9092e23ec18180d481c70d7c332866305f2214446e88e5040a23dc38a40dd86be13b447888e701ba035417e83030602238c472863305ee23742e180a511f2303c251851102d9037630f88ec81ab199433689050f6503362e0835f0b8e23d4066859f11d2166447988ed0b7214fc31183990ab215c447b87711cae199448240cd8b8e23d447c86170b820d7c29f88f90c761e4406688f10c9223b462e886511d2166c47985b91af22412066c5c106be171c47a86170a7e18ec3c88a7911e6166c474886511d9031e47b8558814b0d7c64488d4813f141c4a9409585fa0c0c18088e30abe239203ad051008a16ac17e88e504062cea038c6370b7e0b240a2863311ce171c47d8c7d0f1e3cfc828804505fa0e8c4724067a02a273a022c301065d010e3ae8e951ab6136a01fc3c71f7100d64b181b9135d00166b88e7703f239e2001c41d0cea2c6a000c0031da200140008e63000a03bc6ec8ed3006a21a42424035801e010c76a400180023b5c29580d5001e3b543978f5c800700140778dd900023b5c295800f1daa000c04a87e8800b000476b852b01aa003c76a840f000a385c00183ad006a3b4c0228ed1007e0d3404a84231b061cbc1e687131cf63b62022c035078e3b4a01ac3ad001e3b541a780011dae14ac06a840f08461cbc01a90450735010e8228e7d006b000400280448003003c76a8001080e3b5a000c0351db6019c0388ecf02d200d476c8edb001e3b5404480051c2e00040218d83006e033403a8bbd018e1f12021c0711d9e3b6c0028e17000204140528043013e2ef2052c0351db23b6c0028e1700b6017c72d8ed302823b4422480a4808701c47678169001e3b5404480011fa240740778dd90086027411381cf1d8d01d602c807480cf019c76b40759f9601d2052c00f1daa0d340028e17007e0dc4387870d07c212d40ab80f51d0101c60008edb01de376404587d880cf3b641d683bb076a3b444308ed2806b3b6c033803500e203bc052848481a31dd45c386ea814b21a46ec40719db63b5c0338ed30006001470b80a51b0600dc06680710d321c1c0078ed5081a1092052c0a5006a000404040a5801e3b540338ed3081a0d3c01a8ed1014a03443968ed701aa3a12068c6e11a16001470b803f001e3b541f08373096a154402b8516806b0f4401a83d1014b003c546409f81ba) (ReplayFast.packedGroup 6 0x18546448c90819b26cc1af85bb0c92033474c8b6f14ce0d7c29e89b3141608142dd84f3087205643bd85ad07b63ed422f8a4f06ca1864071415986be1e4c3a5880706ca1b143f3414993660d7c505820514de052430a8e9916de056453381b30c763ed46b6879082b326cc0a48e9916de10e4537835f0b760dfc3458fb508e60f6c5df87910ef2344a0a5c00916dd05261af85bb0bc629ba0a0c36507060e1c5188e99148224f4527411d941639cc4d986170b820d7c102853f0b561dec3c98c610c7103be23986370b363cac446409f9416154404f8e73136617041af82051ed61c5204fc63714d203bc29d8a0b0c9a185c303882d104e20ac53789550f221e5c3c787370e4a3cfc08e85bd0b7226cc1af82f904322b1c52d8a41086233141b4836f0dde09f413f867d0e2e24b4424809f0ae104763bc863701de0d94505860720ae32cc52d8e99087236940b1835e81df29b4416861701de16f431d80e313661e4417c82190e6e2b1c0ed8bfe81df01ac53640cda076186452740c78c1e3dc204ac009089901c6066800f91f6031c04a88eb001e23e403888e906d623b46e2861f0b2623d446a839907861cec2e18c2a80e336ec03840c7818e23e400788f3009e23c447d8afb11d9031e063859911e5031e07788f109da23ec27d86470c12031c1af85bf11ea04745988b710282237408d85bd14090506477860911da2394219813f0b7a316c46e830116e2239a063c6090b72031c8058f210caa10ca08ec8e719fe03be27d804f11e6003c18788f8812b23cc027807080eb172c5a48515169901c6475866911da097423a80710b3e2f4c47c407191d623b447888e903ce1ee44fe400f8c6e025403880950c6e01d447a835f0b8e23ec00789c518f9025631b8095001e03ba04ac0ef012a044473988fb12da0cba08dc7db08721f0c06a8e88814b0b24289407191f201d403888f480eb0d7c29e85b911f2044405288e719b21e443c787791e7e033447d8075001d029647c861706be14f42dc81111e9633640db87910ef216ac101885f11ca355c0f088dc801f23e430a88dd014a23e400788e711ba044463e8791060a23946a985c31b1a1cd2007c33711f231f43c78f3f0c2a23742de88e70c8e40ec08d88e510f6003c29288f0823731f43c8864711ba3034004873482170c14088409591ce025419740f99eb2082437c40e983d63f0c12240e5991622f40a2407d824a29141cc88ec80df16ec2f1404f80de33ec08b804f0a9238ec2cc859b0722074c7b2404f8b3233ec27c806f0c1e01f42c6804f1996199c2fb80a30ad2357c0ac404f80de01f42c6804f01ca37442cd9013033e3ff2027c06f00fa16340728dd10cbe166c08b8cfb11be1c0427c860f044e3dbc5dd8869083a174c3ec8265072a15a402782c91fdd013e160804e81cb166c7ac83871ff901f603e85671eb101f607284f900de090c03e40e589f201bc3078667014601f205dc00905f5027630e8623173501be2a1806f17be166c2cc8ffc80df170467d860f09f22fcc2b38f8b1eb2090c02681430139014e51c8b270f1e3cfc51d8849163a0114578404f865a03e44a5400f86022b6c3b384e308e614da004c11b09ea194c00281c3102a21d40048023001d002627a8653000a046c0e188150012003e2b38b02801301bc27a8653000a046c0e1860f10a221d47db809107ce295467185650b1a166400782810c0618c46a3851f13160022007c1450cf6013c1608a7b00a6075c00740978cea3fda037c11b000a070c43a8fb700de025c52a8022812f046c00284f5038621d482e850b00fb159c2c68b6d080501be2b38a8c80133cec3a34005800a21d427a80050c1e2144004858d028a166453d82c1009e014c0eb90350001014e0a28a00809f05144b7400989ea001430788510b1a046c004804f02b210dc2cc82c8809f0014027838b04d613d469186530c1e163408d83e7004629546718053000609dc08e405385020c8431885b30239013e002826b09ea348c32988150b1a046c581856915520f9c0118a55009e02b46e8821f1f39013e79d86b6801313d400286530b1a046c63f8009009e014c645815880a7163427a860f09aa014c0568f8480a713d43298fe70c620562027c0050b1a046c27a874706420562004cc7f0c1e074c0118a5519c61d1c18e8140800b194c002806f00120fa40118a5519c6002c027903505021d1c18e85850281013e08d800500de013c27a800900460fa452a800b10a22bdc0c58010809f01f427a800500de002401183e914aa0f9c04b804f0e8e0c84201851f022e412c42b404f812e13d4002806f0012008c1f48a550016214408d804f0806083408e805310ad025e03e800500de002401183e914aa025c05d84f5001621441068d8f05e5025e004800500de008c1f48a5500160f9c08d804f05021d1c1908f3b1ba2025c0da86330af2344205dc11b000a01bc38e800909ea008c1f48a5500162144027820d023a012c15f8291110a233c46b407d89ea001403780090ca6008c1f48a550016214467183e70236013c05e850d0b1e060c0c0874705e605142fa85ff050e21c42e9859305820b4403e871d01c901f6548812d15760392004c11b0012013e27a8b7a802323dc4794009800a046c27a86531f0a02b400485c7002240d40f681ad0e860c843188c050fe2)) (q (ReplayFast.packedGroup 6 0x20c02788310b7a170442285e300120a22041c08304d2063c0024087810a05840418337010e063c066408785ee02243288eaa810b1bf40448083010a021c4048bf50b822112044c08904d20d7c1478b5a81130a4c042808705222344041826918fa1e4437e8bf510da1d444618089009e002445d87d3115d0a4e1348293051f1dec3c9828e852709a41488293106e0a6c2eb85e10c761e4437e87510b1a020c0428089010e232c4898867001222ac266889c8537022404385ae852320c42e3883705221e443bc8083009e0a4c0c788ba852702240438c34847316fc41b4083810609a463e884504d2020c2e38cd9106d020e407879105360a4c0b0902910621b9c04180870ffa16f436c823882c32064360816085271e443bc829310622d6c1af85c1158e09a417c87fd0b7a211414485e285370a6c155879085271d4414942ab85ea19543a880091f4a0a4a153c30b1d050a6e3c8829b009e0862149c08501120a4a14dc6fd010a021c4028d2d10110a4e40c84cb10450a46134828f81f218fa144c4e9104509fe0c5807084e71d4c2678c8a84d309a4139884084fb13e461c42738256128c40c81610d861ce403883fb103d05862778085010607140b042718b760d7a134c1c904d109ae2bf8aec84d3047445f41b9961a3ccc09d83db151506ce2de8269037206cc2ea83650366027c13589831172192c32689650012256a135c26b12ca192c3fc896284d71f9c23988b90c923e2c1af42698b7a06cc588426586262c7a12fc4f51ee1097618d8b4883eb1a2426181f503ee2c844e583a0849f2d2c45382ee8477422412642338646071a115c6b5128e0ef46264229919e01c210cc1c90025085677883391e0108460f68c73155108360c78a22841714ec1614205802221747b381b90311069e0d381a505e23e1a100c3cf01c107ae7b5818d002104ae08b81e2824b01c4092812b1ac1078e03881df831a027a0ecc9d700e1075601a8a5083a708243ca824c83a309340238a60839f26d41af41c9831a01c20e2c10300e103ce0798070836b013c0e14199965638ec49840f998c2013c07c8e151266066207cce1501f212645d581999f5e248207cc0f918c1032e17b87530e86322c0be80ca81f316e470a80f9036a11cc2f18d4506ca305c21d81991f5e121a0ccc5cb07e22a3207cc473038a11cc31b80f9182a120471d81c881f313d4239863703b611f471d890b033224ac1c1859101f1066632481b50331072623984390fce305434583651242121c7768932838b22845d58c15124106d67f681b389da027a0d8c4f9036219c429941b189f2391c32781b10bda27fc71d859f1e8a1c045a480ad114a33ec57e81c303662c3c08b88870b820f440d68b0307b625a40da879112d60d7c4418fab05a106d653c835e836306c43318e3b0c9e045c2e083d11aba2c0a0d9c4f90b3e32e4522885d0c2e2c3c31c85c10f2229e482f41b18c9e3d1427c8e470b3e348c08b8b4913fe0f441fc85cb09f238ec05680ab0b8214cc1f88675170600bc0168b29059207b46988800835b2fe45ce81fb03f2381a0d5c6411109066e3b48387012a195a0ccc5b91599064e17c80a31f4901de1f6807717ad06260818960830f0a8c0384179960a245207fc44101fd05b633d89d282d332ec10c41678c321f7204ec6170139059627a833282c72b0c42a415d916a3be2045c08b1a81056604783e4829711e464e4149944a2b3a06fc56707ee2a0204fc06b019a04745368967002627e408882c514ce163453481d70291004e08e8a6d019a052c0098a67060a027a009c59b00d6033417c80670026028c035401380d6033408e8a3105f220540098a811f4a0fdc2598544802701ac06682f9102a138c08e88f112ce29b40a58a31093601b453486170c721e5c36e87910e6e183c19b8227104e20ac0db8567034608040ff81d503a2056452084b30c8a28dc5078dab01ae0e9c14d836d06ce09cc5ab86ed01be004a0acc06b1c9e03320a5c58d023a29b406685c714de31f43cb806b05f2299c2df86fb06bd047647885930b3e01ac06682f9023a3e7c0ac80670295056633d81f303c1052e03580cd0b26167c518896700da04747cf8a6913f2075c30682f9080a362433384fb060d052619f814184c6000208ec0cd0f7601aa071c2fd1675033667f8a1e81772c646bb406b817629a40028a6d136616642cf8a671462259c29d86d70ec61c440358a4e817700142c98a6c80d7188c60840059366038c53480bb14ce16f4035835f019a192430b8821207606dc0028b6e817702ec035c5c100d502ee03580e314d2185c4d9835f0c9216ec08e903b09c62dbc05d8aea823b038c534835f0a7e183c03586171366166c0a08a3101de18e43c88797023a1c941b089f912ce419c527414186be01ac0718a690c2e26cc2cd8141023a1e445968638828328c4307806b01c629a431b8361166227e44b38fb70cf6223452784a9074e075c3f9411d8ef21bf429f85bb0c92185c3038a0b023a3bcc10282d90dde16b409d813f085a0f6c57f8a5a80d729bc32380e314d2185c4d9814114ce16f4035903b06ca3a645b780091b4a03320a0ca6f0c8e038c5348617136605040ac835f029216ec0a5903a82b329bc53486170b3628c431d878f0e823e2c52d8a4f165a373a071c5c70b1a259c4d98a6714de) (ReplayFast.packedGroup 6 0x11427a864f0c1e18dc042810710a201441c18e3b0966022c220801506360cf40a6811f02ae3a42045c0510ac6022c33986310029028e10e82210056241a00ac6370029022e0228e3b0c6e01441c184b30c1e193c08380850c06022c7ea8aff07e604f2045c63700a213d471b838b0c1e21445bb8b430029014630784f5008a18dc0428e3b0ad217f42f8816500a2022c33b80a3014e3a52051c0a3014e41ea051c5690a82151c08386371c3207bc73480f3023d022e7b8864f062e0cf41188785030e036420140519c7612b2022c4f3018e0b8201ec051008a00f42b3808b047e08ea045c0450146183c44c88c10ccd014601e85670cca090c201404580a2028c058803d0ace1634027860f02a6032c06680450b9a084405a808b09ea2ddc2e587ad1ed102d6051803d0ace183c27d87ad0805022e045827906be083416b818f0de9022e31880b5011635741fe40b58c620ba2022c04f0b3202c401e80510196159c0de81bf0b36011427a8b771f1e02d466484831686311c07f82c9020e047a07fc4f5020203fc5c28aa3020230ec038404582a602c402780cb008a2842065c05102a6028c2cd85990162013c17b8009019603e40b6829b095105b628b8c7b05923c7a0a9c5990162013c62f4051807a02c42c6867b0b320b04000812500a22572092c04f19fd037e50081d712dd00f601e8599016206ec0278c5f00a708640a2403d824a1634029803d01be09341238665041e2ce41ff412580a6246406fcd4f07fe0fb480040538b3616642c6804f00a615a42fe89b901be12c434540df80a60a5c2cd88690b32163402784b1146e257c4468aed1641014e2cd80df10d200f42cc858d0162013c1fb83f309623ee42378d6f0d72065402940df8146183c7f283f71afe199a01ec0df032616640928f2b0b36013c06f888d01620b0401e85c1048e2a7448b403d8b36089c2a885990162037c16081251e56013c446858d02da37ac01e870b0cca2a4c201403d9d6e00040cb803d1b4237740a941938b320494795859b009e2234058886905823684083811f026601c2092c59b0b32093a06fc59b0b32013c258859b01be19945e480df0cca166c2c68c650b3202c40c9812512be065616487ae8327348c2cc804f0b363cac44686310b1a319430785510326257c51b868916a220942b1838b1a2206541cb87bf01322d2419485151809064e6918b2117fa31fc14e8247180a026428a8b48824b1664027859b1e5622342e686310146163430788a51641037e79586310b9a028c30787870b8208941224045925a027c2808a1d008a2822029c053145902c612f82a703b202c4618809915ca1eac54040b184be32ec05882651d0502c612f859b016216342cc82f9009e183c06080af0836028c0c989270cce01ec06f8211053212c44468e83146e0a7c0924299867e1fac17e8a39065e28ea12fc59910ed081e13084171289076617c8974824b041c09240b18c1e097c058415984a60ad2058c1930c1e17042e6864f197616642e5829906320c443398225186102a61af89b70b7602a41af864901f222e2054c04f09da01aa053ce73002d014667889ee802f166417182e10c9e18c430780a7002e15943018fb7160a110c2c685cd18e62d8c17380a8802f013c2e682e10b3622342c6801700a218c4632864f0c1e041c05885630ff60762058c211146e2c844af40a985f61e1a00bc59b002e02a42cd886900a217045a480af1e2601445a480af0152166c43485c10ad23edc7b440a98b36388a053c59b0c62193c30786010bfe02a436780810ad2029c41240a98b3618c4027858d0162159c307860105be01347db805105c2223432785cd1fce02a45a480af0b823da2092c12512bd02c602782e10b36223430085ff0c9e183c2c686310b9a3f9c10380a9999a0562028c6310b36163463282e10b9a193c30780b101560ca460285150302229415d80a90bfe0204177856700a228dc4eb88e885df17fc103c8250ad1020610380810ad10ba6194903918090b9e02786310b823e9c645831f169200247b942e3809e0b842cd84a885c30e1c02782e10fce166c2cc84b080a3014416f42e18b82172c7108f8c85bf193c3f642dd85b21e4430386d10bc60cd216cc2d90c7e18ec30b861918fa03e42df8b9885b318ec2e38a5281e3053c68f808881a3183c078408381060342169c083170d05560418154859f020c25c42cb81061bc2161c0831f990ad6041901e812f107404b42ad855a154431b85bf0b410ab62a8805714760d7c63e8a790f210aae3ec8cfa816702cc0f64273815e146c62840cb809e0bdc575827301950a6e307879e853339cc2a94293825619041a2428f8c821faa0e8c86903a108967ed8d49044909a615e831704d10a265328289051e015c2cf8a62851f28bc2ce8a62851328bc144859b051e29740888e73036626c2147c04f00ae013c2e385c1036306c414c810685130a3c1448a5d1e4a171c52f861719b21e442e0835f0b720a4681d84e312090a3e31b85c1014a0512144c59b145d09a63148677056a2bb45d7424f809e12c211dc5b507f908be3e89031045e3aa208fc4ad023d08e611d8f6082c3053c7fd85e51a95054674b85fd0b6d02260a8814f0032093a043c09910c5021671d81da8107022413480830f22336411c4083810e021404482690ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x5d4235813c8297106c3d8413d9a4e339c5f88cb70272102c12981f9058504ee097860f0cc61834308813b027a00842bf8c7f0b1609140a582d1010e072c5e9846b19ce07ec5f8414b994211ac64a413d8c1a25bc087813d02961844043856d0c721e5c3928151130a262429d8bd308d615c20a8c611010e043c09e856d0c721e4439b83fb00e1052e3078968827b183c2df85c70b2a15fc02b89690c1a184409e8987134213bc23b413d8bca17b4308811105760bf43b3898902ce268a09dc60f0c1a184409d85bf0b8e16542bf8057004226344c88981131e264c1b58eec8277258c306860f0b42016c0978663004231fc2c582450f9a0f4409d8bd5193632846438c85192a324c06781750816248c8228b6a8277183c0ea4139819e035c5f0412f8cc211cc29887f4823f06cc161404188f23d8a010c04100422f540fc8c80804307ec010404197c2321c0fb8ca8807300e45f6804117a904662578bfa807300ec01c8c928147002405140f18c1a0b2447f813301e21b8c59440ff8c1e17b4331860d19f2341c6eb86a081e3314c0978be481cb0b4460e40e3891233e2063c6a119f1015e02b8a350b26031a05ccd81025e396202bc0c71052039407f822700ae187405c833705f2038c29f891d145e03c45198b370b7232fc41a87a1157a2ed425e895f0cfe05dc4da81a0817302e4071c11906bd02e6071895f0ee202e46d489f081c7031c2cc8a330c12046407288291ace1b4205cc0570c3a046407f80e5018e16645198b370a760d7c2dc8ba301722ed410180e2817302e45da411980ae031c07f8651023209f40e4811d018d046608f8119142d047e4af827f0ca203fc2b58a17018e16640958c3905f207840e88c7f0355046606385990d9a046419b80ff01ca199417b823d145a281c05c9053145e0fb40a84119818e19447e48cfe81ff031c2cc80e5105228cc4af820b135503c62cc80c680af28ec063859900ad03960638dc309de18ac51540c79472031c07282ad1465039602780c79b8628e407280c70c0e20a416c87910da209c44d540c781e2031c51940f181ca28e430388290aa2015c16c878f0f263cfc6e186bf0b722d845b489fd145903960728a33147203c41568df481e303943948a3901ca28cc156809f147203c4516896d161503c651c80e5135628cc15681b281cb28e4072804f0b82089c16c878f1e7e1e443a887370a8628ec6e180ff01e23f945ef80ef06ca28ac225841f085a2fac51740ff809e027c2e08a3b05b21e3c79f8009110228ba078c04f013e170451d8aa5140e0f6c1f68119145d039602789ab018f027c058897c810f17041af8087018e0b643c88e990675031e2e080c7019702a401e8016818f170404380c5800a02a46338012816b0a1c75340a7891e2a52043ce3b0c0e021c16c8791009e029c2e0890913be066436840a7809e0b643c880871c7617043e38d091dcd021e38080a70b9a172c2e08b551c76021c06140a9800a0512042c0850c62029e0028138811314ec29f8bb2810b3a6431488b3010a022401e8a74811318a44b786310c5e29ec06f8a010d5a000416082f90b82073a042c629137618c43178a7b01be25bc52b8613010a1d2c3aa86d714ea17042cd835f0aea28e2042c6291376170482d835e80a31f441178dd51bc5001602880b1000900561af80a91b522692002c5c101f2001405a8ae700a2021404480171212171c5618639117200543c8408997be13ec0cf8387113502162e08051160a021448a837e810b02d402880850c1e001405385650111029e0538050816b170402880850c1e001417a8311109a05744ea408b8c960b32044cb050c9e27840c287fe810b014402785c10b9a17d404282f513aa3ce410f802b02c2375c07240858c2603e431c879100a20b8474c86310c5e00145738015153d018620e867680a3170404480050cd201441d682890c96181c03082d91ce61e4404f84e50f8e1b42030c0050112171c042866900a20eb41448111154e03e431c809f0f221d440308a0c8113171c0d88050810b001417a8311170202142e8902d0b9e27540be80f0810b2e0418882f5000a17044ea80850112053c0158f40810b00145c085c101f227543348051075a0a24325817d100633ec088879b0f8e2072030c0e714a101462e38222808b193c43783f0800b18dc00280450a2a014440d85c10ce2171c5a485a109e610e4308864f08ba29ac4354051810a198c02284f5000a002428a85c100c22dec5bb8e3b066e19c45a480970b8e05bc062891101f2225c31b864f020e12b4028876b1c3e37f47128e331c822dcc71e825902e610240aa808b056902160228005001214542e0806101f2225c71d86371a96041c25680511879018617c8cdf169217346188fdf1ea501162e08009008a13d47b884dd0bd617940b284db0cee0c6454e8c30808b13d40308009100604440028b131c76136c3e3804480c3171c40180090222001471d813b09ea1f1c07c8aa70c721e443bc86fd1626011440e84d9178e2c8c37b83db15ae27ac2d4404588723a6422740159586181c1af80a90b7614fc4d289a7135e01844d64005808a38ec31b84ad008a005471d8e990c1e18dc32784f51ee21e1c04288510d562e5c0288005011626b40a589ae811740dc1af40519d323d9c3e7905e802b183c27a8f71002e) (ReplayFast.packedGroup 6 0x2d406380cf1f16003c02b804f014e163456189f50c71033e05a80c700ae013c053858d158618e41b280cf016a16347dc8567206a18dc063804f1d32015c05383ed0ade349443481f50d12092c5a8894d046a22e2067c00f0f221e3c39b8f3f010e107c52088811495031e05a80cf0b1a031c2a18bdf1f6e0e9c2b38637009e13ec2418057058a12c443e40cf816a031c06784fb06fe404c6f340cf816a031c1708b44818f00f405ac11100e701cc052c03713f5028e3c88097801e181c045409180062142039c057000604444fd8073000a29dc27c885110722832039c00514ee31f43c88737013e12543a88839141a0024598800f152e290a031cff702f6136a02dc7eb00ad011e001804680b3111c02b40479b4e3d12020c36b00ad003e00780708073000c5dd400f801e062c50e400f807207240078a6305b21e443b2809f00820d7c02785bf201101060078a63000a299401c89b10392027c30a804f14ba32244b2403b800634d201cc00303c60be40078a6305b21e440588a5d09f229e45ac400f83c600e440680570256128c15e859304d22594007810700da12346aa820115d224da01cc03b14c6044452e80b1136227dc0238a3f009e027c0028a650c8e186c2cd8fd70b760d7c24586390f2e1c9436e87910e6e015c5b789650b7e297c81a829503ae282417a803900b23f940db81c103fa07fc02682370082376a02cc3650bbe112a023c00514ca2cc42c68a0914be0a544b2403b825611cc01d8057008e128c4fb8071147e29346c583fb022a1cfc4b286bd156d011e0e4811c80770eb401d8288808331f43cb87250c2a0ecc2bb403b825612942538071147e027c3b68a4c804318dc01085c1014900863348037022200840a24037851a044401b8a2080731534015821b050e02d47f88842806f0a340a285c1051a044453b8303065d00862e08ad48007000c30786630042011c0e18aef034a3462010c037004218343088cb8806f18440838663006e0934010860f0c1a0392010c611010e008427e8039125a343a01cc039000619845e4403980722cbc61e802109fa18440438661125a14dc3e5403987ae000a01bc20900050086010860d0c2212b401c80210076010401b861108923d345204041965e30f47a6809e8077184401d8f4d0082290201dc00307aa348201cc0210c22015c053819d006f34ec449809e80431984299400b8776015a001c03700b619842f5800309be002c33a8183097d002e001860d0cc60d0c04b8cfd11fe0b2402c8d0119ba33e4000840703f2020a001c10f0006016c048841d004214542e680c31c7600e4306861101b60fcc25683d880070084087859500b6002c1f68002801700dc0878595040e002c010805b00c6143401d406380b6025c27e85e50bda198c3068d6f0686060415d82c101fd00ee04b810f0cc217942f686630686018c07882b301c50086048805b083a17b433180210286145c25f8a990302043c33080970c1e17942f686630c1a0aac1a180630576031a010c3db00b6107401b80970c1e17b4331860d0c22021c2e0867507e20bb417f8ae5004209144cf89a105a2220a01bc05b011a05f401b84d7097e17046368b48806f300c01b866100e6025c0108365006e080c087859500b6184420e80a30076021c13b40a3821e170402d817d006e1f1413083d10cc217ac29b88d30d1a028a039d08507fd00ee307860d134229fc4cf403780b605f408785e90b2a198430785ed0cc617ac2db800305d600dc01d805b09fa198c5ea824500e500de01b810f0bd2165402d85b7000605f40678663048a025c010810f07a2016c27e86610c1a184429b807312de260c64f40cf8cc617b417586610c1e17ac01dc6cd1d2e3d0a01bc0590cc617b408780390bd2025c2ca805b0b6e000c175817d075a00dc067803b021a32dc65e8cb10812095416781730d623122086c10f075a016c27e860f03f2094c5c9839d044e1a5c0e1901d04ea0cdc0398b748077043c01c85e9012e165402d85b700060eb46778ce719c2331c654840904ae0b3c0b986b1189d00de01b803b021a30ba04bc039021e0eb402d84fd0cc616540d186ad18fe09140398bd51936321c64a8c6f190a323402c840904a20a8414e8c45191e05cc16740738c1e183430882d1010e01ca01cc039021e0f2c5fd8bf70cc2198c30686110a6e14b404b83431fa60e4a04bc10f0796198429b809700b501ce49681ca8073043c1e383cb0b2a033c1d6860f0c1a18440a5858b1d260bfc01c802100e61a643838119133a198429b4119821e0eb469d8e851a6d043e08f810f00ae04641dc83c11a4d047e087805702322c2468e4119821e015c5fb83b507762fc45848bec80b70464067805900b604bc330860f0bca18342f5813919e6340c2988d3b1a86318c83482c50542102c3588d150cee330426d817704aa2de430281f9023d04e6330860d0c2214cc256411982320eb402d812f0c1a18445f08bf718022f345fd813908160f2c5f8805f095a1ac45f2852317a241a4214817117d21cac12a82ca823304bc087c60d0c2227b408c80570c1a18442578d2a80b704bc09d81a300b63d1c3078a51021e1844043813d0ece296209ec5e50bda0bf415d811080b7183c09d82ff0296070c11381a300b634fc6008cf51a5e330c12983b7081207e4379405b80b6)) (q (ReplayFast.packedGroup 6 0x3c0478005154a0fb406640218b7e00160298005011a022a002c00f00a6023401080050049014e029802101620b643c88799011a3a64002860706be028c03789ad013e166c02b81e7135d028e1af8853114626f2029c053011b013c0104015801a0052045c021001a10e40f4868a8043028c010800500260234045800f14ee372c236408d80420014046800f011713a44e6808a811b02340048b76811b03e4010800500262d9404687c70f8201aa046c0050152022c0518439016e023405a82d90f2e1c9402b801314a20d7c39e8a710012152c5a180fe81530034051c021000a1f1c16c879100262d947738a4280430084002808b802629da010c2db013e042c007865300420be427a80628043004c45b4005819602a404380050042022c27b8b550b9638ec06787011bf2350417d408b8196004c0624017811604240ac80a3002e02a20acc5c101450446007810b8a0224b2084c03d0115039e2458bbf0f221d4439b8678819b220400740a392e2028c57d89628147027c027808b802625a203bc59b002900d63e1800e8027004c05180e7022200d42a886370116033400481090b8216fc03b89e50b4101de27a86511206311c7448bd70c7a01dc5518fa30be2030409d82ba819b004c07380a3006a170400780cd05b21e3c79f87910ea2220452c81b9011d028e07382d9006a154431b84f90b7e051c2e0800f0146196452985a10a6e0f441fc83db0d0e1e3c79f87910ea219ac2628a588213085c80b40138222039c328803501aa004c08582d90f1e3cfc0b4800f1102004c00282d90f221d4404740e785b21e5c01a835f0df60b643c8835f0b7200d432482f901f21f0453c80cc811f28540738a5881170b643c78f3f006a02340478fad0b821c04423880b10223ac4492403582ca05840458111000a154401a85bd03660c141af84f9153614dc2f181091b1a055e274800e8213055c55c837a806b05841af85bf02ca04244d68d8d001e003402b815905b21e3c3a089b7058e00d2084c15902ca191c16c87911dce155408489ae82b305642a882d90f221d944d6816706ca16fc7c589b7001e309c5e1815c82cf0b643c887650aba14ec2df89b682b3059416c8d8d001e05644d74165811600144de808b02c20b643c885bd0eca00142a881cb06be309c2df8a7c82c3022c16c87910eca00142a881dd0396185416c87910b72192414841458bf2051208ec4d9001d025e236800e8117022c29181b3031e26a2045c0970aa2027c17d84f9011602843e3408b812e0bec16c87910c0e047404540a381460b6204bc5510042025a0aec7370926079204bc009012e003a0acc78f1e7e212204bc09705b21e3c79f89bd109226ba04bc00905b21e442de80968117022c007415792120b72075cc070976101407580d302b1054e004800e81ab13e406a41519e1e3c242608e8a822b166408b864119f6129c02b84a30a9204540a8859311bd05460e18107017608144624115910e04520a6c18911a9052e51b83d900ad031e00d8019003a031c14584430095011671d800e8007000c02241498006352a0a2c0030bb9050e00189c0827b000c3b5413b80063f9a09cc003158904be00182a4823f000c813411d8006332a08dc0030679046600187fa822b000c722411380062f3a087c003055d0436001904881ff000c58a40e38006370206ec00314e503560018f6e8173000c0d740a580063d12034c0030351018e00186668097000c301400d8b3e166c00680b900960014052404b801a3ebc05c8111175a012c3cd8941001e0e0427d80690c72018c3c840b980e200347d780b90096003c06a85c7058a1ab4000818d029103560c680d4814b044405240d594162b3c5c883571761033e0018e4281733ebc05c8b3118bd02e600184fb001a0444428859b006e2b2c0c78aa080c71d441fc83db098a2942025c59500960e0408d404b861200341c087c30b36000c025865301aa11b4031867110d5018e00186530c6a21aa012c2d90f1e3cfc04f80dd11022962006c003070213ec05c840106121da40718209004a1be42508071094a026c1fc803d019e1d140068379038e035407680ff0592048c8248631021a0f9c00485d900c602f456e410d8a2e31ec73540ff800640a44288ae503c1033e05c830904120e0427d80250df2128403884a5013600ac62c85f91c9e000c2fc803d059217740e688b71286147462f40a180062fca012c025070213ec1fc87690b7e2bca012c00301720c2404c809b09f60e0420083f90ca630543e184390e660ddc1f384a114e600c40128e4f05920284193806281730e042cd80b90f860c247c58faf0ca6035406787e10bb1033e001804b0c62171c43540b98172134460940b9817201c44ff81de8173000c1848209070213ec20083f907d6012c0a583d9094216c4071865106aa180c318851700e21f8462c80cf160a166c0f58c7b017103c62cd81c281cb000c6ef40e38c022d0c025811280c710e47d1806308da3bac0a640cf8dc6048421e845e818f006c00e854e814f13d40074015816a163405a80cf007a031c0438057009e029c3038ad90c721e443cb8725013e0d7c07184e70029038e273894c819f02d401e80b50b1a033c7f28fb7074e031c04381b700ae013c0538ac30c721e5c36e903500d6038c4b88a7d1406075c3f281fe81c7) (ReplayFast.packedGroup 6 0x2ddc21c84651eda015c271800900860b145e487af0fd63e5c114400989d2003c0628551004600340188b77087211947b6805709c62f2400482c90f5e1fac0af8f97118900262718023001a2f2421c86530012037411980c500622ddc2328f6d00ae035480780cd04560e2449480fe8013031402a80310046033c06284e30cb2027401e800502ae00dc067853309fa19ac3d98765120a00243fb403d809e0312018c4e902a5008e2778052801325e41af40038112000c004805d0b3e171c632805d0b320224001804b0b8219d4011859f006200f402a80610c8201a403ac0570386388c09680ba80d3190402b87eb0e3a0ff2030c05d0c52022401e8c5680bb012c2e3803d0112098c03c404b8062015402585c10cee2edc02e80848097012c01e808900c218a43208c5680c300f404482c080971704018805500960214314805d85c20182025c04b0112000c32786b700ba02ac569807b00ea01a42cd80d1010208a203ac0310b8e01d203dc0310b8e0b8403480758b3e319404c8f5680d300c402a806186be021c01c405d80c2023a025c03d0b8e0154327817d0b8219c4025859901cd00f604488bd000500e603480048063170401886310c5201340014031807a022400182f70c9e3e942ab800900ba00e42e38031048a40047a9820307ee026c1fa807b06c609e4632859f00e9023e02a85188113015410c407b80f6375c5a4407b8cee0c945a4407586be003c32580cf000a02240b180a9118e2222025c14f0d5203ec0254069819a1fba02ec03d05ee337a001c05d0c52015400180750c9e171c2cc80690b82031c4e8859f00ae319403d80950c9e023a04cc0570b32190444f80110fd501a602a805d00ea000c4e885c10b8e18a42cc864f01323d5c356817f113e01c4467845300d2221446d406985fe1b3409780690515026615f80038b8e0174314859f18ca37242cb807501321704001812b0c8216643dd8c9707f200460e1805720662ba4467801101750266057825d1ac5023e071838c80973e4c025407580ba18a427a8d23011e01d4055812b0132171c2cc85c100aa028408984db0cea0a4a050c4390955023e04782fb029102662cf805c811f01742cf805d09ea193c61c8629011e17042e5859900aa348c2e680a101861e8c04c83ff0806091c67186cd00d22e3a050c4f50c9e30e477482bf09563d5a04ac28f146d023e2e0805d0c5204e421c816f115a006c21f859909ea0524120859f071a100a02ec5c70d5a171c047802900b9023e2e085c7019e0d7c051853f00d601bc01280cb0c4a09ec2dd808f1166014c2d5877b0e9e10bc03b408f8b8e003417085a080f3171c02ec0cf0582037c0004055822a01dc2e081170a920454027800506be14f453c87710b8e033c31185710732015c1e88a8d019a24e2018c2f7007a337c00486cd05fe069c04a803101360b52026c03b0067039c014ccbb00520354741900501320aaa014c013009a015c17c807109662234033808b020e35840368020802740a40268029006639cc28b808f05f23e9417c80b10d26004c4e74033809a00a4814800f05f20cdc11384f71d56028440b8033016e017418a8761097e21a4091826d0d2641a414e8f7d181203aa014d02905f2015427b8eab0142205c048802880bb01e420b8769171500a61af804d0aa600a400782f9066e089c8028e0101d221a41f884bb080a179c129805d07ba034c60382b480ab40a4007804d05f202c42a982670d3e16842e385c909f602440318fbd005240144ab886904d9013602a80f906be041402682130b7e0be47f581d3001a041c04581ad0041015607c835f009a08fc084805504750426026823f01623e0a026c0f906be0be40508cbb01620924122804d07ea1b345e0410581f20d7c0588c310132042411d40f98162001417c8105186203e47a94105820a02fc20b841d022233ec085411180121f22085c1051d060bf42e580b1000a1f5c2ca80cf0f6e02740478f9b006d04261c28f82820b16542d18cbb20b23a0a07cc203020903be0278005800a29d2044c0050111037e00280de81cf001462f40cf800a29ea066c00505a1032e0028b9e818b001446640b5800a1dfa054c0050991028e0028b16811f00145bc408d800a24ea045c0051971021e0028b7c80ef001452b4073800a289a037c005142501ae0028a0080a700145244037800a2a0a012c00513750086002896e802f10e400740158caa0a04025401390d208e2002c021000a009400a8017002629dc5288037001e051c0b488b6806f0b643c88751002613a42828469098e0bf409f847a804300f401240178b82001200ac0250042001400b8013002a021c01b807714e220cc4fd8a770daa0a545064037804a0014328800f006e013c04f8021000a1944012800f006e40d400a8087002e18dc0888a0314fa075c00080b1058100de009807313f6003401b80871486035453b80e7013d0096012801314a2014c0068087148629dc2778c4108f2191c5e188b880a700940108222804b001401085430b82013c03589550f221cdc0128fe50b362f7c077836500ae3a64029806f15f628f2037c7e30896003c216863c80a7292c7c48a58804b013c0358077000a00842e089550f1e3cfc0128009060a003c440830c804b00142e08021009e25543c78f3f0f221d440358aa507da))) (q (q (ReplayFast.packedGroup 6 0xe94055802b0006030c28f814b1716003409082bb00de005c22a89d7004500de0108003015602b404e802b024e01ac01b82a30195003600680751b62026c6db4075810a0264797404f89fe027a00fc01f009e2c8200fc6450742025400f4011802201d206ac0110e410016372800481a71e2c00240cf80223efa066c0111201032e0088488818f3d5c00240c3802237ca05dc0111b7902e60088fa2816b129c00240b38c5a0012058c4a5000902a60088878814f00444bd40a580222862051c011066102860088b34813b004419540938022288a048c01112b902360088a208117190400240898c86001203dc011135101de0088b3c80e7128c002406f817202ca035c011057d01960088a1a801f003c03d84151fed01760028011050a00ac31681ed056e374c6df405980e2004c02c8d9f026e04cc4588f1b1c5a001c076805b21261a9435886e3014a02fc04b8b251ed9016602c8f1b026204d473387051c5901660028059094a017405d81071c59017610487050d62030a02cc84f1f8201fc71680190156048405d4053802228a201ace23109e00d2004c00903c5013e04d83a0809700fc714808f1c590116711807f1f8238a471680af003a015c1d28e2a8023001400980110256041c255809109f22f2406385931c5a2a2401dcd55013238aa008c00502561904002812b0076115c252862b00423ee40088869008a0ae41f980ab1a1a000c6a380fd01a200c2022c005025600ec22b82f900961e9a008c0450021012e002803b025612947118122808b001401d82f90b322b8c41e4011800a164c01d803f0256129422c8599002100ee002812b094a034c002803b006a164c0958641094a18ac00183ab00b61a941d483a7017e00b475280d48077001409584a50b261d341d3864100b500e67dc8eff011e3c0a011c0231b8e2522011c505004500de6cb8f05012a02247808fb91dfd00ce0368d9a805300142c983a88047140449a40218b260012009c59f000900367968f31012a36d2004c62b000b00140278033001a01cc004800500420e1c053806900c200340cd80e4801300240028021001a01740cd4009814201bc03b83011955001601180050c12000c01b8009001a01dc03980a30c3e13f455e400d801a0084009858d0b7e002401c835e801b00a4006817900750036006804f0042166c80c403b804200340cf8021001a013c2b3859b09621182018c017016100362d0800d0041009605e8fa08043041c04580211d32008c25681db187e02d4032808c8043013c0108029004a070c0668ffd0122148c27c8107183e384408d8e0d1c12045c06b83cb013a383c395805f08120b4a012c009004200a4012807705ea000c01b80311166008c0e1804f0682027a012c031004200a40da8031007601140db80250b1a001201dc031116600840148023019e014c025803a80a7033c00180370c8e00c40db80231a0a0012025c0210052000c01b88b30046013c552809f015201aa022c021005203c4018403b86be032c4644031800600dc018809f00a6008c02580768063000c0278031004202440838e0a804b014c011888d00b100860398cff00a600840118045001201dc2178fed193100860398cff007600241b288b30046013c0028025004201147ac865b01261ba43ef401180221ac454840d5814a054404789dc81a704ac3208209109e01fc7e080ab068e00647fd8a9081a302944ee80991e2e3a342608f10818b03146cc80991e0d031602b808f1b35029e053806b07f1030e6f48e8f02b638b205bc0851b35029605b8f188123024406180c501aa0244027808b040a070c05286651792031c2c98eb51aee2a2404c8eb2818f190409540a5814a031604880c300c219743278091018a01fc65a8532818b022c09586410245030e6dd808a81230034315804f0b4216fc315835f009e001401484f7004a030c048806e8187355c3bd874b09a6008205dc1291ccd02de78e84c11d1d02c6034811c806300c406640a9921a1874058405d804201cc02e80030062009405486d7016316fc06740a98c1200dc32380230e32002436440458c8e192c0228036814733ec67f40a1800600da04ec3ad0855015e1d7805681370ed402b4099876e015a04ac3b900ad023e1de805681130efc02b406d80da015a043c49100ad02161e0805681030e6402b400f89b6003a03dc4df001d01e6270800e80d70fb4007406989e6003a030c653001d013606c8272809713ac07a4043937e24ba01dc003006301340148073006e01bc1808043105e191c01180090da21ecc01880770c3e1a1c7cd4031808620bc01b86470052008c36887b300e60c0404f866f00ed008e0258659000600dc01d8029004a16f4002804f0b36027c240802307da3e2c7c6836500ee176c0294023807600a40128003006e16f4002804f013e008c32c859b09020184297858d019e187402b800f00622cc417a830500a601ac06f866b06861ed417e875511522162030c003006e00ec01480250b7a00142c680cf0c3a013c04f80230eb100ee039803b004a16f402ec125000900ee00180370096039c0a3803b0061012e1af85bb0b72009400280438052013c0734031801e00c401480250b7a001401ec04f03c500c632c806f00e60c0482980768047140c03b4009818a03bc274800f018a1544011800d0062) (ReplayFast.packedGroup 5 0x47a00ac03d1f9e09aa008c0010166004400a80bf01aa0062003c021000d006608c82b080230514000400f8502000406080d501a5001e0098001002e002c25580b3001e001c008802b005e0a0c1d3858300b6114409d4007801612ac0078001002e001c2a880b3017a03041d480190b8a04f200cc00b0aa2016c81982288023002c255800f00b2000400b80b303da004415b80d30502035400c83a90189004600081ed0036051400584ab001e005c003855101661ac400e802d01ee050c02e83a717b6004402d401d8d62048484980bf012e0ea402d8b4701a1006e00584ab002e00741d3838900b5006600580070aa240cc1148017800202cc03f8fc1015a02ac00d801903da04842c1806b0561003e2fc865d024601340214007807a004c038800700ee064404f4007801612ac538800f014e0194050806d0102140c00383ab11be00d46cd400f801612ac00080b3004e0eac0128061002e01a409d8baf0172003c17286b10219009e00584ab14e2009c0148191171900a6040804f0a0600c401a899b0eb600ca013c19113362e340368081000f368c0708f168003004c0008021004e000400589db00b21d7474a8d5b018a001c01483f3152100a60688078804f0e9c1d4802d017e049a000c00b000202c40138869109e01fc7e08035015600647528a90804f00840058001016208a43a68459001b0e9c02d400180260004255800a80030084006800b016a015400089c70752033401c8d968003002c039802701e6291400680b5000200a403e8f01006e0502014c00b00e6243a000c00b00e6009c0798a45016a00a4000803783ae0532014c86903e608b402882471ecd009e0058073020e02d4022800b00e6041c0068e2700aa02d406683a9004500360058073020e02d402a800d008a35540258055001601cc0068107016a0114011c03b00b1003668780f306060714052400b8026002c04485ef008d002e0138869001a031c010808900b20324059809b00162a4c01f80ad1a8e02ec78b821503e2008c205852702d6000412d80a902a9002e04d800b1e0e00dc0144027804201ba006c021018e00f4009808901663bd44f6903500b23c54204802700be015c7868a930092003405d81c71e0a36bc041406f804e0162035c2810145009e0358027007e02dc78a406b80d6002c0428d9880d73c340478da0806f026c78384191e1e149c04f4027813602646d040239e02026c782400d80363f0400680230436006c013802b04de02bc0178021074a16dc0a583f301b5008e01080031ba1003601080af005e0e94006803d1f9e052a006c4fb0a6e006c0178027006e2d0c05980af0042)) (q (ReplayFast.packedGroup 3 0x21c00580670d0a36ac031884b07ee353a005c00900e20294043856b0cca0194083808102062a2471e400781020192000c08b0001001600180528003000c0058007016a008400b800f00b600040078007001602d40108017007a40cc01140018002001c002800d0299003e003800b016a008400b812307520e9c4dc800f021e0042006c001000e002c05a8021002e048c0598019002a0034154811f00b5003600a8007001602d40108017007a221417f800c802b001c000800b016a008400b803d000a212c00a40198016001c05a8021002e04041144015802a2212007c001000e002c05a8021002e048c05983a9001e) (q (ReplayFast.packedGroup 2 0x232000c02101260014004853b01220294020800300f616f406785610ec61c442a881c30c3a15c42b9838f039a01c404380011d7a2ba400f4003800600f400385bf0016024a003c35f0026014c0108093001202340528041100e1d8c388853d0c3a001c2b8400b801201c40468091014a0004009804100da) (ReplayFast.packedGroup 0 0xe2062c0098001007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29697 : (runProg 6 (evenMask 217) (s29697,get4 s29697 0) p29697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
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
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u118 := (R u120 (R u119 (R u116 Z2905 116) 119) 120)
  have u88 := (R u120 (R u119 (R u116 Z2911 116) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4200,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5325 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6018,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2963 121),(R Z7058 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4478 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R (R Z5414 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4801 u76 76),Z440,Z440⟩,⟨Z1557,(R Z5558 u107 107),Z1557,Z1557⟩,⟨Z2404,(R (R Z6550 u28 28) u104 104),Z2404,Z2404⟩,⟨Z3596,(R Z7734 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5148 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1749 102),Z5773,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u116 Z2647 116),Z6803,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1073,(R (R Z5346 u26 26) u90 90),Z1073,Z1073⟩,⟨Z2048,Z6120,Z2048,Z2048⟩,⟨(R u57 Z3031 57),(R Z7121 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4608 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨Z2279,Z6390,Z2279,Z2279⟩,⟨Z3378,Z7497,Z3378,Z3378⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4843 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1592,(R Z5608 u107 107),Z1592,Z1592⟩,⟨(R Z2453 u107 107),Z6614,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3656,(R Z7777 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z828 1),(R Z5188 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,Z5821,Z1791,Z1791⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6844 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4307 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R (R Z5375 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6160,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3117 116),(R Z7163 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4668,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5475 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z6434,Z2310,Z2310⟩,⟨Z3452,Z7548,Z3452,Z3452⟩⟩,⟨⟨Z612,(R Z4883 u76 76),Z612,Z612⟩,⟨(R (R Z1655 u80 80) u128 128),Z5652,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6680 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5213 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z5930,Z1836,Z1836⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z6896 u104 104),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5393 u26 26) u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2188,(R Z6216 u104 104),Z2188,Z2188⟩,⟨(R u126 Z3205 126),(R (R Z7243 u88 88) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4776 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z5511,Z1481,Z1481⟩,⟨Z2347,(R Z6498 u88 88),Z2347,Z2347⟩,⟨Z3519,(R Z7613 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1704 65),Z5689,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u52 52),Z6744,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3763⟩,⟨⟨Z941,Z5273,Z941,Z941⟩,⟨(R Z1893 u38 38),(R Z5986 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),Z6978,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4259 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R (R Z5332 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6052,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7084 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4560,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z5421,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,(R Z6359 u88 88),Z2253,Z2253⟩,⟨Z3337,(R Z7346 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4807 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1574,Z5562,Z1574,Z1574⟩,⟨Z2429,(R Z6560 u28 28),Z2429,Z2429⟩,⟨Z3615,(R Z7742 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z5156 u84 84),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u102 Z1756 102),(R Z5792 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u119 Z2657 119),Z6814,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4286 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5351 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z6130 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3045 121),(R Z7129 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4624,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1381,(R Z5445 u107 107),Z1381,Z1381⟩,⟨(R Z2289 u107 107),(R Z6406 u88 88),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,(R (R Z7512 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z547 16),(R Z4861 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1598,Z5616,Z1598,Z1598⟩,⟨(R u16 Z2461 16),(R Z6636 u104 104),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3670,(R Z7809 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5195 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),Z5838,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2740 u55 55),(R Z6858 u104 104),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4316,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5380 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7175,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4688,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5487,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2319,(R Z6452 u88 88),Z2319,Z2319⟩,⟨Z3471,(R Z7579 u88 88),Z3471,Z3471⟩⟩,⟨⟨Z641,(R Z4888 u76 76),Z641,Z641⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3725⟩,⟨⟨(R Z915 u90 90),Z5222,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,Z5959,Z1848,Z1848⟩,⟨(R u120 (R u119 Z2857 119) 120),Z6918,(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨Z1187,(R (R Z5398 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨Z3211,(R Z7253 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6508 u88 88),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3534,(R Z7636 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1720,Z5704,Z1720,Z1720⟩,⟨(R Z2611 u118 118),Z6756,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3780⟩,⟨⟨Z961,Z5293,Z961,Z961⟩,⟨(R u102 Z1902 102),Z5994,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2951 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4264 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R (R Z5336 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6074,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7090 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4584,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨Z2257,Z6368,Z2257,Z2257⟩,⟨Z3352,(R Z7358 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z496,(R Z4822 u76 76),Z496,Z496⟩,⟨Z1583,Z5571,Z1583,Z1583⟩,⟨Z2437,(R Z6582 u104 104),Z2437,Z2437⟩,⟨Z3633,(R Z7748 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z5163 u84 84) u107 107),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1767,(R Z5800 u107 107),Z1767,Z1767⟩,⟨(R u116 Z2695 116),(R Z6832 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4291 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1086,(R (R Z5356 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z6144,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z7140 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4636,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,Z5450,Z1388,Z1388⟩,⟨(R (R Z2293 u76 76) u107 107),Z6414,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,(R Z7522 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z553 16),(R Z4867 u76 76),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1603,Z5625,Z1603,Z1603⟩,⟨(R (R Z2501 u104 104) u128 128),Z6644,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3692,(R Z7843 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5200 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5852,Z1820,Z1820⟩,⟨(R u119 Z2757 119),Z6866,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4336 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z6192 u88 88),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7203,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4719,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1464,Z5493,Z1464,Z1464⟩,⟨Z2330,Z6468,Z2330,Z2330⟩,⟨Z3498,(R Z7589 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u78 78),(R Z5063 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5672 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6735,Z2560,Z2560⟩,Z3735⟩,⟨⟨Z921,(R Z5238 u107 107),Z921,Z921⟩,⟨(R u116 Z1858 116),Z5966,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 Z2869 119),Z6925,(R u119 Z2869 119),(R u119 Z2869 119)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨Z163,Z4416,Z163,Z163⟩,⟨(R Z1205 u56 56),(R (R Z5403 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,(R Z6256 u28 28),Z2212,Z2212⟩,⟨(R u119 Z3254 119),(R Z7273 u104 104),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,Z5524,Z1498,Z1498⟩,⟨(R u126 Z2377 126),(R (R Z6516 u88 88) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R (R Z7690 u28 28) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u38 38),(R Z5757 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6765,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3786⟩,⟨⟨(R Z968 u84 84),(R (R Z5315 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1923,Z6002,Z1923,Z1923⟩,⟨(R u121 Z2955 121),(R Z7027 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4275 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R Z5342 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u71 Z2021 71),Z6104,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7100,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4595 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1365 u28 28),Z5433,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,Z6380,Z2261,Z2261⟩,⟨Z3359,(R Z7378 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z515,(R Z4839 u76 76),Z515,Z515⟩,⟨Z1588,Z5583,Z1588,Z1588⟩,⟨(R Z2449 u107 107),Z6602,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3645,(R (R Z7754 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R Z5171 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R Z5810 u107 107),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4296 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R (R Z5361 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),(R Z6151 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7152,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,Z5468,Z1392,Z1392⟩,⟨Z2299,Z6424,Z2299,Z2299⟩,⟨Z3430,Z7539,Z3430,Z3430⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4872 u76 76) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u16 Z1614 16),Z5636,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3710⟩,⟨⟨Z877,(R (R Z5204 u26 26) u90 90),Z877,Z877⟩,⟨Z1827,Z5890,Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6887,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4356,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨(R u62 Z3191 62),Z7212,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4755 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),Z5502,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2342,(R Z6476 u104 104),Z2342,Z2342⟩,⟨Z3505,(R Z7593 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5072 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1698 65),(R Z5679 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z6740,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3758⟩,⟨⟨Z928,Z5246,Z928,Z928⟩,⟨(R Z1866 u104 104),Z5978,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4441,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5408 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2245,Z6272,Z2245,Z2245⟩,⟨Z3317,(R Z7309 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z5531,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6534 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3579,(R (R Z7713 u88 88) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z742 71),(R Z5120 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z5766,Z1740,Z1740⟩,⟨(R u119 (R u116 Z2640 116) 119),Z6798,(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩,Z3803⟩,⟨⟨Z976,(R (R Z5320 u26 26) u90 90),Z976,Z976⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6012 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z7046,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5326 u26 26) u90 90),Z1023,Z1023⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6020,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2964 121),Z7059,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5417 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6352,Z2250,Z2250⟩,⟨Z3326,Z7325,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z453 14),(R Z4803 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1560,Z5559,Z1560,Z1560⟩,⟨Z2407,(R Z6554 u28 28),Z2407,Z2407⟩,⟨Z3609,(R (R Z7736 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R Z5150 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1750 102),Z5775,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u119 Z2651 119),(R Z6808 u28 28),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4283 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,(R (R Z5347 u26 26) u90 90),Z1074,Z1074⟩,⟨(R Z2052 u38 38),Z6124,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3032 57),(R (R Z7123 u88 88) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4614 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1376,Z5439,Z1376,Z1376⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,⟨Z3380,(R Z7502 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4847 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1594,Z5609,Z1594,Z1594⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨Z3661,(R Z7798 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R Z5189 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z5822,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,(R Z6845 u28 28),Z2719,Z2719⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4310 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5376 u26 26) u90 90),Z1119,Z1119⟩,⟨(R Z2131 u107 107),Z6172,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u128 128),(R Z7164 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4679,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5476 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2313,Z6438,Z2313,Z2313⟩,⟨Z3454,(R Z7557 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z625,(R Z4884 u76 76),Z625,Z625⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5663 u107 107),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2538 121),Z6690,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5214,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1842 u52 52),Z5942,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u119 Z2854 119) 120),Z6897,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4392,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z6218,Z2194,Z2194⟩,⟨(R u126 Z3206 126),(R Z7244 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R Z5512 u107 107),Z1484,Z1484⟩,⟨Z2348,(R Z6500 u88 88),Z2348,Z2348⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩,⟨⟨Z705,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z705,Z705⟩,⟨Z1706,Z5691,Z1706,Z1706⟩,⟨(R u116 Z2589 116),Z6745,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3775⟩,⟨⟨Z942,Z5276,Z942,Z942⟩,⟨(R Z1894 u38 38),(R Z5988 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z6982 u28 28) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4260 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,(R (R Z5333 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6056,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4564,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u90 90),(R Z5422 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2254,(R Z6360 u88 88),Z2254,Z2254⟩,⟨Z3339,(R Z7354 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4811 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1580,Z5564,Z1580,Z1580⟩,⟨Z2430,Z6572,Z2430,Z2430⟩,⟨Z3619,(R (R Z7743 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5158 u84 84) u107 107),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u102 Z1757 102),(R Z5794 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u119 Z2658 119),(R Z6818 u88 88),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4287 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5353 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6132 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z3046 121),(R Z7130 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4627,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z5446,Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6408 u88 88),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3386,(R Z7515 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z548,(R Z4862 u76 76),Z548,Z548⟩,⟨Z1600,(R Z5617 u107 107),Z1600,Z1600⟩,⟨(R u16 Z2463 16),Z6638,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3689,(R Z7823 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5196 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5839,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2741 u55 55),Z6859,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5381 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2157,Z6184,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7178 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4691,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨Z2320,Z6460,Z2320,Z2320⟩,⟨Z3472,(R Z7581 u88 88),Z3472,Z3472⟩⟩,⟨⟨Z644,(R Z4900 u76 76),Z644,Z644⟩,⟨(R u1 Z1663 1),Z5667,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6727,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3727⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5228,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),Z5960,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u119 Z2859 119) 120),Z6919,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z156,Z4404,Z156,Z156⟩,⟨Z1193,(R (R Z5399 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2207,Z6245,Z2207,Z2207⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7254 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1495,Z5517,Z1495,Z1495⟩,⟨(R u62 Z2360 62),(R Z6510 u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3545,(R Z7639 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1726,(R Z5754 u107 107),Z1726,Z1726⟩,⟨Z2613,Z6757,Z2613,Z2613⟩,Z3782⟩,⟨⟨(R Z964 u84 84),Z5298,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1903 102),Z5996,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4266 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R (R Z5338 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u71 Z2016 71),Z6080,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7091,Z3018,Z3018⟩⟩,⟨⟨Z247,(R Z4590 u107 107),Z247,Z247⟩,⟨Z1359,Z5427,Z1359,Z1359⟩,⟨Z2258,Z6370,Z2258,Z2258⟩,⟨Z3353,(R Z7359 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z499,(R Z4825 u76 76),Z499,Z499⟩,⟨Z1584,Z5573,Z1584,Z1584⟩,⟨Z2441,(R Z6584 u104 104),Z2441,Z2441⟩,⟨Z3635,(R (R Z7749 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5164 u84 84) u107 107),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1768,(R Z5801 u107 107),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6834 u88 88) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3860⟩⟩,⟨⟨⟨Z35,(R (R Z4292 u26 26) u90 90),Z35,Z35⟩,⟨Z1088,(R (R Z5357 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7141,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,Z5453,Z1389,Z1389⟩,⟨(R Z2294 u76 76),Z6416,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4868 u76 76) u107 107),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1604,Z5631,Z1604,Z1604⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6654 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3696⟩,⟨⟨(R u65 Z856 65),(R (R Z5201 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5858,Z1822,Z1822⟩,⟨(R u119 Z2758 119),(R Z6874 u104 104),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4340,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z6194 u28 28),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7205 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4751 u76 76) u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1469 u30 30),Z5494,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,Z6470,Z2332,Z2332⟩,⟨Z3500,(R Z7590 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5064 u84 84) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5673 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2566,(R Z6737 u88 88),Z2566,Z2566⟩,Z3737⟩,⟨⟨Z922,Z5239,Z922,Z922⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R u119 Z2877 119),Z6928,(R u119 Z2877 119),(R u119 Z2877 119)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z164,Z4420,Z164,Z164⟩,⟨(R Z1206 u56 56),(R (R Z5404 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,Z6260,Z2242,Z2242⟩,⟨(R u119 Z3255 119),Z7274,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,Z5525,Z1499,Z1499⟩,⟨(R u126 Z2380 126),(R Z6518 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3551,(R (R (R Z7692 u28 28) u88 88) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R Z5090 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u38 38),(R Z5759 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6769 u28 28),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3787⟩,⟨⟨Z969,(R (R Z5317 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1957 102),Z6004,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),Z7037,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4276 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1067,Z1067⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6108,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3022 57),(R Z7102 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4596 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1370,(R Z5434 u107 107),Z1370,Z1370⟩,⟨Z2262,(R Z6382 u104 104),Z2262,Z2262⟩,⟨Z3372,Z7489,Z3372,Z3372⟩⟩,⟨⟨Z519,(R (R Z4840 u76 76) u107 107),Z519,Z519⟩,⟨Z1589,Z5586,Z1589,Z1589⟩,⟨(R Z2450 u107 107),Z6604,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3647,(R (R Z7759 u28 28) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z5172 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5816 u107 107),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4298 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R (R Z5362 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6152 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7153 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4659,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨Z3437,(R Z7541 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z599,(R (R Z4874 u76 76) u107 107),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5637,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6674 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨Z887,(R (R Z5206 u26 26) u90 90),Z887,Z887⟩,⟨Z1829,Z5898,Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z6891 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4371,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6208,Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7217 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R (R Z4761 u76 76) u84 84),(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨Z1476,Z5505,Z1476,Z1476⟩,⟨Z2344,Z6484,Z2344,Z2344⟩,⟨Z3506,(R Z7594 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2583 u52 52),Z6741,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3759⟩,⟨⟨Z932,Z5257,Z932,Z932⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u57 Z2942 57),Z6963,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4442,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1248 57),(R (R Z5410 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,(R Z6276 u104 104),Z2246,Z2246⟩,⟨Z3318,Z7311,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5550,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6544 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3589,(R Z7714 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R Z5121 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1743 102),Z5767,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u119 (R u116 Z2644 116) 119),Z6799,(R u119 (R u116 Z2644 116) 119),(R u119 (R u116 Z2644 116) 119)⟩,Z3805⟩,⟨⟨Z982,(R (R Z5321 u26 26) u90 90),Z982,Z982⟩,⟨(R (R u102 Z1972 102) u104 104),Z6014,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2960 121),(R Z7048 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4190 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4255 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R (R Z5327 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨Z2965,Z7064,Z2965,Z2965⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5418,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,Z6354,Z2251,Z2251⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4804 u76 76) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1566,Z5560,Z1566,Z1566⟩,⟨Z2413,(R Z6556 u28 28),Z2413,Z2413⟩,⟨Z3610,(R Z7737 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z754 u80 80),(R Z5152 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u102 Z1751 102),Z5785,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u119 Z2652 119),Z6811,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4284 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R (R Z5348 u26 26) u90 90),Z1075,Z1075⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6126 u88 88),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3033 57),(R Z7124 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4618 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1377,Z5441,Z1377,Z1377⟩,⟨Z2282,Z6402,Z2282,Z2282⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4848 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1595,Z5610,Z1595,Z1595⟩,⟨(R u16 Z2458 16),Z6632,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3663,Z7799,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5193 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5827,Z1814,Z1814⟩,⟨Z2729,Z6852,Z2729,Z2729⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4311 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5377 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2136,Z6178,Z2136,Z2136⟩,⟨Z3124,Z7167,Z3124,Z3124⟩⟩,⟨⟨Z334,Z4680,Z334,Z334⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5479 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2316,Z6440,Z2316,Z2316⟩,⟨Z3456,(R Z7568 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z637,(R Z4885 u76 76),Z637,Z637⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5664,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3721⟩,⟨⟨(R Z913 u84 84),Z5215,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,Z5956,Z1846,Z1846⟩,⟨(R u120 (R u119 Z2855 119) 120),Z6901,(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4396,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5396 u26 26) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2196,Z6224,Z2196,Z2196⟩,⟨(R u126 Z3209 126),(R Z7250 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1485,Z5513,Z1485,Z1485⟩,⟨(R u62 Z2351 62),(R Z6502 u88 88),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3524,(R Z7623 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z6748,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3776⟩,⟨⟨Z943,Z5285,Z943,Z943⟩,⟨Z1897,(R Z5990 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z6985 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4262 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R (R Z5334 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z6060 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7086,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4568,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨Z2255,(R Z6362 u28 28),Z2255,Z2255⟩,⟨Z3341,(R Z7355 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4812 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1581,Z5565,Z1581,Z1581⟩,⟨Z2431,Z6576,Z2431,Z2431⟩,⟨Z3620,(R Z7744 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5159 u84 84) u107 107),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1762,(R Z5796 u107 107),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6819 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4288 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1080,Z1080⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R Z7132 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4628,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,Z5448,Z1385,Z1385⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3388,(R (R Z7517 u88 88) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z550,(R Z4864 u76 76),Z550,Z550⟩,⟨Z1601,(R Z5618 u107 107),Z1601,Z1601⟩,⟨(R u16 Z2472 16),Z6639,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3690,(R Z7824 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5198 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5842,Z1818,Z1818⟩,⟨Z2744,(R Z6864 u104 104),Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z5382 u26 26) u90 90) u107 107),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2159,Z6188,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7181,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4692,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1458,Z5489,Z1458,Z1458⟩,⟨Z2321,Z6464,Z2321,Z2321⟩,⟨Z3491,(R Z7584 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),Z5668,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6731,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3729⟩,⟨⟨Z917,Z5231,Z917,Z917⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨(R u120 (R u119 Z2860 119) 120),(R Z6922 u28 28),(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z161,Z4407,Z161,Z161⟩,⟨Z1199,(R (R Z5401 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2209,Z6248,Z2209,Z2209⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7267 u104 104),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,Z5519,Z1496,Z1496⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6512 u88 88),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3547,(R Z7668 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1727,(R Z5755 u107 107),Z1727,Z1727⟩,⟨Z2629,(R Z6759 u104 104),Z2629,Z2629⟩,Z3783⟩,⟨⟨(R Z966 u84 84),(R (R Z5313 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1905 102),Z5998,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2953 121),(R Z7017 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4268 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,(R (R Z5339 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z6084 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z7096 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4592 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1363 u28 28),Z5429,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨Z3355,Z7370,Z3355,Z3355⟩⟩,⟨⟨Z503,(R Z4834 u76 76),Z503,Z503⟩,⟨Z1585,Z5576,Z1585,Z1585⟩,⟨Z2443,Z6586,Z2443,Z2443⟩,⟨Z3642,(R Z7750 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5165 u84 84),Z811,Z811⟩,⟨Z1770,(R Z5806 u107 107),Z1770,Z1770⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6835 u88 88),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4294 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,(R (R Z5358 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u57 Z2097 57),(R Z6149 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u107 107),Z7145,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z326 71),Z4648,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R Z5464 u107 107),Z1390,Z1390⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨Z3427,(R (R Z7526 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z4869 u76 76) u107 107),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1605,Z5632,Z1605,Z1605⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6656 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3707⟩,⟨⟨Z859,(R (R Z5202 u26 26) u90 90),Z859,Z859⟩,⟨Z1823,Z5859,Z1823,Z1823⟩,⟨(R u119 Z2761 119),(R Z6875 u104 104),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4344,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z6196 u28 28),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7210 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1470 u30 30),Z5498,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,Z6472,Z2334,Z2334⟩,⟨Z3501,(R Z7591 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z651,(R Z5065 u84 84),Z651,Z651⟩,⟨(R u65 Z1694 65),(R Z5674 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z6738 u28 28),Z2579,Z2579⟩,Z3739⟩,⟨⟨Z924,Z5241,Z924,Z924⟩,⟨(R u116 Z1860 116),Z5974,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2938 57),(R Z6949 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨Z165,Z4422,Z165,Z165⟩,⟨(R Z1207 u56 56),(R (R Z5406 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2243,Z6264,Z2243,Z2243⟩,⟨(R u119 Z3257 119),(R Z7283 u104 104),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),Z5527,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6522 u88 88),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3572,(R (R Z7693 u28 28) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R Z5103 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1738 u38 38),Z5761,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2637 u52 52),Z6772,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨Z971,(R (R (R Z5318 u26 26) u90 90) u107 107),Z971,Z971⟩,⟨(R u102 Z1959 102),Z6008,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R (R Z5344 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6114,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3029 57),Z7103,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4599 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1372,Z5435,Z1372,Z1372⟩,⟨Z2264,(R Z6384 u104 104),Z2264,Z2264⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z531,(R Z4841 u76 76),Z531,Z531⟩,⟨Z1590,Z5590,Z1590,Z1590⟩,⟨Z2451,(R Z6610 u104 104),Z2451,Z2451⟩,⟨Z3649,(R (R Z7760 u28 28) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),(R Z5176 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨(R u116 Z2706 116),(R Z6842 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6154,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7154,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4660,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z5472,Z1427,Z1427⟩,⟨Z2306,(R Z6430 u104 104),Z2306,Z2306⟩,⟨Z3439,Z7542,Z3439,Z3439⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4875 u76 76) u107 107),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1633,Z5642,Z1633,Z1633⟩,⟨(R u57 Z2512 57),(R Z6675 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨Z897,(R (R Z5207 u26 26) u90 90),Z897,Z897⟩,⟨Z1831,(R Z5910 u88 88),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6892,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5391 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,Z6212,Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z7222 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R (R (R Z4768 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨Z1478,Z5508,Z1478,Z1478⟩,⟨Z2345,(R (R Z6494 u28 28) u88 88),Z2345,Z2345⟩,⟨Z3512,Z7605,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u65 Z1701 65),Z5685,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u52 52),Z6742,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3760⟩,⟨⟨Z938,Z5270,Z938,Z938⟩,⟨Z1885,Z5982,Z1885,Z1885⟩,⟨(R u57 Z2943 57),Z6964,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4450,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1253 57),(R (R Z5411 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z6280,Z2247,Z2247⟩,⟨Z3319,Z7313,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4799 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5551 u107 107),Z1553,Z1553⟩,⟨Z2401,(R Z6546 u28 28),Z2401,Z2401⟩,⟨Z3591,(R (R Z7723 u88 88) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),(R Z5128 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1744 102),Z5769,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u119 (R u116 Z2645 116) 119),(R Z6801 u104 104),(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩,Z3806⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5322 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6015,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z7049,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4256 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R (R Z5328 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z6040,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7082,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),Z5419,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R Z6358 u88 88),Z2252,Z2252⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4805 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1568,Z5561,Z1568,Z1568⟩,⟨Z2415,(R Z6558 u28 28),Z2415,Z2415⟩,⟨Z3613,(R Z7741 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5155 u84 84),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u102 Z1755 102),(R Z5790 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u119 Z2656 119),(R Z6813 u104 104),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4285 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5350 u26 26) u90 90),Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6128 u88 88),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3034 57),(R Z7128 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4620 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1379,Z5444,Z1379,Z1379⟩,⟨Z2285,Z6404,Z2285,Z2285⟩,⟨Z3384,Z7508,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4859 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1597,Z5615,Z1597,Z1597⟩,⟨Z2459,(R Z6634 u104 104),Z2459,Z2459⟩,⟨Z3665,(R Z7808 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5194 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z5837,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2738,Z6856,Z2738,Z2738⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4312 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5378 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2145,Z6180,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7174,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4686,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5480 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2318,(R Z6450 u88 88),Z2318,Z2318⟩,⟨Z3469,(R (R Z7578 u28 28) u88 88),Z3469,Z3469⟩⟩,⟨⟨Z638,(R Z4887 u76 76),Z638,Z638⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5665,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2542 121),Z6714,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5217,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z5957,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z6912 u104 104),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4399,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5397 u26 26) u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2198,Z6240,Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7252 u28 28) u104 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨(R u62 Z2354 62),(R Z6506 u88 88),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,(R (R Z7633 u28 28) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1714,Z5701,Z1714,Z1714⟩,⟨(R u116 Z2602 116),(R Z6754 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3778⟩,⟨⟨Z958,Z5292,Z958,Z958⟩,⟨(R u102 Z1899 102),(R Z5992 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2950 121),(R Z6988 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4263 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1050,(R (R Z5335 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7088,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4576,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1352,Z5424,Z1352,Z1352⟩,⟨Z2256,Z6366,Z2256,Z2256⟩,⟨Z3351,(R (R Z7357 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4813 u76 76),Z493,Z493⟩,⟨Z1582,Z5566,Z1582,Z1582⟩,⟨Z2435,Z6580,Z2435,Z2435⟩,⟨Z3632,(R Z7745 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5161 u84 84) u107 107),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1765,(R Z5798 u107 107),Z1765,Z1765⟩,⟨(R u116 Z2694 116),(R (R Z6829 u28 28) u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4290 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5355 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R Z7133 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,Z5449,Z1387,Z1387⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6412 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3390,(R Z7518 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z551 16),(R Z4866 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1602,(R Z5624 u107 107),Z1602,Z1602⟩,⟨(R Z2475 u64 64),Z6642,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3691,Z7827,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R Z2745 u55 55),Z6865,(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4332,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1129,Z1129⟩,⟨Z2162,(R Z6190 u88 88),Z2162,Z2162⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7183 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4716,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨Z2325,Z6466,Z2325,Z2325⟩,⟨Z3495,(R Z7588 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z647 u78 78),(R Z5061 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),Z5670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z6734,Z2556,Z2556⟩,Z3733⟩,⟨⟨Z919,Z5235,Z919,Z919⟩,⟨(R u116 Z1854 116),Z5964,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2862 119),Z6923,(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨Z162,Z4408,Z162,Z162⟩,⟨Z1203,(R (R Z5402 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2210,(R Z6252 u88 88),Z2210,Z2210⟩,⟨(R Z3234 u64 64),Z7268,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,Z5520,Z1497,Z1497⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6514 u88 88) u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3548,(R (R Z7688 u28 28) u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R Z5756 u107 107),Z1732,Z1732⟩,⟨Z2633,Z6760,Z2633,Z2633⟩,Z3784⟩,⟨⟨(R Z967 u84 84),(R (R Z5314 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,Z6000,Z1914,Z1914⟩,⟨(R u121 Z2954 121),Z7018,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4274 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R (R Z5340 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6092,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3020 57),(R Z7097 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4594 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1364 u28 28),Z5431,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,Z6376,Z2260,Z2260⟩,⟨Z3357,Z7377,Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4837 u76 76),Z514,Z514⟩,⟨Z1586,Z5582,Z1586,Z1586⟩,⟨(R Z2448 u107 107),Z6592,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3644,(R Z7751 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5168 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5809 u107 107),Z1771,Z1771⟩,⟨(R u116 Z2700 116),(R Z6839 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4295 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1092,(R (R Z5359 u26 26) u90 90),Z1092,Z1092⟩,⟨(R u57 Z2099 57),(R Z6150 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z7147 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4652,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,Z5467,Z1391,Z1391⟩,⟨Z2297,Z6422,Z2297,Z2297⟩,⟨Z3428,(R Z7527 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z4870 u76 76) u107 107),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6658,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3708⟩,⟨⟨Z864,(R (R Z5203 u26 26) u90 90),Z864,Z864⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R Z2770 u118 118),Z6878,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3884⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨(R u7 Z1141 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z6200,Z2173,Z2173⟩,⟨(R u62 Z3181 62),Z7211,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4753 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),Z5501,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2336,(R Z6474 u104 104),Z2336,Z2336⟩,⟨Z3503,(R (R Z7592 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5069 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1695 65),(R Z5678 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z6739,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3756⟩,⟨⟨Z926,Z5242,Z926,Z926⟩,⟨(R u116 Z1864 116),Z5976,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2939 57),Z6955,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z4434 u107 107),Z166,Z166⟩,⟨(R Z1208 u56 56),(R (R Z5407 u26 26) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2244,Z6268,Z2244,Z2244⟩,⟨(R Z3260 u128 128),Z7307,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),Z5530,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z6524 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,(R Z7698 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),(R Z5107 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1739 102),Z5764,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z6796 u28 28),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3801⟩,⟨⟨Z973,(R (R Z5319 u26 26) u90 90),Z973,Z973⟩,⟨(R u102 Z1968 102),(R Z6010 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2958 121),Z7045,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R (R Z5345 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2035,Z6116,Z2035,Z2035⟩,⟨(R u57 Z3030 57),Z7114,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4600 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,Z5436,Z1373,Z1373⟩,⟨Z2268,Z6386,Z2268,Z2268⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R Z4842 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1591,Z5597,Z1591,Z1591⟩,⟨(R Z2452 u107 107),(R Z6612 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3651,(R Z7763 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),(R Z5181 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,Z5819,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4306 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5374 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6155,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7158 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4667,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5473 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2308,(R Z6432 u104 104),Z2308,Z2308⟩,⟨Z3443,(R Z7547 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z609 14),(R Z4882 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5649,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6678 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨Z909,Z5210,Z909,Z909⟩,⟨Z1833,Z5922,Z1833,Z1833⟩,⟨(R u120 (R u119 Z2852 119) 120),Z6894,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4388 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,(R Z6214 u104 104),Z2187,Z2187⟩,⟨(R u126 Z3199 126),Z7223,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4770 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,Z5509,Z1479,Z1479⟩,⟨Z2346,(R (R Z6496 u28 28) u88 88),Z2346,Z2346⟩,⟨Z3517,(R Z7607 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u65 Z1703 65),Z5686,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z6743 u104 104),Z2585,Z2585⟩,Z3762⟩,⟨⟨Z940,Z5271,Z940,Z940⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R Z6972 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4467,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1254 57),(R (R Z5413 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z6284,Z2248,Z2248⟩,⟨Z3321,Z7316,Z3321,Z3321⟩⟩,⟨⟨Z436,(R Z4800 u76 76),Z436,Z436⟩,⟨Z1554,(R Z5552 u107 107),Z1554,Z1554⟩,⟨Z2402,(R Z6548 u28 28),Z2402,Z2402⟩,⟨Z3593,(R Z7733 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),(R Z5137 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5772,Z1746,Z1746⟩,⟨(R u119 (R u116 Z2646 116) 119),Z6802,(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,Z3823⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5323 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6016,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z7054,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29697 ok29697)
