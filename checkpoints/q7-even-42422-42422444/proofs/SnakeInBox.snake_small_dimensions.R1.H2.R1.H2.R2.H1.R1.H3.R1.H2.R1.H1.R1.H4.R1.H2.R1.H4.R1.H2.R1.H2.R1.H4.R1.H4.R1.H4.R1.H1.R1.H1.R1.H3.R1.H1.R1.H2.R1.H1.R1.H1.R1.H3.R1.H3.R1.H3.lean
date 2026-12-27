import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s19117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6845923414) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 6494019608349008805910) (lf 2885984291) (lf 2885984291)) (lf 1777863) (lf 3309867)) (node (node (lf 42333143965709) (lf 1103500666699710496) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 936859785516154954) (lf 26941055131685) (lf 26941055131685)) (lf 1712209) (lf 94565516541963)) (node (node (lf 1543675923) (lf 7674521149379438624776) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 7181475939) (lf 9060679780)) (node (node (lf 85232590957989897410068490) (lf 828759097855049740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 11732412989545260630046) (lf 2007253) (lf 954862083894837300))) (node (node (node (lf 1204363) (lf 128650914431082) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 7674755344256643710998) (lf 12148121765) (lf 12148121765)) (lf 99740291233317385855918090) (lf 3293511)) (node (node (lf 7526974222789667537028) (lf 1103496269055787046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1062946280693907596) (lf 14295916739) (lf 98963563118603)) (node (node (lf 29139004465171) (lf 909828288926007304) (lf 29139004465171) (lf 29139004465171)) (lf 99517816152213) (lf 60480320978986) (lf 810733701544968220)) (node (node (lf 18143888236565) (lf 8781325800401094754324) (lf 18143888236565) (lf 18143888236565)) (lf 4362584096) (lf 16577847487) (lf 918834387595395126))) (node (node (node (lf 9463472261) (lf 1103500665089097736) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 7969741125347505913888) (lf 12416589991) (lf 12416589991)) (lf 44535388921925) (lf 3285391)) (node (node (lf 1302667) (lf 16443179102) (lf 1302667) (lf 1302667)) (lf 12819243183) (lf 48934106488855) (lf 100063611633675)) (node (node (lf 954862087049461892) (lf 6124985642184786214924) (lf 954862087049461892) (lf 954862087049461892)) (lf 105015642742935) (lf 15906480301) (lf 85769960865820)) (node (node (lf 1302559) (lf 828755799856988180) (lf 1302559) (lf 1302559)) (lf 14161584323) (lf 3326217) (lf 981886981401952314))) (node (node (node (lf 1368199) (lf 1103478675661520916) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 909828290939273254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5436465227) (lf 85770967482396)) (node (node (lf 5435957257) (lf 5903624711100845686792) (lf 5435957257) (lf 5435957257)) (lf 11216124835161333661712) (lf 14698561690) (lf 116555078336523)) (node (node (lf 5972959255) (lf 828744804203675660) (lf 5972959255) (lf 5972959255)) (lf 34088820293658) (lf 974899) (lf 1053936877919043628)) (node (node (lf 12819095703) (lf 7010456384819777716246) (lf 12819095703) (lf 12819095703)) (lf 14295801989) (lf 3244315) (lf 981896877006602316)))) (node (node (node (node (lf 548875) (lf 128650914381910) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 7674638250666331865110) (lf 11476983971) (lf 11476983971)) (lf 14564237449) (lf 3309873)) (node (node (lf 81000834017446539126980612) (lf 134702523777060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 26391299309604) (lf 1513271052884099088) (lf 819754097556504628)) (node (node (lf 10403094675) (lf 828747002958528520) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 15772442787) (lf 9060679782)) (node (node (lf 102814874558611) (lf 936849886958714892) (lf 102814874558611) (lf 102814874558611)) (lf 12953575607) (lf 8121147479) (lf 98962892308532))) (node (node (node (lf 1597603) (lf 1103466580228128776) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 6493974574551758274586) (lf 810742502000967812) (lf 810742502000967812)) (lf 129206375243971) (lf 3260747)) (node (node (lf 253969) (lf 134702523826218) (lf 253969) (lf 253969)) (lf 3288719403) (lf 981901281160872082) (lf 98965375615028)) (node (node (lf 5704687637) (lf 7453367386077380771848) (lf 5704687637) (lf 5704687637)) (lf 9002839869819446395028) (lf 131407546245291) (lf 819740902141902876)) (node (node (lf 17594132414484) (lf 7453178241490100633620) (lf 17594132414484) (lf 17594132414484)) (lf 106115691323553) (lf 1949886) (lf 100063611895862))) (node (node (node (lf 13221601413) (lf 1103464381473275916) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 7969885240535582031904) (lf 11879620745) (lf 11879620745)) (lf 43985633099788) (lf 3219847)) (node (node (lf 1695879) (lf 134706147213406) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 4353827965996922093590) (lf 105562176798784)) (node (node (lf 5838725143) (lf 7010429357724455305228) (lf 5838725143) (lf 5838725143)) (lf 9076626847213796245654) (lf 62129856897071) (lf 7822230229749414133804)) (node (node (lf 6375612447) (lf 891813891221798932) (lf 6375612447) (lf 6375612447)) (lf 15235375299) (lf 3293453) (lf 102262635364410))) (node (node (node (lf 1122437) (lf 1103496267847827476) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 1071957877524906022) (lf 102815948431523) (lf 102815948431523)) (lf 5302214727) (lf 85771236081692)) (node (node (lf 9731940489) (lf 828743704423596040) (lf 9731940489) (lf 9731940489)) (lf 12953460909) (lf 52232909938719) (lf 116557561659476)) (node (node (lf 5972860937) (lf 8781325796003048243212) (lf 5972860937) (lf 5972860937)) (lf 105015911211163) (lf 64877763379250) (lf 1053936878858616876)) (node (node (lf 4362346513) (lf 7010483406417541988374) (lf 4362346513) (lf 4362346513)) (lf 56630687883331) (lf 3277089) (lf 112158240014412)))) (node (node (node (node (lf 1138821) (lf 119854821326938) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 882806692101259286) (lf 1351717) (lf 1351717)) (lf 1777801) (lf 3350935)) (node (node (lf 95118293082253) (lf 1103496268921569316) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 1712333) (lf 954862082686615563)) (node (node (lf 12013723795) (lf 7969714090555602108424) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 55531914428452) (lf 128651921129578)) (node (node (lf 120409073901723) (lf 5903633724897170210836) (lf 120409073901723) (lf 120409073901723)) (lf 12819325103) (lf 7986667575) (lf 981883682867068980))) (node (node (node (lf 1409359877) (lf 1103475376321282056) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 6493992588950267789338) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 129207314800843) (lf 3244369)) (node (node (lf 385055) (lf 1103496269726875696) (lf 385055) (lf 385055)) (lf 3154468903) (lf 46734747664404) (lf 954863185621057590)) (node (node (lf 117110136283283) (lf 8781541966586139164680) (lf 117110136283283) (lf 117110136283283)) (lf 34638307581975) (lf 131407411765419) (lf 954848889621086236)) (node (node (lf 88521223397525) (lf 828750302298767380) (lf 88521223397525) (lf 88521223397525)) (lf 106115624206496) (lf 3195139) (lf 100063612026934))) (node (node (node (lf 7231862348606289805445) (lf 1103478675124649996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351817) (lf 7010555471708161441828) (lf 1351817) (lf 1351817)) (lf 130306155323589) (lf 810733703893778460)) (node (node (lf 7600842271574581133446) (lf 6272523563778688778248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1450033) (lf 8120901719) (lf 112159246549068)) (node (node (lf 86871553228934) (lf 7674512144379207122956) (lf 86871553228934) (lf 86871553228934)) (lf 12416639157) (lf 131407344681134) (lf 864785694508711980)) (node (node (lf 4228112407) (lf 1071957876316946452) (lf 4228112407) (lf 4228112407)) (lf 55531042021443) (lf 3244303) (lf 105561170034752))) (node (node (node (lf 221195) (lf 1103496267982045206) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 936849889374634032) (lf 129205167055019) (lf 129205167055019)) (lf 7449731143) (lf 819749699509993516)) (node (node (lf 10805715081) (lf 7969660047360073564168) (lf 10805715081) (lf 10805715081)) (lf 864788446912544912) (lf 12913148743045081579550) (lf 9060679766)) (node (node (lf 48380659286024) (lf 6272586616372495335436) (lf 48380659286024) (lf 48380659286024)) (lf 104466155389082) (lf 2007219) (lf 819754096281436212)) (node (node (lf 12953329823) (lf 6272631657866327261206) (lf 12953329823) (lf 12953329823)) (lf 98531217821735768159698950) (lf 3211559) (lf 8634058127770183745620)))) (node (node (node (node (lf 1138823) (lf 128650914381924) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 972878684648833046) (lf 55528894275589) (lf 55528894275589)) (lf 58829979623499) (lf 3162439)) (node (node (lf 112710479093893) (lf 1103478676869480486) (lf 112710479093893) (lf 112710479093893)) (lf 130304007577741) (lf 5839167571) (lf 981883680853491723)) (node (node (lf 7748434236364146507923) (lf 7969741112153366380552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 29140413874196) (lf 65427854647335) (lf 8053981195)) (node (node (lf 8043618172539944263818) (lf 6493929535256949604372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 7084410014100092207262) (lf 8121139288) (lf 1053941276905127988))) (node (node (node (lf 2483134469) (lf 1103489669972656136) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 828755800259641370) (lf 819750800901554310) (lf 819750800901554310)) (lf 8634058124478226456714) (lf 3277151)) (node (node (lf 1187975) (lf 134703463465030) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 1098997070630109332) (lf 981884783653765174)) (node (node (lf 117110136283269) (lf 5534689831825006821388) (lf 117110136283269) (lf 117110136283269)) (lf 105015777091751) (lf 1062978719843958954) (lf 85768752775196)) (node (node (lf 87971467575444) (lf 7969732111551181389844) (lf 87971467575444) (lf 87971467575444)) (lf 5033730115) (lf 3178761) (lf 918836586618650682))) (node (node (node (lf 319495) (lf 1103464382010146836) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 8781442903887011250214) (lf 1515657) (lf 1515657)) (lf 1062963875027697804) (lf 954848891969896476)) (node (node (lf 3288473613) (lf 7453115184498247565320) (lf 3288473613) (lf 3288473613)) (lf 62126769446929) (lf 52232909840411) (lf 112159246712908)) (node (node (lf 2214780949) (lf 5682272791614206427148) (lf 2214780949) (lf 2214780949)) (lf 1531963) (lf 62129789599792) (lf 94566053756972)) (node (node (lf 10805829783) (lf 8781623037976501747732) (lf 10805829783) (lf 10805829783)) (lf 14295802051) (lf 3227927) (lf 1053947873974894656))) (node (node (node (lf 1269899) (lf 134702523695130) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 104465953439806) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 16040730831) (lf 94567328825388)) (node (node (lf 14027071633) (lf 6124994647185017716744) (lf 14027071633) (lf 14027071633)) (lf 3557187603) (lf 1704096) (lf 119854821228555)) (node (node (lf 50031738707987) (lf 6272613637970259607564) (lf 50031738707987) (lf 50031738707987)) (lf 35738356244527) (lf 1859795) (lf 864790092555223092)) (node (node (lf 12953329809) (lf 7305658333195195957270) (lf 12953329809) (lf 12953329809)) (lf 1630405) (lf 3162411) (lf 1053958869091172436))))) (node (node (node (node (node (lf 286725) (lf 8053882966) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 7453250300183650320406) (lf 2886000675) (lf 2886000675)) (lf 1630345) (lf 3178801)) (node (node (lf 42334217805837) (lf 1103473179177041956) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 972888582535184458) (lf 26941055131661) (lf 26941055131661)) (lf 62127843434573) (lf 94567060668460)) (node (node (lf 1812111379) (lf 7969669054559328321544) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 6778806339) (lf 8053882891)) (node (node (lf 87421711769747) (lf 882806691430170636) (lf 87421711769747) (lf 87421711769747)) (lf 106115691405487) (lf 2007221) (lf 954862085102796852))) (node (node (node (lf 1335435) (lf 1103458883646619656) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 8781623039076013375510) (lf 11611185285) (lf 11611185285)) (lf 99740291233317385788735498) (lf 3342663)) (node (node (lf 7527046280383705464964) (lf 134701315244070) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1062944631225090188) (lf 14295916691) (lf 98964099989511)) (node (node (lf 3557007381) (lf 972878683709308936) (lf 3557007381) (lf 3557007381)) (lf 101716973625493) (lf 60480320782378) (lf 810733701679185948)) (node (node (lf 18143888236557) (lf 6051225691885624573972) (lf 18143888236557) (lf 18143888236557)) (lf 4362469408) (lf 2015470) (lf 954863182332723254))) (node (node (node (lf 10000343173) (lf 134699301978120) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 909828290536620064) (lf 1450151) (lf 1450151)) (lf 44535388921869) (lf 3309935)) (node (node (lf 1433739) (lf 134706147819630) (lf 1433739) (lf 1433739)) (lf 16040468655) (lf 52232641470535) (lf 100064887242806)) (node (node (lf 7822230220957683957892) (lf 6272559594774731063308) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7010591510958326464662) (lf 130307833036972) (lf 1053928082765594652)) (node (node (lf 2214846491) (lf 7010528441314304147476) (lf 2214846491) (lf 2214846491)) (lf 15235326147) (lf 3178765) (lf 102262635266106))) (node (node (node (lf 1630343) (lf 134702523645972) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 936849888703545382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5436465223) (lf 85771235917852)) (node (node (lf 3288604689) (lf 6051198663690790535176) (lf 3288604689) (lf 3288604689)) (lf 11879702701) (lf 14698496154) (lf 1053958868151468043)) (node (node (lf 5972877321) (lf 7231799293808627335180) (lf 5972877321) (lf 5972877321)) (lf 32438948806682) (lf 811091) (lf 94565517000748)) (node (node (lf 1318945) (lf 6125039690877872898070) (lf 1318945) (lf 1318945)) (lf 117111747289221) (lf 3277083) (lf 112158239916108)))) (node (node (node (node (lf 548899) (lf 8053981270) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 7969786155846221561878) (lf 12013887651) (lf 12013887651)) (lf 1613961) (lf 3211583)) (node (node (lf 81000834017453136398098442) (lf 1103486373316771876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 26391299309580) (lf 14027448525) (lf 837768496066019380)) (node (node (lf 12013707411) (lf 6493974564656153624584) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 128658095751330) (lf 8053899275)) (node (node (lf 120407060603027) (lf 1071957875780075532) (lf 120407060603027) (lf 120407060603027)) (lf 12953575599) (lf 8121147447) (lf 1053941275965440052))) (node (node (node (lf 7158066364012550996100) (lf 1103469878763061256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 828750302701420570) (lf 56628540137507) (lf 56628540137507)) (lf 129207314784459) (lf 3342667)) (node (node (lf 647185) (lf 134702523875376) (lf 647185) (lf 647185)) (lf 3288719399) (lf 1744981) (lf 837769595309211702)) (node (node (lf 46732801187861) (lf 7674728314962298044424) (lf 46732801187861) (lf 46732801187861)) (lf 1098977826827436180) (lf 130307900137643) (lf 837755300651417628)) (node (node (lf 17594132414476) (lf 6051252713483388846100) (lf 17594132414476) (lf 17594132414476)) (lf 106115288670369) (lf 16510730430) (lf 981884782378696758))) (node (node (node (lf 11074183301) (lf 1103472078054785036) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 8781623044573571514400) (lf 1450149) (lf 1450149)) (lf 42336164282380) (lf 9329115143)) (node (node (lf 1433759) (lf 5460866824533992112136) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 1777753) (lf 105562176946240)) (node (node (lf 5838921751) (lf 7231790286609372577804) (lf 5838921751) (lf 5838921751)) (lf 9076653869361651826838) (lf 13503516619794991923246) (lf 810742498980167724)) (node (node (lf 2080595991) (lf 936849887495585812) (lf 2080595991) (lf 2080595991)) (lf 8338874188302428700867) (lf 3326221) (lf 918839885153534016))) (node (node (node (lf 1187977) (lf 1103500665894404116) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 8781623047872106397734) (lf 129204227498147) (lf 129204227498147)) (lf 6375989323) (lf 810742494416699403)) (node (node (lf 10805715085) (lf 7231790284410349322248) (lf 10805715085) (lf 10805715085)) (lf 11879686289) (lf 12913148743045081579550) (lf 6711590923)) (node (node (lf 5972959241) (lf 5903651734897633214476) (lf 5972959241) (lf 5972959241)) (lf 102816351084699) (lf 2023669) (lf 94566053969964)) (node (node (lf 10625612834976808796176) (lf 7305631311597431685142) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 56630687948871) (lf 3195173) (lf 116555078352980)))) (node (node (node (node (lf 1204357) (lf 1053962167626055770) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 891813891356016662) (lf 55528894275619) (lf 55528894275619)) (lf 972891882010476680) (lf 3178821)) (node (node (lf 112710479126669) (lf 134701181026340) (lf 112710479126669) (lf 112710479126669)) (lf 97318390292621) (lf 14027432081) (lf 954862086377865268)) (node (node (lf 14161207443) (lf 6272631650169745866760) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 6778552356) (lf 128650914381835)) (node (node (lf 120409073868947) (lf 6051207677487115059220) (lf 120409073868947) (lf 120409073868947)) (lf 12819325087) (lf 2023607) (lf 98964100382772))) (node (node (node (lf 2483101701) (lf 1103478674856214536) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 6272640667264605274138) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 129207314768067) (lf 3260753)) (node (node (lf 647215) (lf 134701986332720) (lf 647215) (lf 647215)) (lf 4228243499) (lf 48384216432660) (lf 954863185889493046)) (node (node (lf 99516339626117) (lf 7674755336560062316552) (lf 99516339626117) (lf 99516339626117)) (lf 531458844581576742) (lf 1071986469458690250) (lf 954848889755303964)) (node (node (lf 88521223397517) (lf 7969714097152671875092) (lf 88521223397517) (lf 88521223397517)) (lf 106115221553312) (lf 3227907) (lf 1053942376416755766))) (node (node (node (lf 1105927) (lf 134702523580428) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 8781623046772594769956) (lf 12416589961) (lf 12416589961)) (lf 130305886822541) (lf 810733704162213916)) (node (node (lf 1187857) (lf 6493884492663606050824) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 8120901717) (lf 112156897542155)) (node (node (lf 100065692762246) (lf 7969660049559096819724) (lf 100065692762246) (lf 100065692762246)) (lf 12953526455) (lf 62129856716849) (lf 918828890037256236)) (node (node (lf 6375596055) (lf 7453367392674450538516) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 3260687) (lf 981890279936835648))) (node (node (node (lf 352267) (lf 1103500666028621846) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 1071957878195994672) (lf 129205167022243) (lf 129205167022243)) (lf 7449862223) (lf 918828887084204043)) (node (node (lf 11879456905) (lf 666607517949919240) (lf 11879456905) (lf 11879456905)) (lf 1466419) (lf 14564335777) (lf 8053768203)) (node (node (lf 1269787) (lf 6493947545257412608012) (lf 1269787) (lf 1269787)) (lf 102816283967642) (lf 2023651) (lf 8633913994989921583156)) (node (node (lf 106113677893777) (lf 6493992586751244533782) (lf 106113677893777) (lf 106113677893777)) (lf 13893165251) (lf 3227943) (lf 981901275053113428)))) (node (node (node (node (lf 1204359) (lf 8053981284) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 101165136855062) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 58829979639883) (lf 3211591)) (node (node (lf 112711552835717) (lf 134702523793446) (lf 112711552835717) (lf 112711552835717)) (lf 130303739076749) (lf 6107603027) (lf 981883684142137396)) (node (node (lf 1220629) (lf 6494019600652427411464) (lf 1220629) (lf 1220629)) (lf 3557064724) (lf 1925227) (lf 6641602571436743295004)) (node (node (lf 8043618171440365453450) (lf 828744804740546580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1581121) (lf 991320) (lf 98964100481076))) (node (node (node (lf 4630618117) (lf 1103490769484300296) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 7010528444612839030810) (lf 11879637157) (lf 11879637157)) (lf 8634058123378647646346) (lf 3318163)) (node (node (lf 1302673) (lf 134703731900490) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 1098995421161226388) (lf 100064618643510)) (node (node (lf 810733704834072708) (lf 5682263784414951669772) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015777091735) (lf 1071985919098699946) (lf 85769960734748)) (node (node (lf 87971467575436) (lf 6272640663966070390804) (lf 87971467575436) (lf 87971467575436)) (lf 5033746499) (lf 3211529) (lf 954865383637680186))) (node (node (node (lf 581639) (lf 1103472078591655956) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 855785095410728998) (lf 828759099600830600) (lf 828759099600830600)) (lf 1062962225558880396) (lf 954848892238331932)) (node (node (lf 5435957261) (lf 7674476113383164837896) (lf 5435957261) (lf 5435957261)) (lf 11215908654132681342992) (lf 50033282596890) (lf 112159515148364)) (node (node (lf 1543675913) (lf 6051207673089068548108) (lf 1543675913) (lf 1543675913)) (lf 34638576050203) (lf 7583957040) (lf 981879283612598316)) (node (node (lf 12819112095) (lf 5903651740395191353366) (lf 12819112095) (lf 12819112095)) (lf 117111747289283) (lf 3277079) (lf 105561170247744))) (node (node (node (lf 1400971) (lf 1103473178908606496) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 909834889216999492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13893198023) (lf 981879286095626284)) (node (node (lf 14027202705) (lf 6493929528659879837704) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 14497218720) (lf 119856096542810)) (node (node (lf 85231410240267290920763402) (lf 7010501415318493364236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 34638576148527) (lf 1859763) (lf 918833286741590068)) (node (node (lf 864779649745649808) (lf 7674593214670058078230) (lf 864779649745649808) (lf 864779649745649808)) (lf 13356277897) (lf 3195179) (lf 116556286525524))))) (node (node (node (node (node (lf 548869) (lf 7517028438) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 765694406333644822) (lf 11476967587) (lf 11476967587)) (lf 1712325) (lf 3211569)) (node (node (lf 80999653353768227677749252) (lf 1103475378200330276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 118759604600920) (lf 24741897609229) (lf 24741897609229)) (lf 1513254010252525584) (lf 94566053412875)) (node (node (lf 1812127763) (lf 8781325793804024987656) (lf 1812127763) (lf 1812127763)) (lf 12148170915) (lf 7181492323) (lf 9329115236)) (node (node (lf 102815008792731) (lf 891813890684928012) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405471) (lf 2023543) (lf 981883680853770292))) (node (node (node (lf 1335443) (lf 1103463281693196296) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 6051252716781923729434) (lf 12148056197) (lf 12148056197)) (lf 120410416455883) (lf 3162443)) (node (node (lf 7527046286980976582794) (lf 1103512761730449446) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1062946280693858444) (lf 14698569923) (lf 98965107179572)) (node (node (lf 5704491029) (lf 101164197330952) (lf 5704491029) (lf 5704491029)) (lf 1098979476296319140) (lf 58830449360938) (lf 810733702887145500)) (node (node (lf 15944730714125) (lf 6272586620770541846548) (lf 15944730714125) (lf 15944730714125)) (lf 106115691389105) (lf 16510730430) (lf 954863184614424630))) (node (node (node (lf 10000375941) (lf 1103512759717183496) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 972878685319921696) (lf 1515687) (lf 1515687)) (lf 42336231399437) (lf 3252619)) (node (node (lf 1302663) (lf 1103496270666399806) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 52232641372183) (lf 102262634921995)) (node (node (lf 954862087519248516) (lf 6493920523659648335884) (lf 954862087519248516) (lf 954862087519248516)) (lf 9076653869361651925158) (lf 1957999) (lf 85769960947740)) (node (node (lf 2214846487) (lf 828759098391920660) (lf 2214846487) (lf 2214846487)) (lf 13624729795) (lf 3195149) (lf 102262635282490))) (node (node (node (lf 1122313) (lf 1103489670777962516) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 972878685722574886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6376005711) (lf 85770967646236)) (node (node (lf 5436088337) (lf 6124985639985762959368) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 120410617757850) (lf 116557293224020)) (node (node (lf 2214764553) (lf 7453160222693544607756) (lf 2214764553) (lf 2214764553)) (lf 105015911276715) (lf 811059) (lf 94566053871660)) (node (node (lf 4362346527) (lf 6493974572352735019030) (lf 4362346527) (lf 4362346527)) (lf 954875284410613892) (lf 3326235) (lf 112158239932492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119853613351002) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8781442895090918227990) (lf 15235113123) (lf 15235113123)) (lf 1777873) (lf 3244351)) (node (node (lf 81000834017453136196747268) (lf 1103489671851704356) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 24741830492172) (lf 14027448525) (lf 918833285130780683)) (node (node (lf 14161191059) (lf 828750301493461000) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 6778798148) (lf 9329115238)) (node (node (lf 120409073885339) (lf 8781623033578455236620) (lf 120409073885339) (lf 120409073885339)) (lf 12953575583) (lf 7986798679) (lf 98963563397172))) (node (node (node (lf 1089541) (lf 1103472077786349576) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 7010483408616565243930) (lf 56628540203047) (lf 56628540203047)) (lf 120410416439491) (lf 3178833)) (node (node (lf 385035) (lf 1103486374122078256) (lf 385035) (lf 385035)) (lf 4228259887) (lf 48384216547396) (lf 837769595577647158)) (node (node (lf 99516339626131) (lf 7674737322161552801800) (lf 99516339626131) (lf 99516339626131)) (lf 1098979476296204436) (lf 131407411962059) (lf 864776898415689756)) (node (node (lf 15944663597068) (lf 6272613642368306118676) (lf 15944663597068) (lf 15944663597068)) (lf 106115624272048) (lf 3162371) (lf 100063075139638))) (node (node (node (lf 13221666949) (lf 1103473177566429196) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 828753601907441700) (lf 12416491657) (lf 12416491657)) (lf 130306155323595) (lf 9060679691)) (node (node (lf 1695903) (lf 5534653800828964536328) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 66526426882133) (lf 105561169854475)) (node (node (lf 84023517546408279781031942) (lf 7305577262904345001996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653868811560468630) (lf 16040943823) (lf 819749698234925100)) (node (node (lf 4228112411) (lf 972878684514615316) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 3162383) (lf 954868679890862144))) (node (node (node (lf 1138699) (lf 1103478675795738646) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 1071957877793341482) (lf 129205167038635) (lf 129205167038635)) (lf 7449731147) (lf 810742500255236140)) (node (node (lf 11879456909) (lf 7305577260705321746440) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 1576312102422429726) (lf 9060532310)) (node (node (lf 48380659286036) (lf 6051225687487578062860) (lf 48380659286036) (lf 48380659286036)) (lf 104466155454634) (lf 2007267) (lf 819754093999734836)) (node (node (lf 106113677910173) (lf 7969714098252183502870) (lf 106113677910173) (lf 106113677910173)) (lf 12027664488512300269574) (lf 3227941) (lf 116555749441620)))) (node (node (node (node (lf 1335429) (lf 119854821408858) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 909828289865531414) (lf 29140078338053) (lf 29140078338053)) (lf 1663051) (lf 3195205)) (node (node (lf 112711552868493) (lf 1103512761596231716) (lf 112711552868493) (lf 112711552868493)) (lf 95119232770189) (lf 1712273) (lf 98965106901044)) (node (node (lf 12013756563) (lf 6493992579054663139336) (lf 12013756563) (lf 12013756563)) (lf 3557179428) (lf 56631493189671) (lf 128652189565034)) (node (node (lf 6862900449933387776138) (lf 6124994653782087483412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12819292335) (lf 8121139288) (lf 98964100399156))) (node (node (node (lf 4630585349) (lf 134702523547656) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 828753601236353050) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8043708269824413548682) (lf 3342673)) (node (node (lf 81605370723245044590002182) (lf 134702926594110) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 7449468971) (lf 119311307415701) (lf 100064618528822)) (node (node (lf 117108525670533) (lf 936823495592640520) (lf 117108525670533) (lf 117108525670533)) (lf 531458844581576726) (lf 1071986469458690218) (lf 954848890963263516)) (node (node (lf 86322065875085) (lf 6272631656766815633428) (lf 86322065875085) (lf 86322065875085)) (lf 1597507) (lf 3318163) (lf 100063612108854))) (node (node (node (lf 73735) (lf 1103486371706159116) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 828755801064947750) (lf 1515697) (lf 1515697)) (lf 1062963875027697860) (lf 819740903416971292)) (node (node (lf 1140957193) (lf 7231754255613330292744) (lf 1140957193) (lf 1140957193)) (lf 62126769446959) (lf 1777877) (lf 1053954470104891403)) (node (node (lf 100066162565254) (lf 666609716973174796) (lf 100066162565254) (lf 100066162565254)) (lf 12953526453) (lf 7584202832) (lf 954857684774584364)) (node (node (lf 6375858207) (lf 7674728321559367811092) (lf 6375858207) (lf 6375858207)) (lf 55531042021381) (lf 3293455) (lf 105561170149440))) (node (node (node (lf 614411) (lf 1103472078994309146) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 8781623053369664536624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14027448523) (lf 954857684640038923)) (node (node (lf 14026940553) (lf 5682272789415183171592) (lf 14026940553) (lf 14026940553)) (lf 3691421747) (lf 1769680) (lf 119856096378970)) (node (node (lf 50031738724379) (lf 828747003226963980) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 2023635) (lf 837768494790950964)) (node (node (lf 10805813393) (lf 8781388851895389683734) (lf 10805813393) (lf 10805813393)) (lf 113263053914246) (lf 3260711) (lf 116556286427220)))) (node (node (node (node (lf 1335431) (lf 128650914381926) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 7453367393773962166294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 99739700883462732043010058) (lf 3227975)) (node (node (lf 112711552966797) (lf 1103489671985922086) (lf 112711552966797) (lf 112711552966797)) (lf 792728653582860428) (lf 6107619411) (lf 98962757812235)) (node (node (lf 3556941843) (lf 7969786148149640167432) (lf 3556941843) (lf 3556941843)) (lf 101716973740197) (lf 61030076604459) (lf 7822194192156302082076)) (node (node (lf 8043618172539877081226) (lf 7010438369321756573716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738356162593) (lf 2007277) (lf 837769594302578742))) (node (node (node (lf 4630683653) (lf 1103492968507588616) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 972878684917268506) (lf 12416508069) (lf 12416508069)) (lf 8634058124478159274122) (lf 3342687)) (node (node (lf 1433745) (lf 134704134553680) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 1098997070629994644) (lf 1053942377691824182)) (node (node (lf 954848892909928580) (lf 5903624713299868942348) (lf 954848892909928580) (lf 954848892909928580)) (lf 101717107859607) (lf 15906726093) (lf 981870488727535644)) (node (node (lf 86321998758028) (lf 828753600833699860) (lf 86321998758028) (lf 86321998758028)) (lf 13356277955) (lf 3227913) (lf 981886979388653626))) (node (node (node (lf 1122439) (lf 1103473178103300116) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 882806693175001126) (lf 1400875) (lf 1400875)) (lf 1062963875027648652) (lf 85771235803164)) (node (node (lf 2214731785) (lf 630578720930889736) (lf 2214731785) (lf 2214731785)) (lf 11216124826914795126800) (lf 120410684874907) (lf 116557292945492)) (node (node (lf 5972877333) (lf 6272568601973985820684) (lf 5972877333) (lf 5972877333)) (lf 32439015923739) (lf 974947) (lf 981879284820557868)) (node (node (lf 10671579287) (lf 6272586621870053474326) (lf 10671579287) (lf 10671579287)) (lf 14295867589) (lf 3162395) (lf 954875279242330188))) (node (node (node (lf 1663115) (lf 1103478676466827296) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 936856486981271620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16040714443) (lf 94567060504620)) (node (node (lf 7674638256168252833928) (lf 828744803935240200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 1859683) (lf 128649974808587)) (node (node (lf 85232590831888008332066826) (lf 828753600296828940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 34638576148511) (lf 1728691) (lf 918833288083767348)) (node (node (lf 1335331) (lf 7969741119849947774998) (lf 1335331) (lf 1335331)) (lf 14564335815) (lf 3244331) (lf 119853613269078))))) (node (node (node (node (node (lf 286731) (lf 8053899350) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 828759098526138390) (lf 12013838499) (lf 12013838499)) (lf 1777861) (lf 3244337)) (node (node (lf 81000833945388945089052676) (lf 1103478676735262756) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 26941055082509) (lf 12396716465226540220432) (lf 94567329103916)) (node (node (lf 10134659219) (lf 5903651732698609958920) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 15772442819) (lf 7517028363)) (node (node (lf 120407194837147) (lf 909828289194442764) (lf 120407194837147) (lf 120407194837147)) (lf 12953575611) (lf 8121147495) (lf 98962758090804))) (node (node (node (lf 1597587) (lf 1103464381204840456) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 6272613645666841002010) (lf 99517413499013) (lf 99517413499013)) (lf 129206509478091) (lf 3195211)) (node (node (lf 7527046286980775231620) (lf 1103478677137915946) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1433647) (lf 14698569875) (lf 98964099989515)) (node (node (lf 5704425477) (lf 1071957875511640072) (lf 5704425477) (lf 5704425477)) (lf 1098979476296319124) (lf 131407546245323) (lf 7822239228152575868956)) (node (node (lf 18143888187405) (lf 6493947549655459119124) (lf 18143888187405) (lf 18143888187405)) (lf 106115691389089) (lf 2015422) (lf 1053942375477067830))) (node (node (node (lf 11074117765) (lf 1103463281961631756) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 101165807943712) (lf 12416589989) (lf 12416589989)) (lf 44535388872717) (lf 3187075)) (node (node (lf 1433735) (lf 1103512763341062206) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 4353854988144777773078) (lf 102263910498362)) (node (node (lf 3691241495) (lf 828743704692031500) (lf 3691241495) (lf 3691241495)) (lf 9076653869361651925142) (lf 62129856929895) (lf 7527082324569524437036)) (node (node (lf 4228128799) (lf 7010555462912068419604) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 3244301) (lf 1053944575440011322))) (node (node (node (lf 1188959098322862084) (lf 1103490770289606676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 101166210596902) (lf 102816082665643) (lf 102816082665643)) (lf 7449747535) (lf 85769960259595)) (node (node (lf 5436219409) (lf 6493920521460625080328) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 52232909938767) (lf 116556286296075)) (node (node (lf 5972959253) (lf 7674521151578461880332) (lf 5972959253) (lf 5972959253)) (lf 105015911276699) (lf 679987) (lf 94566053888044)) (node (node (lf 4362346525) (lf 828750302432985110) (lf 4362346525) (lf 4362346525)) (lf 1630279) (lf 3178785) (lf 1053954471044661324)))) (node (node (node (node (lf 1106053) (lf 119854821310554) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 855785094336987158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712265) (lf 3277119)) (node (node (lf 86321394720901) (lf 1103492970386636836) (lf 86321394720901) (lf 86321394720901)) (lf 26391299260428) (lf 1712335) (lf 954862086109429812)) (node (node (lf 10403111059) (lf 7305631303900850290696) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 6778798116) (lf 128650377510923)) (node (node (lf 102815008776339) (lf 5682272796012252938260) (lf 102815008776339) (lf 102815008776339)) (lf 12819325111) (lf 7986798647) (lf 98964100268084))) (node (node (node (lf 872488965) (lf 1103473177297993736) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 6272631660065350516762) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 129206509461699) (lf 3211601)) (node (node (lf 385031) (lf 1103489672657010736) (lf 385031) (lf 385031)) (lf 7449485359) (lf 48384216547348) (lf 918834388870463542)) (node (node (lf 117108525670547) (lf 7969885227341442498568) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 131407411962027) (lf 918820093944234012)) (node (node (lf 17594132365324) (lf 6493974571253223391252) (lf 17594132365324) (lf 17594132365324)) (lf 106115624272032) (lf 3187075) (lf 100063612010550))) (node (node (node (lf 13221798021) (lf 1103475376589717516) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 7010528450110397169700) (lf 1515685) (lf 1515685)) (lf 112713566560397) (lf 774704907143184412)) (node (node (lf 1695919) (lf 6051162634893771505672) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 5973401685) (lf 105562445381696)) (node (node (lf 819742003734659206) (lf 7453151215494289850380) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115288719541) (lf 16040943791) (lf 837764096744439852)) (node (node (lf 6375596059) (lf 101165002637332) (lf 6375596059) (lf 6375596059)) (lf 55530505150531) (lf 3211535) (lf 954868682172563520))) (node (node (node (lf 106507) (lf 134702523662358) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 891813893100847152) (lf 102816082649251) (lf 102816082649251)) (lf 6375989319) (lf 819749699241558060)) (node (node (lf 14026940557) (lf 7674512142180183867400) (lf 14026940557) (lf 14026940557)) (lf 12953460881) (lf 1576312102153994270) (lf 6845808651)) (node (node (lf 48379988181000) (lf 6125012663782550487052) (lf 48379988181000) (lf 48379988181000)) (lf 104466155454618) (lf 2007251) (lf 8633895980591412068404)) (node (node (lf 10805829789) (lf 8781370837496880168982) (lf 10805829789) (lf 10805829789)) (lf 12027736546106338197510) (lf 3162407) (lf 116556286312532)))) (node (node (node (node (lf 1597573) (lf 8053899364) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 936849887629803542) (lf 55528894341157) (lf 55528894341157)) (lf 58829174317131) (lf 3342661)) (node (node (lf 95118293049477) (lf 1103475378334548006) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125901) (lf 1728595) (lf 98961818288139)) (node (node (lf 14161240211) (lf 828753600028393480) (lf 14161240211) (lf 14161240211)) (lf 3557179412) (lf 61029808136231) (lf 9060679792)) (node (node (lf 8043492070650799079562) (lf 6272568606372032331796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12819292319) (lf 991350) (lf 1053941276368257076))) (node (node (node (lf 1409392645) (lf 1103486371437723656) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 6494019610548032061466) (lf 12282290339) (lf 12282290339)) (lf 8634004080183119200394) (lf 3162463)) (node (node (lf 1187979) (lf 134703329247300) (lf 1187979) (lf 1187979)) (lf 4228243495) (lf 1098997070630109380) (lf 100064886964278)) (node (node (lf 117110136348821) (lf 8781623031379431981064) (lf 117110136348821) (lf 117110136348821)) (lf 531454995955236886) (lf 1071986469458493610) (lf 85768618557468)) (node (node (lf 88521223348365) (lf 6493992585651732906004) (lf 88521223348365) (lf 88521223348365)) (lf 4765294659) (lf 3350935) (lf 864793391090106426))) (node (node (node (lf 188423) (lf 1103496267310956556) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 828759099599880230) (lf 1450121) (lf 1450121)) (lf 936861435992506508) (lf 837755301926486044)) (node (node (lf 2214731789) (lf 7305541231908302716936) (lf 2214731789) (lf 2214731789)) (lf 62126769446957) (lf 1794139) (lf 112158239719431)) (node (node (lf 819742003734659206) (lf 8781316788803793485836) (lf 819742003734659206) (lf 819742003734659206)) (lf 105565532897460) (lf 7584202800) (lf 954857687056285740)) (node (node (lf 10805829787) (lf 7674755343157132083220) (lf 10805829787) (lf 10805829787)) (lf 11953868503918561476612) (lf 3326223) (lf 105561170165824))) (node (node (node (lf 1155211) (lf 1103473178505953306) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 891817192172601406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14027448519) (lf 954857688331354156)) (node (node (lf 11879587985) (lf 5903633718300100444168) (lf 11879587985) (lf 11879587985)) (lf 3959857203) (lf 1769632) (lf 119853613269003)) (node (node (lf 50031738740763) (lf 7010456379322219577356) (lf 50031738740763) (lf 50031738740763)) (lf 35738356244535) (lf 2023603) (lf 8633941016587685855284)) (node (node (lf 12953329821) (lf 828753600967917590) (lf 12953329821) (lf 12953329821)) (lf 14564253893) (lf 3309863) (lf 116556286443604)))) (node (node (node (node (lf 1597575) (lf 8053981286) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 7674728322658879438870) (lf 12148056227) (lf 12148056227)) (lf 99740291179273090748661770) (lf 3260743)) (node (node (lf 6346382602072256233604) (lf 1103492970520854566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1062946280693907620) (lf 14698586323) (lf 1053941275965161483)) (node (node (lf 5704425491) (lf 891813890416492552) (lf 5704425491) (lf 5704425491)) (lf 101716973740181) (lf 60480320979018) (lf 774704905868115996)) (node (node (lf 1286173) (lf 7969669061156398088212) (lf 1286173) (lf 1286173)) (lf 4362584112) (lf 1999084) (lf 864791192066850870))) (node (node (node (lf 4630814725) (lf 1103496267042521096) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 828753601639006240) (lf 1368229) (lf 1368229)) (lf 1679437) (lf 3260783)) (node (node (lf 1695889) (lf 134704671424600) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 52232775721031) (lf 100064618807350)) (node (node (lf 954862087519248530) (lf 6051198665889813790732) (lf 954862087519248530) (lf 954862087519248530)) (lf 105015642841239) (lf 15906726061) (lf 85769960849436)) (node (node (lf 87971467526284) (lf 6494019607249497178132) (lf 87971467526284) (lf 87971467526284)) (lf 13624713411) (lf 3293449) (lf 102262635151418))) (node (node (node (lf 1237127) (lf 1103475377126588436) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 891813892429758502) (lf 58827831877675) (lf 58827831877675)) (lf 1695823) (lf 981870490002604060)) (node (node (lf 3288473609) (lf 5534689829625983565832) (lf 3288473609) (lf 3288473609)) (lf 11216124835161333678096) (lf 14698561738) (lf 116554944118795)) (node (node (lf 2214780937) (lf 6493929530858903093260) (lf 2214780937) (lf 2214780937)) (lf 34088820293674) (lf 974931) (lf 94564845912108)) (node (node (lf 12819095707) (lf 828747003898052630) (lf 12819095707) (lf 12819095707)) (lf 13758931077) (lf 3195163) (lf 112158239801420))) (node (node (node (lf 1155085) (lf 134702523744288) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 936857586492899398) (lf 1417261) (lf 1417261)) (lf 16040714439) (lf 1053936877918584843)) (node (node (lf 1204243) (lf 7305586267904576503816) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 6913040483) (lf 7517011979)) (node (node (lf 85232590957989897477251082) (lf 6494019602851450667020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 11732417495893935505438) (lf 1108019663920054450) (lf 954862083760619572)) (node (node (lf 2617548835) (lf 8781397859094644441110) (lf 2617548835) (lf 2617548835)) (lf 1712327) (lf 3260715) (lf 119854821228630))))))
set_option maxRecDepth 524288 in
private def p19117 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6540cc811709bd2dae2dc806696d315ac2cf4b6783c205425b2c03300cd2cb62848b2c96c716042cf4b618b26168a56dc07305662b6a57bc07305660d6c57b4b5f86020c925aec4650c752d6e02f81e101a12d6629e853896af15342d14b55874a0e625a9c0cb03f505ee1ad81cd02f50e161c280d096a304f40a2810b06492d3e1db83ec969b07841a54b4b888e021a5a4c2fb06c12d1e262814c968b00941144b3b96760e621dec3bd07e92d0e1ac8398968307840aa429b8536167a59fc5bd00cd2cf62c1835696770b3c2d14b398a7e0a7a59bc1e10be92cd63168484966714f42cf4b21804a0444193822896370dd41d045fd86b20e6c1cc45f980e60a0410085f8878717f403343c187860f042bf4b17808e0a6c22980a2961f073c31d4b0b85ea0c52572c0d900720a1c572434b820e05421a1c3430aee0d2a2fcc2a90bf12b960378ae495cf01bc5904ad180b22b42567c059159d17de06b85f68b5f016c2d7426180e60982570c0e10909192623284888c8f0ab4585464580ea2b82321c2b7163519062358ae68c7b01bc58b406780aa019a0bdc07102f508be02c822e811301bc044408d80de0232131c07304c505f6038817c830301c40c043ef80b60fba042c06f0109107e03a841e87db016c1f643f180b60fc20bfc07102fd08d602c823484670164119414d80ae053220ec0750839108603a8420810f01bc043408b80de022a132c07304c9108e03a8422801b191400645ed8c8a17b231dc647161d16b632385ac8c4b191c31246118c2218f231ac6110c69185e30886168c7318ec32146158c8218e22f4c6410bd116c632485b08bd7192430a45b38c9217aa006c5b3001916c62d8800c8b5b16b4006462780b2189a55ac07b15692ac603d8ab0956701ec559443580fa10d2053c077014d028e03b80a28653160c194432b8b060caa21bc07d086d10ee03e843a8473018411c427d80f609f213ac07b04e909de03d827684f701ec13d44b98b0212e213cc07b04f1055e02f8156814301dc050409f80ee027a052c0770149054602f8150897b160425e44b78b0212da25dc58109750c9e2c18326865b160c19643258b060c920cbc079032d065603c8194833701e40cd4aa38b062a8a544c061151117e62fc82629663163c2b44b2f83b217d602f85f4965b141c0154b2b820e054e02f815296530d54114415580be05520a7c05f03b2053a593c541053d181602f81d902a917ee30285fa8c1f150422a44e789ce183c1c0437f856e0dfa1fac06307e917662ec860c964b14fc150462b8c2218aa2eec6470bb92c8e03780d9050e00e40424b03804e0f9257bcaf704c908c602c8230816b13b405a8b030c71174e2e980b4964317bc0444b1f81de06fa58ec6190b712c462ef861a95c30eec5884acf95c202d2313c2b1159d174607d85d08c3b192431345d180f60af4068443980fa10e22e6c0b50b9a174432386450b72187458e83ec887b01f421e4b1b839a01c458d4b1d800a019a58dc10506622b8a58cc5910ad12c5658a843c962f00bc04445fd8b7a17f258ac01f01a1175e2eb80b4962702d42e686470b72019a588c51d08452c3e2e680b48987130c2b44ad195a208c2307c60f01692c362de860696170e7416f4ae195c208ca307c5d30c82183a56cc00d016a2b642d846018c761802311c6110c4517be2f780b48b9f173c05a4adb86b602d456d817a953702d42448a9b0b992c262de85c684c30d6c1304b0780e60982582c6350c22172a2e4c6010c761722581c6410ba517562ea80b4954b0bdc18b45f98bf22a9416d4b0185ee0d8a11dc23b06892bfe0fb83b0959703ac5654afd85ee0d8257dc47901a116de07485b695f30bdc18a4af7816a2b642fd4af58c8e17e22f9c6450be516f632285bc95c7015c05a8ae30299171632485c495e717c4578c6490bf52b8657085f295bf07dc1d945f78386068c05a80870bdf173432385c28b6f01dc020809e8b6b188c05a85b70bad16be2f785f70b5e16d42dc862115bd2bbe2e880b495bf2b7c0334aed8c8a1872575c1e115d3017c19d815495cf0eec26283f095cb021416d85c50c0b192430245d98c8a1762571c5d915c319142e846098b6a182256fc00507dd2b2e03b81b71595178e32085e295af2b5c2f74add8c8e17ba2efc6490bbd1866323861895b7177c56cc6490b9d066603c81988beb041c0a745db8bb619042fa4ad78c8e16e256ac5b50bed2b4e280851e95a317dc05a85b50ba9067603c819c959f080c117419d821e0672566c2db016a180c32385cc9597011404f4ac980f20672563c5870b2d2b162c083dd096d2b0e17783b29583161c2ca4abf82ea06a255dc58315752af624c84ae95770c041934ab986de0dc41878276956f0094013850a8127024c0fa81ba956b0834164827695670b1c13a4ab1858a09da309c3d7001a184c32385ac955f12642564aad86de0dcc03d8205058e09da555c38706dd2aa603e847b078a10f2553c58306aa0c92552c6470c05187e30f86410bb52a8e18183248ec715043b14aa1821a12a231bc6470c6d2a7e083813c953b121430c8a9b8c8e18b213cc529059209e254cc4190a452a5e2b78a958a82167a549c41909b52a46247849501a12a3e2c4859989a21662546c4a1094600aa545c2fb06ee0d7a544c209058a08e2543c2d70511) (ReplayFast.packedGroup 6 0x11f429683c9086d1b0e2c3858910091af638584f88d1f05d45fb46598cb2048c09487308cb31c84092877e8ca31a3c32881290cb11a3e09281230d1d1ae604181ae8d671404286455f8abe12ba357c5930712169a356c50f0abb15742cb469b837606e402280a288b710ac22d469389fe143233dc30702620caa33cc5470a0a147a33bc013160519c60d0807700f60ba4336c2210539197e110832c8343068432f86c68ca704945fd41a1834a194c0d080810d0e19a43368bf90d0e069433482fb02ea19c45fb87148ce301f403b853d09221162336c07700f21b6c0418a310df605d44ba466386ea169232ac65512ce11044b146558886111450f46538d86068604081a1034a197432a86530d661adc2c48b968ca7160432586b902ea01dc03d8079147225d412f80830d7a2ccc357464f8a8a16a2266c3d30a190dee0f181ba834319c40d084cd0ced0686338808117da192c33d8079034a193c0ba867913bd02065f6808103420dec331867106aa19b417d86530cee1a2e09483168ca70694325867b06aa19b403c864f0ca6048c0ba898f0cf3052c33c44cd8b16165426686788cc70ba403b807b0cc60a72344c4d5096d198e10883550b2e162c57c86888cbf1ab432ec58b0b2d196e17a83628caf0bd418b4653804200441aa813a875701dc03c81bc834306841bdc6ad06aa1a2c17a81a50cae0d8e0918316834306840d2c1f706f506861aa827f17da004401181a107560e9c1b181a50cba0084008813b00ee05d41ad865b12920a0c4e341a5874e0eac0108011027609fc03b807b004606943448123128626fc1438b29136906960108011027601dc03d80790ca605d40d2865b12860a1c32f465b8cb6192c091869a8cbf1a4c4e189b5066208f44dd465392e2277451b8a3b06620a1c519823d145d0d8e32a82fb0ca60d8c13f8011004619764b9822912d9194e32e814b0cbe0d6c329465f80fa01ec03c8a0309c6281426c865e8ca7194c13f8077002201ec01182290cc6085c4bc8a4e83430d540d086530cc61bd610b8af883430084008835502762fb403b807903421bd44bb897b12b205644b546f586aa05d4518869b02ea0084008813b04fe01dc011812304521bd410b89ab034624fa4bdc283050a069c5148247144925de03b807912760a0c14289a7048e268a4b7c95912de0cc44bb41a580ee01ec4bf81a5137d25ce03b8079050a0a044b9497992f60a0c52841a180f6289c0d081a3034a26b20d0ca2700ee01ec4a181a112f1265e20c851e8c9701f403c864a8d27265c5fe83a71339196e32d812502461a4a32dc6530252196a5fec98f1272068c4c84997932e0d6c4c74bfb8932269626784ae81031b1c04089a50cd205d45fcc6fb146301f403c84e2935304ac18b44c78b22052c26784c6934b1b0c17d807700f20d5435481bd06fb046c18b437b80ee01e40dd408180ee01e4040866906aa1aa44d2837d0d0e0dec4b682170e0925b603b807b00f225b45178283146126961aa86a904222be2325c49f09c90df603b807b00f20a741bdc3ab03750206040837b033e01dc010801100f601e41aa813b0d52048c49d89a3050a26921bdc19f00ee0084008807b00f2091c1aa813b0d52048c49d89a705062692040c6c305f60d841bd837d0101105e24e8a9281031a1c03b807b17f21a1c0cf864b073601f403b806d0042004403d8079048e0884150813b0d5214fc2a081230e2a1b6c49d89a9134e020420b8acc97f30ba414e4bf784be0d8a513c07700f601e44b88a27034e26925fac5010a1d2fce2c5833497e3160c2cf4bef804200442c1858102852fb601080c102ad2fae24d84ae86bf16d41f6420d84be0d7a105c20b041a15fa2d6c05903fe16b25f4c07508d618ea5f3c1ff04352f9607b8be383b603425f0c1db05820ea41cc4bdf8a0214425eecbcd01a201e41b94bdb888611044a54bd985ae0e7a5ebc95302c624e25eac0f901d62542583c281160d2f4e0178443010d2f4626c841c979f012c0a04b09961202125e6c07b058e03425e5c5b10b7517ee15482db0bf62c1a5e4c2a904020a041314bc783ba043c0ab4bc583be0da4163839897870a6407680a2978302740df4bbf89fe15a25dec4ff0a1d2eee1108324828b04240ca413f828a004c09f4bb987ba12f25dbc49f15892ed624f84b6976701bc0398bb1842e0a325d7c49f09712eb618183729757127c25d4ba986060caa5d3c30106512e9613683729747132c27a4ba183ee0eba5cfc42b09bd2e760c684e0973717ac3174b99895e157c2ca4b95826a12ea5c9c49f09bd1c2e0fa81ef01a11c1e0f184f88def04dc19546ef85ae0a2a370cb930dee1c1c5ca86e11732168c2a286ef0e1506b609581ac8ddf155424084f5099616542c486ee97331614377870b172f13342ca4b95972a16142cb870a972b127c26f85810b4e168c167847d0aa2149e293859e972701c403a84db093a1bba5c8c26d0a692e3e2c48594971b081413b4b8b80ea01cc2924b8985d20eb2292c5010a492e1e23e8550970b126c26d4b8380b218845768ad515de001c1184b8180ee03ac0684b7f86b60e025bec5c50c352dee1f78b1d00cd2de602b84c50c82187c0a64b77808202825bac2c316e711e42a8414f821e053a5b8c1dd021e06525b7c10903ae06c40ca4b6d81b600ec2238088822f)) (q (ReplayFast.packedGroup 6 0x14741e68c910ab1324e2a38c8e8acb085c287c3150aca143a648c48108ad323e280852089271094271448b8916124a646c1290cad322e2a1859e99131404643c2f5093a2c62642cc4d06e6009401484a90415320e0dc81bb190301140a04c7f8226054a63ec37504ba1a0263dc4190cf12ae61c38ab898f3046c0dc4c7789a62e6263acc7509b50c3e0dc81bd01d6028a00cc36f06e200641878c68803301e400c8c6c98e331941b64c6998e231a2011c0790046313263ac173182d31ce28285470a411db62c585890ed931c60638276848f0ebc12383b098df076c0dc4c6d86de0dc403d8c6498d701e403d837098d331940158c6783123132632c30f062200aa55cc37106de01ec2bb8ab8982f305c62f4c63870e0eba55cc38715720dc4630c2c90b49317e1c385a683e707cc1d84567899612f21bec4970ace0df262ec5470aa9316e0b98a9296ff046c5bf437d86fa12ea62cc17318af0c241c7836e98ab0c241c7836c92eb0dd44ba455985ae1562629c2d70aad314610b8bbc98730a1c18d4b4b969630e2627c1b1032d31361b9836f058e09da625c57b06d931261088bf4988f12743f74c458936310e24c87fe98830f4c4e14b9982522e6261fc3d3096130f6012827698772fac40746d581d6027a369c69f0daa11f43694c39870e19d20c8c191072630de2708c358aea169a619c1e3163530c61d1828f034e0c6a617c07f035d04ae0958560985b078c1d14c2b8f4a309c3ab4c298b0a165a023c047014d309e10b8b0a87930f1c1e44c2588fa0342611c57509c13086168829e983f11d427a4c1d81de028260dc4a70326138260cc4150a49305e2bb8aaa982b11d421b4c13871e30462c985a6981f1264606c3d30959302e2be836e8ceb19d42d34c098ae2167a5cac36d03be065a1f1c3e31729301e5b784f685270a54149825a980b0094564431985ea0c62249c49301a1156e240855a9807009c00b814098030774087819696970e1c5a545618ac2165a5ffc4ff15c92ff624d84b0966313fc17a8b3097f32a842bf4be5892211721efc3df08b92ece09586569763075c0684b7f84220c6a5bcc12b0635082610482c504f92d2e5f685a8967f02f405d827d004a0652590c2c90b512bde2b585a692db03844b64adb839a2b6a573c1cd15ed2ad60838b208b6b11bc2da44ef88ca13ba519c1d316f125ce1598b7e900b14fc573470f807228ca37fc1cf10091bf606d8b4a8dd70b045f244c78932131a130c2b304c1192607286488c8f038c323464588d21912320c05b0c811b8e2308b3e81af00dc06b46df83b2054234cc10f12e518f606a863c8d030c0c1b646738a5e2ad2335c6990ce61bfc335853f0d02085c0378073051a1a0236ac439086e00a41e38b9d04f51b4e2d185a90aea0da427045af8a2e16ba350c18d09c51a7e0c684e10afa0dca34ec07100e62c0234cc6730e1e19cc5c586fe8cff085c35646758aee0db2339c66b0ce601d4037867509ea120422446758cfe135433a86990d221baa34cc67300ea01bc1e9844a8ceb01bc03986e30a7e19d45d886de8d2f135427a468d83ee13e2339c6730da614f437f86fd0cff01d433c86e08ce72ecc339853f0a821a32339c6730a7a19fa348c12917f519fe5c5867e8d1b2e2c36a466b8d3a19ac346853d17f119ae03a806f08921a7434b807500de19ac346844b079a0f4c5fe86908cd719ac350855300ea01cc29e85230d3d1a5e34c807100ea136c24e869697fb13545da4bf997161a7a335c6a10dc219ac34f80750cf119ae03780730a7e0a2c3354bf786060dba5f6c47d059214c42a845af936216ba390c2030e412f9e1e98bde97371aa438286690db604ac1e98864972f1fdc1e987e496f707fc15b822e96ef03a45bb4b3f8772110420e4ab184122ac2594cb6107312c0e29e8507085214ca573c26d053d2a76024809e8b8f111c06d8463076e171c54e8b4e8b8f111c01d80db099e0f5c5cd84848b6b01c402d84bf039e16d45a74149876e118c223803b16da2b9c2e3814915da0fb2572c2f50ad125c628b8970904f209c2cf4a5183660282520c32f178917b614381ff05562b94520839b0b8e17b42f98be7045e0c4c1978356949f114c2cf4a41850e021251dc4cb0b3528e6127832a946f0b5c1d140d7834e035c0434a33850e0222517c951145313cc513c15f127928960ff822e943f097c5454a0584062b42501c2170635277600d800f0b0627724fecbf10036003c5b1814093bb16040a048db9266111446d497f8b2625fa2b0c561062d17de03885f6938f150404e845c9387126c25649bb8d061a9410b87009363002c0018b7a9347017c02e89a2935b145c48249378b7218641f6492f80c6017449b8517125d0b7658682dc9357018402f805d123227f40af8a4091cb018402f805d11ca23e40b4899491cb018402e816302ba23924d3c92302c223f24d1c9a3134e23a402f805d02b223f24d3c05f1346017448649a39346057c0b2899a934726c40ad89e6931f0e1c1d8497f80c2017c1c78309069925ee030805f06020d224bcc58d177d16be2d7823092ef15e42be820e92eb0c241b7497383ba05424b8c2b9046125b62428b3f0c6125ae1df843492c7164c2d2480589b206021c0c1d505760e023bfc1cb020a0532398c05703a617521e4c3c90afd1c8615882348e2b) (ReplayFast.packedGroup 6 0x72c0e188f6843b015406f82a90ba501060208c94800b0a1c00580050be217142d9870f043a140c1e7850c99a3042408684e096bf0d445af4ccf900e133c3fb4c0d8aea30322d7c4710b5d333606a806694330b2413e4a0b939a169a4d3c4f501f213da48ec9a702d6057c50c48fb91f605ac0af8a0a91f723ec0b0891c9997101427d4105820a05f2664c20b04e932160ef8369022d2c3626b819693c32c3416d4999838e2782473c999190a239a2fdc201050217ea663c159128d2b3603982a905022b3253bca5f066229da30bc6170b9533160218140983f11ec1e283f4801300240058ad08a9711cc2a54451983e137a16ec0df05ba019a1f1c45107c5330e54684b6998310cc26f4215842a2be265fc34f16bd013e0278384997b075c0ca4b1380aa2c4a65dc46907760fb25a3c1d3168d26660b2815f13310cd617d83349973037c0334cb78e122ef43804cb586f20e7a605c18d181532ce2ba8b9c819314c421b40c78192031c29f855087d70fa41f58ad896d708445de491f922e145c48f45ad806616b45b54cb1880e12ea5e5cbcb00cd2e4629f8b9092e707344b9470f81b21c3a22dc53d08b530e608386de8bdb03542f6414980ae05221d1cc39074532be17682e501a132b626a84f696eb2dd42d44cab8a8a1552654c4cb09f51e9e3d387b2994f099c1b84ca583f227323d3ca8f0f4d0d8e17b83628937126c64ec125095d27361c6838b01a1248e4e6892302b6286264cc07900fa139264bc347047a0d3264ac0e9014532160b2815911f531a60fb81be980b075c56449ed809a05024d9c281073d240e6028274870b01f4481418b83160e1237ec03b0df9267e18183269223077c5644903877e00aa478c903136623c40af899e92072444481816513d924460ac815b12213126163827c96cf31243a543c7878e10d20c1c34916ce0d1208cc1830372076408c4c43988e310c3f94c67830e1382630c10315b5083617b820c98b70d2462cc1130afd31263ba825f0f313106096802a985b0c14183802a98570c2c186802a8f9b04dc19647558f9a1d52097ca8d005604bc25c4459813a1162606c57d06892f7e085810d0afd2f3608481ba95cf080c5734385894e13821c1c38307092e8e29f859e970b024417682a08eab1d543e747cd89a61f3258cc4a5086d1f3626887cc8fff1fec267880a8eab133c3e8464f8042193a228c4d309a21d52226c44d0b3d006600c849117450f8e3ab84cf0eb10f6e24884f484df063427240238a8a323a00fc767042e1e5200ccb19003e16042cf8543179a008c2be84b9096e0f8c1ed8451003206c427d402380460a3c1b687ff04de0b242d28575096e0f8c1ed8c688fff1ffc5c24bcd803e16042cf854316322f342be84b708a213d25e6c3930722008c5c2801d189a2f340d88bb8979b124427d4b85891613d25b9c44112d92c6626a801e962b11f458a47ff803a09da383c14b1431007e2cd801e8da73284192401f803e0c2418182f30afa2e74369868b18551b4e3c887990f1e1dc462385011631193e0088141075516ae2be8b9c89fb1dac10b879a8927202460787e687830b5c616428f872606141b74093977a1f5a00fc01f012615ac6454093803e024c147875718821d4a147c093003e311c1e08501051e0c4c2498c41193a12b662a838f0b55124e62387ef0fba32445498c590f490f063fc8c0d0fcd0a3e049801f09260a3c620877d075f160c645428f988e1e0c3ee858318b63212049c01f09261fcc64a87fe803f124c01183af003e3124623809303ee2ae41c383b1030a0db415e8277003a122c34640938b26161404987690e9a0a362808ae48127124c62485930046085c0498173030a136c20a828d079a0a3c3698c270d7d0a3e1c88b2106d90a362568bdf0ff1024e011836f189a0dd41c88393003a1c1a00fcc5f075e0f0400f87570d221d6200fcc470926319c0118217012605cc26d84150b4e168c1c88545003e167424884f90366116200fc185003e15fc27e8511079a1b4c38886cb051e1c5a049c49300460dbc6268373012632141c88393003a09745e6859d09160a3403f85a308fa11621e0c3af09261fcc34887fe875f0f041d787990e961e54254879a875f193c0fb838706aa0eba327c64f0e221a0c38b84a90e11193e652818502e6008c32787570ed21dac3b385470d662e141e684150da60e4464c836c8c9f32940c28023192e0db412e8b731042193c6474b7398c20b5c1d181e30b5213e41648b72988f126c6234c9786ea0e44383cc9709161c1a652c023155a0dbc626832b06ea0e441c9801d0236122c27c81e3192e2fac3ab4c9787421f6c630c7d909521f5a1e0c49307821e42624c813102a1d7440884a98a8e325a1e0c49310261fcc3ff8499095e046c624832a803f06142ba84a9003e0f041e386d3072231841b646d38916115c0d984f88927008c0c6836f189a06443508391003a1b4c049849301a1328e0c6836e9943087c112802a993f2c1424245ab84ba16ac2904c9d8efa309c3d04c9b8c4a170a64cc25d191d325e5fa85570502323a2d5c5450b5531e60b98c78992b303c3f041f383e60342144c25d051113ae2e9861509d50a3e1478ad298cf00946334b1580fa2c52648c2f516312d160258b44950f0dd45ec455984220c92147c41505ae0a3c03f8a8717be))) (q (q (ReplayFast.packedGroup 6 0x18fc314854b0c8a0cf628d830d128502ae277895112aa11d44a784d901561854276433992ae043c49d8071015a0734148894100b211cc2eb862b0baa18e44aa83390a2e253460f83ff129e0fe44a884d90dc6252a19cc0ad0a96146c087893b039a0dd4148894100b204440568025061a250c101835b0672099428e894f140a009c00d80210382117c23384370916254219cc071015a03fc2ff8af10bc6173c0c0847108da135c4a68aa9129d0c361b7827c85230cf40a6424188460d64682414d83820552056c2a7004a02b411c80ad048225141568338815f053430f8cba815b0a9c4a082b912ae02b42a8895512820ac44a182b912ae14c44a7851b056e2524057836912760d6415589450382008415380ad15ae232c00d86eb127a17444a880b301fe136437f85e50c56108c21083bb17b625341fb8d10815f250415589450382008415380ad15ae232c15b894900361bac49e80d10562250c15c8957004a211c13e8ab305da0e641868b7b02263482056c9410572255c23e894f08fe25341dd89550562250c1558945056e252405780ad054e03fc012854d04ee09f4148835906d224fc49d81ff0dfe178400680331a39174615c8957038211e42e84b7b8b4214bc2bf4ae983822f5c574894695f7074c0e789391276043c54dc1c102a1191e0e48a9a846b0ae426285170469180e1618afa8383180c4a88cf90c0625440e084ef81c234720e0c4ef129a070420188ca838307044f98941056e191a0e0cd1b09de25340e083f70c87252c01a8b1300ea3372277c60312a2190c49c81d9127a039423181dd127601c40e089f3128201640f08949056e18ec316895509de232c242843f0ba6185406684ed09ae13644a78b1312d600d44a544ef8c06254423186431272077449d8071038227cc4a0805903b224f407281e112920adc2e9861512aa10444a984bf09dd190e321893d02be3472321c60312a2118c4f9894112b6075c0ed88cb127625544a480e1098a190a514c33116f5180e68e86030c8f348c4a44603945224e40ec893d01ba077449d807112aa27cc4a082b7090201640e08d071a36251c200894d08de18ec3018255128a15543234a299452346a691c1db03c224f4690c15f1271082e105827c9a3f037c68e43398672252268ec95b1195341e6838d1b92a62f5c0b581d91279341e2398d07127a07640eb81db127224ec4aa894913e6251c4a082551a36347a683c9471a0e09144a04d0788e6057c49c8401129a03740e0805503c2252415d81dd127601c45778aed1a3a101c68383ee9a3b145c68e4d1f8c86131468ec401129911ce23989549a37037c4a242418482251a68cc0e11625345e23f83f49a2b07840ab441f88c20ee420f477f928a09544a34235846a176c3bf4c5982223162689c4c51a152a6e2328a9a87fb25445ea80f507fa24f44658d1182d6254a5aacb55128d08f64a3823d127d341628d827c95af017407980d0838f071c156863a84672b5c11945d185560ac44a285d1128533ee5ea8cf988c611844a68cdd983e253a310c10f02a1053e0ff82ab08c6016c073847d12aa253c03a814f127a072431d862d08c612142058bda829f01d4231805b1a0a18845768ad515de08bc0e981cf065e24e40a7893a9323016c4a280e70066019c2dc8add19ba250415581ff19fa08bc4ab832f08fa25544a78be903a6073c4c8893899bb2514073803300ce16e430c845f19f6255c23e8955129e01d465d84c51272337434c8341127625240e68cf89a1f154c2444d0d8066340a685c1571271342623789549a0f0edc4a54d059976255425f841112a5340e0708066867b0cf44a343398672251a502c0731409340667e824c99ff002c4b84cfd81ce0ae42d7424d919609344a34cfb928a0abc07385af148b25044f9c245128d279e0e0815493232f1c49d495f92e225324adc259128d2436522890d02c6279a3a4c16302d205ac4c8471d8e3a0a14140895e8e3b256c14189f28e371d2438e81290e351d2609181250e9127565ed89d493af33ec4eb844512a133ee2238441129d33e61568b1299d32e5c40b4bad809216041df8ce8960b2c14243473386e6077c1b647238e6604a4391431d8af60c7c18e8305060e0f2c028802a971304540ca49978a0a265a58ec13707552c460f381a8936f135425c4081874e020248ac2fb0ad1234e1428283136d23460178b1d199919c64898670919f234448a88cf0502234a48ac283050a245248dc0811235030e1c382e90341030606180c103420e6248dcc6b17120682040c07b00f20d4c1b88080922701ec03c8bac8c83190458886fe91a323444898287123533de21284de85f309b440282a301da0282090c2f902420c5a679ccf30f0533d62c085830f3604a43fd4cf387a61df2677c0e101be22c20f9ccaf03e53396672812919dd15762ae850c99e3039c16d4cef8b06134c3c74ced83ee13da118c2ab046133ae127883499d3113c1f24ce78472096a672c58119c71fbc56387ea99c3110c4b64cdf8e6a04a43924cdd82ae009411c4cdb82521e5266cc1d7182d30861bb8a8b073e09746104cd7871e0c2462b8699069933565ef802a99a7160462dc3450692078462d8150992b0e245c44a59870e0eb2331c5450cc5029e02280a68a07015428142b5856a0ac41548a588a07015c02d88fe879f) (ReplayFast.packedGroup 6 0xb145eb832f02ad09960a8893880af251c12c88cb00ae24f4129c2351a41015e279895312b6232c00481c10996015a11ac009153502b629f82a4815707245f4405782a22f5a005c0fb0c050026148894d1a122554522800904a624f2004c057128a0a444a6823512ae145c05680ab12720704005800906ba0cbc1988b55129102b6148894d015624e407f82bd0582250c4a4833104ca2d1a005c23512ae015c4a2800b12760a444a680ab127203fc1ac8189015a0b044a48331070217645a340ad80ae251407b8291129a08d44ab8517015624e40e0800906ba0cc44a48947074a07ea004c291129a08d44ab8517015624e40e984c5015a002211ac057128a02ac49c81d305222534262800b127602b407f81c105860ce411a8ae304a60cbc198893d12920ea407b8399031207ea11ac00b1276009c012807300ea250c11a894e84a7015c4a280ab1272057c66382531195015e02b8d1c848314c450c40579a3e02ac49c81d305222534262800b127602b401380250012145c4ab805700e601d44a1894f059208d623e853104fa064c21e4057815624e405681d3128e0a444a684c5001624ec08a80ff15c6057c1978331127a25241d38a3906ad00265c1800907e1002e11a800b12ae02ac49c801b0042070416183390482002c4ab80ab1272072c0388291129a015c056845f08fa175c4a789550c460fba11ac00b12ae02ac49c81cb00e20a444a68057015a251468f82350bae188c19e847d129e25541f7c3bb098a0fb219ec9451a3e02ac49c81cb015a01c402b82350bae18444aa8291129a02ac49c84c50016255c0e58027108e13c426b84d9129e149c21e4235852234244a6400b93e62504055893903960a444a680ad0a2e11c40058235128a347c1fa8331067a252211ac00b052225344f98941015624e415e82c1128625241018331046a2552005c291129a27cc4a08517015624e407f801b004207041f7800b01a613bc68f835d01a225444a2833108ea25244a38955129e0e945a1864080170a444a6847113e6250428b80ab1272072c0388057015a17542eb8ad50c460fd44b8800b02960fc21fac291129a11c40558939039602b403889f31282145c56743ef8522253423889f31282145c0558939039601c4056832f159e0d76148894d015624e407f801b0042070406984ef01a2254423a89551466253a19ec2c1058e25144a18d1f14090cee67c8950852302ac14842bf857e019a162ccb9057f000c117429192b6232c2008bd684cb176c390424181a22b5c07b8a27119508f649c818183a625520a6c331045d02ae013823d12ae1084055823d12ae0b344a081810592250c313832f02990606055823d12ae0b344a08059021e24ec16789490592250c1ad82030586251468f8241019e01c405680ff004e17c42f98af10bbe2bbc132818108d2146c162423d867617c4055823d128a0afc4a082bd1286080c148895e8677043c49d80ab047a25141608949057a250c1ad82bf1282080c12080cf015a03fc0138af10bbe09940c0851b0a3a0b1626b843d129d08f611e894d052302ac067802707e908f6148894112b6232c02a810f127602ac1658949058a250c1ad8d1f017a03fc0e0847115b6067c11e839b073a07ec49e423d9a3e17ec11e429188e60a42186c3ff12990a4668f8241021e24ec03880ad0156033c01381c107ea253428b8acf065e0552120c10f02270fbc49d40ab804e090405583f5129902ae05589570042006c0e0824101a20a444a080ad01a6256c2d788ca8157008400d81c10482034406980ab12920a444a08059021e24ec0388113022202b401388470b4215fc4aa81cf061a253c23584d90bae18ac2e88550861b14b42a542418522250419d82411286117c055894900b2043c49d8071015a0cf44a6847b08fe25544a78957039e136428e85d70c560c3219ec29112820cec12089430406117c02c810f127601c405680ff067a255c23e8955129e073c2e98aef15a2178c57685150a321bfc65d835d09850cf622f810f127602b419e43ef839e255219ec9550a2e073c502433b92b6232c06f877e848302ac4a48241128e0cec4f3424188be0a444a08059021e24ec03880ad0ba6175457785d70bc62b54576862b0482255c19e847b129a145c67f845f07dd0cf6087893b00e202b422f8291128201642e985e30156252407f8025129e0cf413e83590dfe255219ec94f08be01c405680590bae18ac28d830d09b22552186c45f08460eec1dc894d12960fec1fb8ae91195090622f80ff004a11fc23e894d12aa253c26c86ff07760902055c29112820164087893b00e2044405680ff004a0dd40e680ab06720ff42f1830d08be11fc23e85d7129a25544a7862b09b21bfc1dd835b067a108a186c0ab0672043c49d8071015a0734148894100b2009c088811308da175c31583fd0bc60dd407f802512aa11dc4a784d90dfe0d6c4a1830d0ba3146c21183bb084111de49d84770a97138421e447780b2146c2988ae7128511b64aa846f0843345c4a643fd8156043c49d81cd00e202b4148894100b20ce42e980210036070422f80d112aa119423783fd12990ce600d80210382034c27780d108f22542055c10f127607341ba829112820444056801b004200940e089570672034c27780d112a211dc23a894d12aa253c28b84d90156)) (q (ReplayFast.packedGroup 6 0x46c355897f0b331e2c2cc86b48d571aac469ca8f0d291aae030801b154a0c5c35582f309851b2e37284d50d92018402f805d123a234c36586be91a7017c02e822f0236162c32b86a48d63103427c458b8b161bc4469858b0dca240c08d8bfa8b17234c358858b120d1ac6481811b11a61ac44bd8585120f165426984d10db91ac635a86b10c8a2af2481c0c5133e2aec19388f58aee0ef2469c0c50172017c02e88d303f6135409b822e91a7017c02e84d50381232e09b84bb0afa0c9a423c4d30b351b2e58d83428d931b2c56386c88ffb15f4391827306e51e6629f8c0917491e5e2bf836b19911e2e2c4858b0d691e062be84b88eff0b1c105477786ea169a3b9c5470dff1bfc2aa463d888618f23b7c0791761182e305898901ce2602305c0d901b629c2057c4c5015d177e26a84bc839b2a3425d417f839a25cc1ad860b0bbe05fa391c4a7094a00aa32ac7b50fb60ddc3e443ff8caa0ffc4b284471441152e2a08be4879f119c68742b18b4e13dc2a584f483a3051c23e8b908397080c1588262838b0f3c48381c511e9070e0e181cb038a074451641c38e46070c0e689e88e4726644ed472180ce175c01880028e3b09b459240c988fa03222f1c5e316fa2db2383c071161d02ae23080e501562cd21b3c1df06ce2e222d7c0d50b5d1bfe220851e8d730e1c1b6468b80ba010c66a4341868211b2322c645099e134c3d446458f4613443d24643893e129c09e464191a6000a31fc07305522bba31cc57d0942128c65086f68c572a7422a437d879a0df22f9c4a30be518a60ba85fe8c4711f421a461f83b60ef230bc1e70e922382129c2530b2d18464d381fb09ed180e66f812502461e0a2ffc377169117ee17b868a8be7026c09d42b3856e0acc52a45f18e2a137a105c5770ae215f410545e5822234522a5c0f90a95053615b814c8187030c48d421d80e6087220fc441083d178e2318b4e8bb715045f845d986a632522ebc02f19990ce60db8338867706c419d419d83ba06722eac5831735174e0098ab48ba303ac52845b3827604fc0268bb4866b0ddc19a451d87120eb21a3c34718020dba28ac4991939086e10d8798866b16440a5833484371454265821a8a2b13d4240851d0eee1abc3b7878b029614541ba83870ee60bec5f987988a3b13d4240851d0a29152e23c80088a3b30cc27b451989a21c1a28ac797195616a2278c1250d71086e5c7878a824329b44c5828314e500160ff8059050e00e403785f1000a17142d985b11646048410d44ef96ae282a261c5930305116e21584df094e04f4026804508b50ff61fe871d12b905b60a5816c88ef09cc1074473947e27dc0af891688e3096c236c2cb047111ae0f38abe88d313fc266423b871208ea22cc3cd0d2510f601d83d70c2e021a210c92b088624a21ffc65514390ff603f871d13e20a1c5004015802a009409e43f5817a2d4a1f8c323179d0fbe391812502461e021f3c0eb01490ef659d85a6874b11ac5e843819a06118c49b435d837601140dc434f8212065a19ec04518390cee08481d7032d0ce60758045014105b6091816c861b15ac54a427b805209d413d82c916050b1629f826d0545089e0998226858304cc5d442bf83ce0e8215ec22116bd0a462a082a484770c0465f834f04760eb2113c227175109962aa8ad308821aca129c5890b0e1ff2126c027002e04ea11ec07d00c20b3461242358e8a048c3cd422f924608bc4cd816911f908be0b1815d11d1070648e890c830314fc29941478a7e09b429c411388562d6207ec1d71206267c0848c4e81f7150422c405788ca075431d4009859e2f8a003c0e516b9000e522894700060aac12a89448007000c0038cfb000e256c004800301fa34241864009800e000c07d833a800f291411a8939022624fc0ff81470b722b74117894700ae000c069895b119601540af8009127a18ec1d38006828f044c49f895b119600cc11a89390006057c49e8d0317a9044e1278946800f01cc0388007128624ec520822e80af08d449c894903a2000c069895b1196044c49e8bd513e625041988bd700ae101c4a5411392b6094c4654057806a053c58985b9000e2b7411740038226051c001894d0efe27cc4a082ab12b6232c68f8643028e1dfc4f989410556256c4658d1f00aa015c5778003129a01d44a7847b0779015e4ad88cb0efe27cc4a0805712a216f40a7894b000625341fb8290829f00d4681414792b6232c11a8bd7046a24e44ad88cb12aa11945174009865e00240e081471a15044e00481c102a208f2001c00300ae2542001c3e70efe27cc4a082ab12b6232c68f81c119fa053c23189570226250c03d82c901a2017c49c8181000601d45f6894e800701545778b130b9a17cc001814b045d044e4f9894112b6232c3bf8cfd12ae0f9c0a7824d12920b3c132818112722d6c03c811284cb27cc4a0820300e6118c4ad88cb0efe0aac68f80550012070457785cd0be608bc0a58264849b27cc4a0820300e6118c4ad88cb0efe0aac68f8055001207041268aef0be608bc1988264849b00240e081d104c9053e4a68941049a24fc0a7895719fa3472126c2ab00b613bc22f8009038234044ab847d129e255403a83bb15f6175431d8aef15aa16e457683ed1a260cbc15f824c829f0b4406781c1029e26444654291855600240e085bd0be6) (q (ReplayFast.packedGroup 6 0x24442d3416d82da06f2369cac9037505c609b899e820316340b840af83a6040405746d18d7a17ac58f80d0824f077c63740fd84560e1c5fb812706060d5452c8c6317760b9c07e400f801e1ff20e6c00f03991b26007876e8d87003c39142b1801e0ac231cc00f0c7113be00784ee8d7b003c35e404f801e013a005c00f00150026007800883e7003c0f9431d801e0c7235fc00f14151aee0078cc28d6b003c63846a5801e32ba34fc00f13991a560078ca4870b003c1c24383801e0e0a097c00f025d1a0e0078c2c8cfb003c615448b801e122a337c00f194119960078c648cc3003c6364651801e2f72326c00f0dd5185e0078b808bd7003c38540d1801e03422f1c00f152100ae007802a8b93003c54645b187ae2e422d7c1e7146d166626584f68b172a5459980188a5b138458c84e2822f045c27145198d861652289cc7915f908ee2c9823a899b150404e82a282f31064569417782ee05e456c44c98296277a255c49912f111661368c4b028d09be605826e822710ac0898c8509c510860078723198200aa209c5790ae6137c29685a287d714a42d443e986220c0c09d43d7801e2cb219bc00f14620ac42d142b9898a13aa113c22703d1098600786d2845b153c2d2422b98be15d45a584de83d3003c34f8b9d04d21c8a0b6cc05037d050e19c81b7027604fc0868ac480c70da40cc406180720a1410080850b92098202fc4c50bc5017600781331881014e62c8150803b108446a400f803a095402e840d00a61a34007405d80a60174007805f03ee070200dc4d519d9003e0a1805f02da0184029801d001e006c031813b13460ea41a1858a82db095400e4143801e006c031813b003a199437886a504aa0074029806100be017411789a30996078c1d4834302da1afa031c01d00a60d54031824b0659018e029801d00c6092c65f40b9857216ba031c01b001e04f4255805306aa02e400e82e9013e018c02f805d0b161a0c33286f10d7e052c50988fd12c200bc2eb80830b761b642f583dd14220edc1eb401d803a10340a18ced00a505c624e8bbe828705c4029805f00ba006c00781430cca1a9409d822f06a6196c35f414380a6018402e81430422096c1a9858a828705c400e801b001e050c09d84050979050e0b8800f0036050c02f805d03d2093c32888e31372058c4c941e9801e006c0a1805f00ba08ba0b8c05306aa08ac1168596803b00740f4805300c201741aa817104b608b41088337120d0ece29e8bf0866f014c1d981e315be018c02f805d09aa104c1e683dd0a2619f43688661045e020c08d81ae845b16144bd878a803b07a446981e9045a007402985d90b310076029801d06a619bc33f86ba803b018402e800f003a08a412d422d8cba07a6029806300ba08ac352822d06a61afc380833713761c2427f83e90826135437284cd0db2271c0f443e98e02116438443378456014c11683530d7e2c2c352422d80c2017412d8211196d08ae380870900a60d54030805d16d6096a0f4cbb30cc907963c0832a82e3014c030805d05d21a52093c3030d71047e09b84ba818f2b742dc8cb8818b135c21a4053823e014c06284cb018d047e062861700a7031426a86c9018a146438486b50dca049c08f81290d4a0d4435f81e50b1e1934031806100be017402986f1029605c44fc89e311f20fa427989fb01c22f2c17e833682e3146406287090dca1ad409486a506a21afc378814b0932163c26584c90a32031438486e50d6a04a435283510d7e08ac0a586c9024e047c0f2864d0996017c02983e90b6216ec0b88d03197209542068a0883cb1934031806100be0174029816502b207a40f288ff11f208ac11683eb0de11ad63728bfb0de1185e2658ac08983088437b40c5818a1c240628a8f0dd9031e5c786ec818b2b1c28c82550e2e031436e8682818b2b1c38b870100be017406281e311f61c4429f80c713fa23c2063c05f00ba05ac0b08826818b2b1c38b8519049e095438080c50c2e1d2435a84c1018e2fc45b186a50dca1a4437844c180c6017c02e84c1023605740b488e5135a23fa260c19f0a32018402f84c110d621cc4d089f513fe28340db80330bda25a2439c05f0a8e1c4429f82a50b3e0ce442c486b80be017443589048983018c02e816310d61304498486b80ba151c388853f054a167c19c88248d6b1b6438b84ff10d61ad443985470e2214fc2668b630dc921ce0cf851900c2017c5298a75144629ac0ad80330bda27640db898c90d7017c02e80c7054a167c19c884110d6056c439474980c61d244d58a491102145c47b8a4a8e93018c030805f0e92277447089e313d6145c4f788f7818e167a470c06300ba058c48784c189821bc23a4c05f00ba1d2447b815d11c1185e05c800f014223ec0568710818b1b2406280b900c6017400d800f052207ec3328617027a0f7424884128c2f017c02e8bb911e21b94092861691f7018c02e85470aaa120422c84128dbb1b2402f805d05ae23ec51b46cb86ee26cc54546b580c2017449789188d57151c10d4291813a0a4234ac22104b5162e3c585968a33018c02f801b001e162c28c84ab02821a5435286f10252266c4e484c5139d1a5602f805d001e006c2558141045e132c5cc88d28a331b2c28c8a8f0db91466365858b00be017426a822f02361aac32b85190d291aae02f805d045e) (ReplayFast.packedGroup 6 0x236c01088fb005608fc669402b8b262adc0c1402189a2257c46d8593060223ec10f8225005600840c1c23f030500ae18085830c96009c01548fb96be1342219c913086623ea46dc59b10032b1c35a478b8b12161c400464b8b260f5c2bf8cd3046e1722299c64b0f15116e2c98c57071e236a215c30108b610ac194821f0a6615e45cf439598220e5c5b08395170e045a0c5ca31031623ec0148017084125c607e84f7066e269c1fa86e50aea1b2427049698aea2dbc270419183221bc24b2c4d50de1257e1a884d08227104c5cf81131869257660d8420801f32cc0c6800f0afd256e19a8758823f0f7408f44b397d612cc1e987e092b331344ab834e8f170f5c3c54957819609dc39945af8ece16bc3a049558fb212a43a849538eca314c3ea493f8fea200c329873e92731fe43ab87bb0f4a287c3e7492b83ce1c7a0b6c30702d924a663380d0920f1cac15f87b689a7134c3ff416d848e01240b6490582720fca3b4c5950f721f2c3d083350fbd1b0e51886c309c10c3e3cf8751127e1f42123c30702da091c18780a301762b22391c7fb157a202a219c18d094a10cc27246718d261acc40e449389261fe2299c53d16b224e429945d38c963304482410d819602ec08643f38b92241a1ecc40b096d0eb63da814b10150d561c482f18e5e09ee3dc87e108d61f2a123c3030d0609ec3b4423b819602ec1784181978e2cdc1b7410d85e2339a07ec23b06aa19c407e8ba107160e342f1868c81fb0d54338872301fa0eb424784f509960fcc11281810cde087c1ec8683064e043408484e1048e250c108842f97ea2ef440e424786aa19c439180fd075a123c51d84f481fb160c1aa86710e4603f41f98225030219bc10f83d90d060c9c2178585021a0424270811b0442174c04f83b3048e0e2c1c685e309ea132c2ca869f0e6a1eec3ab87dd0fe61fbc439c08302ea256234fcc45095d091e123868b8a9a16a2217c6bf10e62d5c55b43f383020d5433887230b060cb455385770af60c1435f868b046223f436e84f883030d5433887230052009c00b83d9027a0cb4193857d0aee15ec46585a70d7e06041c5838d07e6168c58a83cb04a224ac203822e875b1a7c1d6869f125216a20c0c50700521afc4a9854d085e06024a9cc5f0b4e1afc559854d085e25424a4c9490ed51da62bd84290d0513c63b487430ff213c43f342478e460eb412382e703e2034224dc7fb0e8a126c40a49498fd21fec278874489471ad44a443d987b2128c344442988522d624a8c5070a7525164a287e6929f1d043fb849b102125363f4881b103e11a43fd494b87a61fea4a4c81117d61fda4a3c7fb181e206a4a2c7f9103a11a440c49438e7e203c24d87f49283275c4ea89d2927f052c1fe43b18d3e0ec2015c683005524f6532816313ed24ee68c8b1301aa262249cc2c904e924de0268872866329e450d833114cd24c60138017027924be5a8832c88e300c40178002846311c41d6400583fe0014118402b80560c9a3f7c7ef02961e92495cb410b4d24a616185509247164c19b491d872e164c60985a3022e11f421b852d004e0652331cbd90cc6314a48cc2cd0b49243e2bb8a190efe1692478c8cb0afd1ade1b98733069d13462cd865d09a21adc26585970b0a0ac2144caa30d0208441444385938e0e1407d4381876e0e02365c6cb177918e61fa8616823f18e408f411982a605540888118831f00840c740c1870e03020f4ca3103d1089e5188226879f039c1e741eb81ca07aa465c57711e1209e58e88ca80c7077c031477f86ca1dfa2f2c33f0bc9173602d85cc863b15f418e45ed80aa2f2a2eac02f0bd9052606d8148838f2fbc2ea40e381c6071a003c1c9000d0be629f82f88d6b209c66741eb839207aa266cc6b0d6909f62a082210cbe2eec18284cd16a2026c152827d05451336266829104fb0b8c13e48f18afa23c4270490d809a0f92483c3d90d112416015866f065919461c983910ca1240e27c861f8c3e169a251c3550afa128c250826087b30f841ec802b0b9226da47fc1f7179a31a2228c4d5176a2edc24f845117260f6421b47ed804e10da269c4d109a61fb21d8cb7507611e36268878c91fb11e42d1466185560b720c7c02700261ad43308267031e0342465c13711960c9c1f083d90d0523ee47e8225043e23ea47ec325065a04cc34148fb80ba1a0c19348f983e213e2472c08311c917c62b985f091ef0bec34748f186ce169a472c1250005238e0de81870779238609f800291b71a6464b45f18af217c42d148d38b1222062c3878890e72f7c09e486b8196014a1cbc593072e169a413c4d309a21faa097c3d9025d1ff600980a28f17160424f857e8f0305d4549476f894a129c21b8cbd09c500ae09c802a8abf04942af419b8212066a015c131005510b626f8cf70d1a10b42188c148e930ab402b4349820e0d22391c1f915851c5e084813c8c732c7431c4711813a06ea385c2e915fd0d36600834c8c23048c18d4567879a046c2b3419183221842384c5930eed0ac615885a28e03048c2b046f1893e2ebc60384e08ddb05d420b46eb8b52076c59446e5817e03340fd44ad8b2612b21f5c3eb06d91b761d485a687130e2436e84430882260a36eca7b088e261a00ec01d11b6110422388d887132624540844514f903061c480c10d3d1b662a885a8837b))))) (q (q (q (ReplayFast.packedGroup 6 0xc0402e800f06590cde03d8307060a15f400785d30387070c07e802100f6046c1d683051209070e03d857d136d01ee19b837b06e60cf411286430e2e1382023c04700f6092c128840d120615d405384e1178e070a1bdc96506e70cdc08d8373001e008419584a30ab22ef21b9c337067a087c07e802102360eb4482433d801e0c9219bc00f064d0cd61958bbd0d6a253a195c8031286133c3fa405d808e03f4010807b00ba079218fc01512b10c761d086690ca906463ab87dd01061cd20b6c54302da206c25987fa82db05b45ec837507d505be0b78191044d0b1e0d88c230c3d0b063d287f90eae287c3dd42b58fa22fec3e7427b847211b448c4279988a30fa139c6e50ede14b426f87ed1979096603d81e704b213c43f987dd0f76311c3c04259824a000c4b7808304f508b639687cb0fa21edc3e986ed0fb1083e38f87430e8212a439f40a78e8a079c4a4407b8ea21cb43e588e50f9d0176334801183ce1ca439d83350e55003e1a8805d014e04cc008831f0982046c0078245049e00842c1894d00f60ce40da859f052e0dcc11685f1041e1b0a116c2270322191435a8ca90b1e13fc2408c5d045906464a285010ce233a425987730fb904e662289a480f7017400882550cda097418f835101fa029c260811b001e008409c807b032209644b484f68323089c0c8894c845b204c3e38c47122901ee03d828f04ce178c27a42278fea200c267822c82730954008866d00ba03f4010831f06a2029c260894d001e103409c84f9044e2dbc61182588273046c265894504ba04e4116cc3b0fe9029e02e80a706720cf427c40a78042029c007801104aa19b412e894d127e06464a281398ce2323c2a38ce8814f0174008825509aa04e4053866c82730ce419e84fa814f03f41a884d503220084007805d0272004408d825d00f60fcc1348279014e1a240f7c5750561029e1e680a70faa1f6464987d6814f19c4053419b8fb61f544aa87d6814f203c39f87c30c521eba02ec0fd06a2093c5d4832b0aee0c1c02e80a682df1fa44a3880a814f093c195857705e615f45d4800f06a2008407e88cb136e187c0f2893f014e191435a8ca90b1e12045df8555188e31142a387f0814f124c28086b319d21dcc39787dd0abe1da202ec8e3037207bc1de4011875e003e007853f17e1003e12785830022017418f816f1226029c160812d07ae003a053c35100ba0c7c0b7818100220954127802101fa160c0cd822d014e167c2d183370a5210344a6830f02da0f0427c419b849e09140b7805d063e15cc23b89130022008407e858312ba167c09c83eb129a0dd435e8bd902d905be02e831f00220914127835101fa160c0b78133025a066c12cc8db066d066e2ba8c990ae6167c26f84210a56083a0b7c01102de0d440cd422d8cf604e4299419b81fa242a0b7c05d0aea0044270897116de1ac202ec011049e0d4407e8ba9065615f42bb830700ba023e47184e080bb093c19588cb00230044047805d0606093c37b802101fa253435e866302db1d4c3b3816f0ead0176127801117520c0c0478913048a0b0409683d708ee01742c1816c82df11a43b2416d8aea0a3c2cf816d06e60db40d883910bc613e20b6c2710a56178c27a840708020f2a047c02101fa023c4a686bd024e0dd42d485450b5e254c62986930ea60f4c3ab412797b224ac1d0408f80220c0c1278ba90d6e09cc48989048023096412a824f06a2008407e858302de066c008831f026e04cc0968b2b129a1b1c0f1808f0afe142416383d700ee233c343408f8236253424b8aa100520f2411689510a8a166435e8c53095e1d5a008c16f0336093c1958259048e168c00b80110a9e153468b843502da0c7404780d1024e169a116c275156608b2123c3ab048d066e07e80210336046c15a8278858f2acc33985a484f31d143e482790fb50ad60cd824f06a22cac07e8021023625bc053825904aa0ad4163830e856b160c0b7859f0a52168a0cdc35101fa008412c8255049e0cac183819b02a607940e186bc83cb1ffc24d41c38cd2070c0f1839d11cd070e5ec890712b61d320cdc24f065615f465881e482df093c2bb832b06a22cac0108259048a095407e819b026e04b44a6816f0d8e01e403b837a82df046c4a686c703c616142b9846b0d9e06ec34d807f01de02f405d80d319520e640e184f70802140c35e88730ed201cc12e82b50a7610542258449090618ec2dc814f02de1a7c3f748738dde1d3c545874c8d9f24442d446c78cd21af64af87d48cd30e8451b874f06ee1d32235c54f0a9a1af42f583fd881a13da1d6c6690d8e1b3c23586fa833703f40108351049e15dc195811b12de029c595825904aa066c18783fd075a0b1e4678a36833703f412785770656066c4398ab3058e00543758cac92df1d443a7871f08d61d72439c19b0b5109e623588148337093c2bb832b0336029c1a88b2b01fa008412c824504aa160c2d0859f04f221ca4afc7d70f9611a43e7490b92e2236e206890290e70c3c439892b119f233c0af83fc90e721cc3a8874f0e9a1c7c314875c90e721cc3f48a370f9521ce46d8a370e8a20541d688730f91236e396879f0f6e1f4c04188da91f70be402282c491cf239c4d7890b02b6279246dc17512dd192e32089b48a17164c2618ab718b500ae2858bf88043257c26883010b26) (ReplayFast.packedGroup 6 0x3ee17c82f10f8a0b04386841508b209bc40e881108321f9407d808f03e50be617883870f890bc616082f90fee04cc17842f985421a4440342f1903a205c28086af0f620bec17c82f10fee126440342f9805615a2178c817103a0bc4408800f0f2a140435787b1190e201a178c35912c90b1e3a086af0f62003c32d8794858b201c00787950d221fda160c2a10ece1abc3d88c27102d0a86007879483bf006440b41c389a2180a04ac1130a8215bc2b584e10b46169c0ef82cf0386122c04a8b3f09f203dc15042bd877211141d28c9b010d0ad625a89ec844b089432542898f6a060c3d64135826a172213ec49f175e1bc460d8b9d0b6509ee1558a2484f3249426c890884ef08140078228828f2e942bd814684e7085c13942098aaa082428f4273801e1dc2130c0bd01760e6212cc0d90c7d0936230844115c105261548148848f32f4270420f849a04ec33e834883cb041c0e041cd88220f62034c58100d2073411b81e5041d07362e481cd081212e20f2c57503c908b601280130451089e52f846f14cd01ee40c807b0cf108960018641050e26fa110c1230e3d087e0ba8790841f12e420484ba8413120420a860e83cb15e42be8c5a8397312410483448387326467b80d080a3025c111806907c204d4028412f825e1aea0dfc4d5001e0f745628bb90be6152a04cc09907bd06f65c283828307166c09584cb19d904b62898aa4824f04b40938ac88303101420684b6813714f413682c5013602540c080770cca1334399865100ba109c29b412b801e060c0cd8183037a19740958a8f0f4506f632e88470e4d06e654b86888263003c09881b9151e1c043c341b9951e1cda0d2c3970b2601742d14131801e04c20c9c581093e17c44784131832604c40cdc55d0ac2159c2cd419391a6165a0c5c78b0b2d060e3b685968303141c214417780e205da072c0e50c8d05c62c98cd6828701140a1416f837e0424488416d9846168a086c1a5085a24a200bc26d05f2043447d8013002e2eac0b6857b172a2e920b6c14703a210d2099c581174504c62cb85890b0e1e2439c812b0fd5049e3fe8126825b07dc34d412783ee23fc3694125880e332a08fc405080e13d2086c2f900920b1207ec34d06dd029e676840d0d19024e3138af30395023e23c85a880f71f8c4078419103101762a7854d01a1011e3ab871f0a2a1d62015c02b0f5216343d8402b8b1e164440340218eb2020c3ef4015871a0652008c0cb019a0e3436c400f8022003c5af830308b5003e0078583152a004400a80210126003c07e80190faa205c40d87651032141416b8547073e31f42904015801e160c54a800f008e03f4010809300220c0c489802b030224c400a831f12ae31340c987170cde0134022849108ae13e421281e307ea07ec07b855104ee16a458d830e8057011c07e8021012600445d4821100560c0c5d48aad02e601ec093805c80f71d143fd8125162101763408b21171900460478011001e024c02e82210522095413e405d8b0601741808b5f01260d4403d405d8042024c0078011011e03f4086811b014e017408f819a814f1244053411f9272047c3ff8722823f047c3e2874f09521f1a08fcc45095e0f8c32286cb0d690436010809301fa04341968211085e0172086ca390022008404980fd0aee0c1c47181b903c60c740cd40938766003a047c00f023e00460078583152a0042015c0930fa90046008802b001e00840478211021a0cd42158394821b023c01580110602164c55d81310305023e5af8011804203f402380108057160c0158a95001d00ae02380fd06a20084008c01100560ad2008c0110639011e007804189aa0f6a015c72d024a1f3a007c00f00820c0c5dd8583191600ac02083030b06003c5dd899f0042046c0b880fd08661af4023816d0b3d011e1f187ff05ae2a1c14440418056003c086865f17760c1c11087cd057a010401080fd023615dc2be808f02de011c26582b0821b160c2cf80410a85029e16384f8808300ac2c1800f0316167c29f81c3025a010418084c3047e2d7a020c02b001e062c2c1859f0a7e070c09681330236029c07e810d064a15dc18281bd04f6010430f81ba808301045e1825a821b0084108810d19d22ef4113410d821a089a0e1c327065a089412340a78056003c413402b8056003c55183031776267c0e18225004203f438b86bd06de029c093c375024d070e007802b1546087c112891307e504f64a587e8821b14442b184ff09621fda02ec7d500ba1eba056c47d0b45017640c87c3143e1d92023c6e90e1a1b6c234870480570174015891d008e00ac02e800f119628c4668845112620982023c00f0cbe00ac02e802101fa232c139832909ee1144023402b838601740078583021a0c042c9850b046e02b4498802a815b160c0868301001e0174056410d8042070c02e800f01fa043408d8015126210ec486813d04422eec497890f008a0a74168833c827b0cac11682f104f20b02086c0fd0042070c02e800f0cbe079411682c1041e09640f38125185d02b65d3807b847e142a02ec07b119601ec180800f00ba0c841838337027a011408680ad05a224c42c1857b0aee24dc08d802101fa0ef40668435067b07942ad8354821b01ec02e800f01fa0c041908305060e0cdc09e8043021a23d202ec07b119601ec007865f066e)) (q (ReplayFast.packedGroup 6 0x135c2708063033e013c05d8115032a0c24021897d01d203ac0f44043809e018c0cf8115017606541b58a5500e60d9c52d82b314ce0754035891701e228fc0d38043137901ae07a8a6314ce11940178d1880c703d45318a67009e034c06b897d00de018c51f80f101ee245c52b8055005e03b408789f702b2041451a806b0222021452d87490b85056613e85e0822303c448b804f06ce06c40ad89bc821f044436f40ed94ce013c0e781d303aa28d44fb8a5b067e2f1a031c0d712fa03d45318a6708ca013c06980ed14b617944fb80f314ba05644de816100c62992079c447193e1bf2076ca6701ea298c0f1804f017603b40f5839d14ae03cc085c47302220542076ca67039203d453184650bce18dc27640d781ea298c5338465009e034c07480ed01d6245c52b8a3f00aa035c2f28a5b073a0ab40f585e70e0e0b1206bc0eb01d211ca021c04307d101ae027857b0aee15f405e889b04fe0a0c3cb8a5480c7003c08582b480a70d3c51a404f94ce018c52f805312fa035c51f80f1009e0a44530404f81e2245c017806b01ea298c232896d01ee295c078891700de016c07a8a6308ca034c05f80bb087e111c0648a5d14aa0efc15484370a36013c57886010b9e1cc40e789f70c4228d2027c2830552016c1318bc903fa2934027827d04b2073c0e98a35021e27da06bc06f00b603d4531846501a60674003862d01ae121448b8447081629720cec06b01ea298c23280d7122e03cc52b82ad0552296c52a821d0c6218bc576861d0b8a081453083bb088632ec1d2841d098a28d426b89f706d20672102c0f514c6034c05e853101921c3c5268205171a090413f8369049a022a064c43f088e03241df8a5c843b03d453180d3090a110c5f68a6081af01940f1827080d729a4035806f00b603d4531846501a60abc1e7862d0c761c1c0e9826e80a7018c52f805b14ce03d453180ed01d6295c51f80d714c201d40298a69055e154c072405394c203a448b80f514c6299c10e805314b90876232803516e5014e53083bb01d628fc0e480ed14ae016c07a8a6308ca034c0298a550c7e2bb41f684bf0541014e0248a6101d628fc0768a5701d203d4531805301c60a5413b40e3922e34345264053877601d402d80f514c6119405f80bb017a226c2dc861901c60fb452d84c50aa227dc2d0852f00a5035e0758a3f039203b452b805b01ea298c23280d301ae16e42e085bd0c3218d431f821d090a0f3c52a83b5087e032453440d781d628fc0e480ed14ae016c07a8a6308ca034c06b83cf14d22fb452a863f05ca2bb410e42e581d628fc0748917076e05ac52e82a1880e299210ec0f514c603b452b83cf14d211940698485087e1c540758a3f039203a448b80bf0176226c1f684c513ee2fb452a821d0c2a13b426b83c7086a15fc013859302ad035e07580e900b603d4531846501a618b417280ed14ae02fc44d82ad055e0aa452d8a6914aa14c406b84370b420f2206bc0e9122e03d4531844f054101ae52b80f701e628fc06b891680c7299c035806305e3307c53040d781ae05944de427d8b7a175a126c1a31469035e03280bb05e1018e07a8a6308ca02ec12686310c5e16f430e85c500c6295c07680f701e625f451f844301ae09f2178c34b08e5018e07a8a63055a0aa452d8a5505e225f40318a5d0bae0fec48b40638dc61bf426b84d9033e018c51a42f181d203ac48b8a3f02ca11cc5a689bc8543053c52e424d81ea298c069848508820a82035c0f514c6299c035897d01d203ac48b82f1183e29841fc824d14b90bc648b805501ea298c23280d30c5a0b963838473058b1a6451a42c187ee2992035c0f514c6299c232806b147e03c448b802f12da111c150c3f914b90a4648b802f01ea298c2328ce080d701bc07a8a6314ce1194148800700aa01ac48b429181ea298c069862d090a111c52e83f714ca0fec0b5891681eb03d448b80f9147e09c605d847302ca09c213ec47304e30d2c4de426f946a1a644fb41e9947e245c23981650bea26f20efc18d0f3103ee3018ac707dd007e26887d90f660ddc3e34005858a160413787c5000a003c3ca801f10222e8c403881d102e12742808c91095a1ec200fc4d5001e09f2002c0fb0fae1d9c00282d7103d001600787950ece03ec3eb80050e82205c00f8c30835f079c015c3a3035d0016150826f0f8a304c00281e910220dd4403849d04de1f1438687b100560bd4148836f06da0a3c0b982c103be09c418b811b0d161b420efc26f0f8a20740ef8a930fc90b0613787c504da20741468816852300141ba85770b4d07a61ba826f0f8a16ac651400581f61f5c13787c5000a20440c6881f17b21d9c1d081e306ba07a2002c81f05221f9440b8313000a167c2c087f7172e336c5fe400581f61f5c5ec8767073e09bc3e2853f103a10642808ad30aa612b4224850f0f6200ac00282f506650a4607d87d7103e2f643b383a1073e078c1688bc116fe0a42137c0fb0fae003c3ca82c104de1ec4163c377025909be13782c18e82003c1b1879484df03ec3eb800f0f2a1c24096c12d074107ce04881a4825b078c096418f831e03440cb8ca681f70b1c17c82c101f60b9457f40998a82122c04c838481f70be417887c5058203ec066818506de0dc42bb826d0aa2169207dc0fb05f20bc43e285a719662044403849d18e9) (ReplayFast.packedGroup 6 0x29fc1e78a6e81bf165c00240dd882213d206bc5a30aea1384007801506ae2f1c27980d1881e08ba023c5a30aea138400a8a31008e034205cc015146203dc05c8be103b6193406b85a3196607ea06bc1db002a11f405dc6a103f502e607b85a70b5215d416184df08fa010a04fc1b30c71011e06786e5031a1baa021ca310d92002461b4015946208ac3578015008602540fb81f10d2a07e408b80d10b4e16a420a854f05860b24007857509c22dbc65e80250026009c04f8437017213d402084cb0452070c5b48225008e060c3b087630cf21d7a05cc043012a07dc11581f1022e28c434a85a903f203442a785a70aea138465e8027086e15ac226409587fa13e2044c74b15f21d3a021c0150456033c05f80cd008613e423a848d08f2022408b4043819a0054357822b03ee045c23a847d015a13d42d4800f0aea091c1d383a9082200941168230802b1abc1158a310086035c00a809509be02ec0668475086211f423d8195028a13e42d4800f004a004c1d385d1075231242368451053a094406e81830cb202e400140dd8c06022c05cc00111d2274405c89c8817708ac02180d7002a137c518809501762e8c2b585a70b4613bc34a853105da13e40778b2481af010c518868d030e035c1c585e2812b08ac04a8a94817708ac021801509be10dc0138195197a02ec1d888f8802b15d425380150b4d010e27084e302da15bc2528a9708fa010a06bcaff011e1a92065c6ab0f3503263c8873d0cb61eaa058c0b10e9902de18480fc816309cc3d740a980ba16a2051cb2b18fe0462045c60311c102262d181270aea0432035c78d0a3101a60b98974808b011408481b50275019606f8bc900660f0a031c91f124d013e2f5804d8b460b3c2d3404980ba16c2021cba3086d00e626c817c800f036c2424001800e28fc01c8917009e0004531800709e628fa01cc001081e298a000c0430072001c51f889b00ca018c48b804d0002010c0038a3f00ca07ec02480a901620e6c44d803900c609fc2cf829b0532295c4f080e280cb010c01c8007147e076c0ec834300ca2ddc2db81bf001e070c09f89bc80cb001c51f81d913ee010c01c8917127a056c4de83391596176c02dc4d5027d01260218039000e28fc44d81f100c6245c024804d95961b544de801302b605444fb4049913600e40218063122e03841cd804d14be118c02d829b0b3e293414b82990091018e5bb8a950b6d018635781548093295c5668a54808700e40038a3f0086245c07081b3146a013452f846300b6000444d8a670b3e073c0308a5d00922c5c2298bc30146038c52b82970b7a18fc52a40618072001c51f81b3146a06dc4de8043122e299c0e7815b13ee0764018804d020601c452f83b701c2118c0338b1312da17b42e082a7088226c431a861714c2122423e854914d1010e01c8007147e06dc4de806300c227dc0ae804280c7001c0fb8a3e80c310445328039000e28fc0ec81b3146a06dc0268a5f00ee055403487550816095c52e8a5709a60b6416a85b514cd01362018039000e28fc03089bd159601140db8339122e013403181b9153d018e48b84011279018648b816908022992026c039000e28fc44d804d137a05a4160404d949e0ce201cc03914ba102c026405381b62c14043404d800e28fc48b804d009f299449e8169187226f2026c039080e297201cc97d009a245c223803b007225b2026c97d0822100c53285c714bd00e62328a66800f001c48b803913ee05840214039800e245c01c89bd02ce010e2088a648073041c0038917001e33145a68153181a0732003c00700ca078c0b289bd08e6041c2618152800f01940f1816b14ca299c0b289bd08e6041c06e889b0aee15ec003897d005e0134197833f06120c2c18082b514ba013c52f822710d60b140178a67039203740d182bd14c201f40b98a5b005e299c02a804300a62954159803880a701bc13a824104fe29a404282bb0bdd013e34c8a3503460af4178404d80ca078c0b289bd165611ca021ca3514b6299c0218a5d009a12d40a0832106061a0c52683b5077e01841f68a6114aa186c26c820b0c3a146c2114043876e23441f6400780ca078c0b289bd08e6037402a810b1656077451a807103c2296c065804500ee299c0e48107065e0c2418583010cfa04ec1da819f0d86001c52a82b306b600e43de84d914c20f1452f822706bd00e61ad807109ce05fa003c29304e9000605b80bb009e15dc0318a3f000225f40748917000e067c0b281e9137a0c04022820e800f000406b897c8003299c0318a3f01ea298c23280d300de01ac242862f0c5a18cc2e285e9008607ac0438001007200bc0038a4d122e092452b82d30115010e04489bd00c628fc02180bb033e068c029406b81ea298c223806b14b9022607a8a6314ce018c51f846501a600dc0d380f314ba01ac64f808680d7010c07a8a63017e10fc221896b14c1018e03189bd01e2245c027815b021e27da031c04314ce0cec51a81cf009e018c10380bb017a02fc30b897d00de03c448b802f01ee295c07a8a6314ce11942eb893b0b760ab415782a90b8a296c5348a550efe0d9413a853104fe18f45304063817602f405f861712fa01bc0788917005e03dc52b80f514c6299c23280d3149a175c49d82870b760abc15485c514d2295431e808901922982021c04f0afa))) (q (q (ReplayFast.packedGroup 6 0x1bc5ff800709a21e9c3d5879f0a8e314c63d86930e9a01b43d040378ad6023c54a859309a2020401b408f8b261344410881b027a1aca040c81b01021ed2045c007001e164c2c28c29000a310c3c187a517fe1fd200ac015131d01be27f85051031005662f81f7007a001c02f838703f2336400785750aee2aac1a781970026009c050843b0152180c045801500de023c1f289410efa1f7c34887dc802b00f40c88139002902a6003834f136d0206613876a80bf07e402f83a7010207c405440af8f5e02c45de405f807a00140f1800703ee07c40fc86af0052181402f8387123602a202fc007007a003c0cc805f0e7e1c9439d869118a21cd4099871e80bf02bc3c7877100be1322057c123157e196c3ce40ad81de05bc0dd409f8f9e00f60c5803d0b2e16240078880807b00f42cd406380c6184a02bc06300ad026603180e4812b018c56c408d80c62c4a041c0630b590176031863a80a3018c577400d80c60032014c02904a62052026c02f0cc100a6129808d010600a402687c1070e1abc3d582f50e161cf402880ac809b01340414051801e135467685d901910136552811b00a2135425e880f079a0132028c1290fe500a6046808300a2005e04a8211002e1f0417b8317012a084429f87d3002e1f04014825d00ba0a9461087ab0132048c39e40998df607ca02ec6fb05d62a2c0d287aa8053005c3e0853f0df62ce417581a518421eaa00bc80f04da201462a809b05c600a411c800501361f8413686fb0d2611a41e687f309aa017400b409595f2026413687c080a30234041809500a2026657c8b0b0f8231543d540519026203c37d80510fe62f9c5bc87e10e7a2be418a8b0b0f820bcc3d5826904ce315c14781890131014626a86fb013e01440978269015d027e308873c812b204c04a825d0169025640782111026140400286930a8e155c37f82d1164e1f82046c083011a1d7404a880e811b020c046867f013d02d66398004815f2be43e040ad93521fca04fcac71019025610b8bbd00090236563875a8107003c3c880830b121e12041c00f0b2e1e4203ac075050a0a1c4534075910a0a0c4434073990604fa038c3f106462d12005c5a9001613e2037cc6b031d01b61e6820880d71df439280830e95018e03185970b0e1b82031c06b0d9a018c333807100de079c0d5406380c61a1403586cd00de01cc377871880c7018c03681df015a1c4a036c6f900e201d40364089974a09b4188837107260122036c08d09b501ae04483130cd6167c2ce85810dce01ac333807100de06b45f886a680d701b40388073012a027c00786a7015a1c4c5d1856d00d6074429f826d037902b65c58702813f1a14381800f0d5e1a9c61386c0812b2bfc168806f00e60ba41458684811b12743794063801e018c3534089801e1a9a035cb010d89018e34e86c480bf087c3ba4029805214fc284826b0a6a188c29c405d897a12dc4bb813480b7218c2cf404f84421d2a026c693000900f60cd8800806f003c00f402585520804583402181b62f4a00fc06b0f35007601980c704f50056010873a800f02545188007002a06c427084e30aea02b40274015800e003c66885b3000e003c02d4007803e304c1cb8a310b26001c0278117119630445b0804d0c2e1934007892309e61a5c08f8401002a2dc426e8cbd004a004c1208395082615fc59282290262022c301886110d2219442c885f10ce08940a4401589c215bc6098397022e2d842938394800f007c5b0892309e60cbc00a845f08fa153423f86e509c6137c34c819f036615bc08f84110b3e115c003827f0a85001e01b803d000e00740ad83ff12da259a00ec8d911ae233405788dc800f00f401b805d003a02342e58635000e24cc480892d015e24d201ec0370006017401e403788e200dc001803d91d623cc46f88ef00be23b201bc037007a235202ec0d516121c82023c74b02521d5a00fc015008e169c2ba84e1178e018c00f84f301a2010e0078356803f169c2ba84df183e02e42d485a70aea137c23e8043054e005427081d714620174268823d178e10542a2800f09ae07ec04f8357031a022453c83310176007a044c00100b2182c0448a1712c2283c232806f03aa02d2044c00100b2182c0448a770f4e02ee56987ae8113074c23784c50de613aa031c0470b4e15d42708bc70b52137c5f68c1f001e02e400a80d303ea03e407880eb06ae1a5c0e18003139627044e288e91336273c4e4806f08ca0aa40e984c50b99011e05c81e3002a076c02380bd017e034c0fa89a701f203c407582611836055c265801500c6168c2ba84e1178a168c2ba84df183e140c00a800f06ae135c4db80890116180c03789cb138227144cd89cf1392274423380ba80c7005400783570996135c2d085510226064c20384010a06018c5f680890116180c03789cb138227144cd89cf1392119405dc2a903a60ae2044c12b0f161652031c35709c60e240b980630256062a031c60303521cba023c1db002a28c40238009059e11f405d8398808f076c05c80150b46003c2ba84df09c2307c5e28047019e0b2c1c8835703f6027c000819f01ae182c044827f09a2001406e806308e21c842dd85c5010a261428b898a811313d42658015001e0d5c30585a3000215d426f8c1f0b0a037412d821101be018c39085c10c6a165404481210a2e) (ReplayFast.packedGroup 6 0x1ab4301402180fe02140108033011100b603385bb0b8a16e456e806d0b02160c09f819f005a17540428075004200ce5f6888e805b16042c1813f036e212c0ff801d065e010c1d38052800301b4041800919de009400b88bd00020aac01685b911821194019402d8106002403688bd19de16042ce85830bae019c0a78853005a00c445b805b080e05040a181e480670154383805d10f2074c34c886e805f020c0048025002e00ec0178001117a0154155887f01322302017c03b0b06007c0368083001233bc0128017005e0aac019839b06a60b7c14486070b7a2d940338031063100ce0128083002e002401d802f167a0cbc00e803d0b06007c67a831a805f01b467788a110f600bc03385c10c6a1924451402f8b02160c0168031006a00bc019885d113a21344418141027e011403887110ced014e2c08583027e2cbc0db8849029a2152025c5810b062134032885c8077078c0368083001233bc01280170076012c028806705ba16fc156860907420b82028c58300de00c40178033080e216c0a1884a8097160c13f8051007a206c27e804a80a3160c00f808b110500ee127803a809b00bc58485d68097160c00f881b009601346138072809b00c4501404b977a206a01dc06d0012009400b825b0002167401d806300b500ee2c085830096050409f822d036e09fc0268852801301dc412800900a220e40128017105e0aac02c8083107e16042c1813f1086067c2328099105606dc41184470076014a03bc00900c700f467a403f807a1fea004c083107e014441c8009107a11041dc859d08aa009400b882f0556016441a824f007e20b4031882500ee20ac055884280c707fc02c85810b06018c3bd8079807a33ca031c129023a018a03bc82d010620fc0288839107a11041dc859d08aa0094073806d0b02160c09f8339033e0a94411843d050e1d4c63b87468013002460f883a80131674028808300ee1174012883f0aa621145f6883119d620b4140806d053e11f403e8017105e016407385810b06118c03c80eb1596002441288370e36067c0d98c61105101e60288839076e020c41f84630b3a01dc22e80250aa621145f6883119d620b4140801700da0a7c01f882f04060aac02c80e70b02160c03c88251902011407f8107038a025203cc5810b06011e01e804680ef01dc0128083107e154c4228bed106233ac416828100da005c12d847d105e2cf419780930a3615441678c1080ef33ac4168025010620fc2a9884517da20c423e80e7073617e428d8007087101466758083004a005c41782ab00b220fc073840707f2210441d846300ee01e45d6883d108216042c18ce51976209457689ed008a050c0288107038901e625f884280ef2104036882d004a16042ce82a510460a1c1f14065836e04fa012c06d010622c44198017113233bc01285bb0b8a16e402a806d11560194430815b10da2bac45682b700ae22ca032c06d0b02160c601813f033e0194428802f0dfa021c457843f121901962c08583027e01b464081b7020e21f40af886c804b01b42c08583029e22bc5b285d700ce221c428803110c222ac0388c03027e027448640178106005c12288bc802f091411f806d010601e4677856b002e2a2403b88ab111222a40478b6500ca0aa446185b90b7e146c1668af50c1215442d3802519e203342fe407780da08fc03c808319de005c544888911560a044544017807a0014444806d115608dc2c18091011a005c16b80770fa90236036851c802f22245b285b90c4a00cc00b8af7012e2304232808c812f0d0443781d31181005e03688ab0aa6230c2b585710b02160c2b782ad05520b5445a88a90ea2027c3bc8341071e2fb443781cb0f6e137c45d851b002e2a940ae841f138502465b285c10c6a00cc2c08583003e1fec40d821705ba02cc2348486811f00cc2c18553003e0abc16e808b842e00f440d408980da01d4428884b0502213a041c40d080a15ac2c08583007a1244158864f038e1ba2040c03d000901e6122883480ef085c3bc403f80de20e401f882c80e70aac1198cb880df00d4019888c80db01b412b82550486092c41a8001111201bc03988be80df00cc200840d080e01bc45c88bd116e230426280e1076e21bc04180ff0dbd01ce2ce816302d221bc61c805a80db095412b8077106a21fc2c0859d0b0601b40b281dd00b6041c039407790fe167441a806d02ca0d2c02d406d80da21ba037c40d080e100445c88bd070222da036c83502be21fa024c0d9050e0b6a01bc26d0a7e0124151871d05d6088c01b814700fa022201bc26d0a7e012415182230e3a0bac03c8036809301dc0488097011200de0c4818500910036614800f006e1e4c01b800f001a1df4002846901150036006856b166500de61480370d22022a01bc007188600142c985850f522ffc401400d8116001c006859309a2310c2c286910f5220241468802801b003c00f859309a20014003806f188616142b4800f0b2613443c9808b000e1e443c78005006e086c2a38081099e2abc1ea83d10ee2052c0088155061a1a8c1cd857705fe0bec17e800d0eea183400c83870d72070c09f8a89098e26744ca84e906fd00de2c984d1000e310c002800f0b0a15ac01b806d0f261e4410d87790196314c3a58a95010305e43be406d89a20014037806d15ca1eba036c4d1000a)) (q (ReplayFast.packedGroup 6 0x15a003c001000e304c0078039004e003c01c8657012e01fa003c0011826003400780390066006c28080250246127464880068047008c00180688047012404e801e8023003c01780150036003402380290022000c011801a805331541c7802a8047008c2b28023001a002e03482d70015008e0068033001e012400d804b093a304c0288b3101010056006853d00090046026801f011e2c2a006c00d18aa09742c9838f0036005401185a4801b00240068011070e010c0168696801b003c01c8033002a00342d185450102265c03f8c8d01050046004867504ba00540078039003600a4045836f0afa0042014c01b04ba1404292841900fe321c03b4015806e0002008cc190051000e01e86af009e003c01e80a7008a000c02a86af006600040248065002223dc0338387182e19d42d48b0d059230f2001c03100be13e4357803d000600540d0805f195a1254247800d0d7d00f6001800f00d6004c00485d9002a00f2035c0a70135013e0498080807b00f418b400385ce00bc02780030a7a004424584f90dba0104006400385de0ba400180a70149000e00180a70089000e0cf801305d21abc00180810126015600986568007003c0358065010e000c0a58b2b04aa2582027c6af01850116007801300321abc32b8006804f195c0264013801e029c07d80a7001e00cc046804500321abc03280a3000202640278081002202a4009868f00cd004e000854700320264019838715722c34009802700aa1332054c54705e60bec03386b900ab097402a40998066002404c40a38236017c09285de808b006c09186af000e003c0128045184e013a022c03302663224000402d8082060402284a101461034202840f097a02a405581c10d3200b413c84d9145605ac51e40ab836230e4055827902c62a1426c8a3c8157277c26c8a1a81532a0c490816b02c6290c61c8a14814711d406240a1803e026c024809d98a6151454385a8813700cc0048019013300e4033817500f6008410d8417010d00a62728028811706340144039801201ec01c8001012e007a03ccc7b010100e601c853f0102006c3498b6300f100e6040809b16d6006a005c0690092022c01c801f0146021c0328043146e052c1cf81e3140e0dd411d800a812f006c040854704c9025603d8c5100f90156647801a807b0bdc17a8054803700f400d4093807a02ba012c03d004901ae01e806a809f00f40274091807a2d9a047c03d09f9023601e8234811700f43544089807a1efa043c03d0f1d021601e87b6810700f43ee407f807a1e8203ec03d0ea501ee01e877c80ef00f43ef4075807a1f2a039c03d0dad01c601e872e80df00f43a2406d807a1c7a034c03d0ef1019e01e877480cb00f43b84063807a1e0a030c03d0f3d017601e875680b700f43dc4059807a1d3a02bc03d0f91015601e879c80a700f43dd4051807a1d32026c03d0f69012e01e8758809300f43a54019807a1c9200bc03d0e75001e01e8728800b00f400c801a800300f400087d90d5e0122000c00500960e3c2c98001000e005c12280b6809700f4024c7b300021d0c007865b0435001601e80010e86001c01487c702ea003c10d82f70bfe0d8438487b2800300f40038029001e086c00087c705ee006c40481010009000601e800f0436304c3d9801b00021f9c00284690d262cc41be87f8808b127c014403b85aa32d201cc02f18aa0e3c0b88ab1005714a44b1401d83ce048c015401b801e1e4c01d873f024600e401d8045001e1e4c39f8123003600743ea4045801e1e4c01d80450e7d00ee02487c3033e003c3c9803b0fea323460987ae8093067c00787930076012200dc04b0e7e006c401404b801e1e4c35780448037003c3c9801b0d221fd2022c65b0f5d00ee26a803b008a12e201dc73f0236195c01d87af18261f0a024c007001a0d6402487d500960084004881b00f60012025c1f70d1a169c47e80ad01810126006839b0eee003c3c9812d0fa9011e2a1802e808b1c140f7403b823604dc552879280732a943e14035807a1f42019c00700510006000858a80630004599402f8002167a016ca85124a05ac52340258f1e048c39d402180022e8a00ec2bf00d22c4200bc309068d002654a80018106037404184f9000200240128017010616042c1802111420074434813f005a067c0db88910baa215a00ec0250106005c01088a1000201b40048cef0b02160c01880670b72093c56e8891003a0cbc02181c3074e07b44628a2900c221c2016c06d19de16042c1813f00e2067c0db827f009a215a010c025005e154c000806d010600246778055002e093c02880670b7200844528895055600741978043074e231c02b88c8804301b467780670b7617142dc85dd0b02160c0108883005a012c42e8b23033e04fa016c88300da16042ce8583005a067c591884d036621dc0818033112e0a7c140804680672fb444f88a3039e00e2016c5810b0603ea010c06d19de019c2df86090b7201542c08583055600b401080331096216c07d8add0bba067c0d98875020600d44428bed111e224c0e78be8806b189c0bd832f11160e9c0214033855601b4677801d065e010c1cd82db04fe0a040fb85810b3a160c0e1800310be03ac1f38bed0c55008615580670b7e18242dd85c500420074024832f0736010a010c5810b06216c010819f0cb2) (q (ReplayFast.packedGroup 4 0x1504006801b05ee1bd402e801b009612ac0404005802a00ba001c003001e001407d80070002002400b8035035e012a002c00719c6000400480050bf60222003c001000e124427c400580620012003c691007e078c00080070012017418d82170035001e0008013013e002451b805c8003002c0078001003e001c57c808f003500060058007001e007c552800b0042000400d8501001e007c08d8129007e14341e685de8017004401e800b0002006c04b8075000e003c03d801d15f20864109803b00460b1c03f4023800e01cc007807b0066164c04085470d2619e462e85570772106c07381770eee2bf200ec00f00f6001c1b180708023002c00180010066004403c807c802300740198001000e097c580820d00222a64291807300ea106c1bc86ef146e08542fb401d801e00cc000807b0832001c1ac80910a4600462a3808080170084005800d801e008a005c007001e006c0408c51012a1a4c5528469079a046c2ef805c800f0074007802500220064001800d001e001c005804880230074003801100da0204628801a802300440064025803a0034008806e803b00346098003001e0074034800f033e028200ec003000e196c028801d00c100360078067000e016402b8003010a28dc04481e3195a1a4402940078042001c02d8001012e) (ReplayFast.packedGroup 1 0xc020800080070014007800300c600643298086800b0004002800f000e000c0334007805e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19117 : (runProg 6 (evenMask 217) (s19117,get4 s19117 0) p19117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h100 h107 h110 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z7227,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u116 (R u100 Z1852 100) 116),Z3524⟩,⟨⟨Z262,Z6334,Z262,Z262⟩,⟨Z1077,(R Z7754 u28 28),Z1077,Z1077⟩,Z2030,(R Z4243 u120 120)⟩,⟨⟨(R u1 Z389 1),Z6759,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1265 121),(R u57 Z2512 57),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z625,(R Z6982 u28 28),Z625,Z625⟩,(R Z1579 u63 63),(R u126 (R u121 Z2997 121) 126),(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5869 u120 120) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z7278,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1895,Z3649⟩,⟨⟨Z295,Z6430,Z295,Z295⟩,(R Z1126 u94 94),(R u121 Z2117 121),(R Z4303 u120 120)⟩,⟨⟨Z446,(R Z6842 u28 28),Z446,Z446⟩,Z1322,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4946 u114 114)⟩,⟨⟨Z653,Z7052,Z653,Z653⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u127 Z3255 127),(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z7419,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1925,Z3823⟩,⟨⟨(R u71 Z324 71),(R (R Z6558 u28 28) u111 111),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u71 Z1163 71),Z2198,(R Z4363 u124 124)⟩,⟨⟨(R Z490 u76 76),Z6888,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1384,(R u126 Z2818 126),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨Z705,(R Z7108 u28 28),Z705,Z705⟩,(R u65 Z1694 65),Z3359,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6126,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z7591 u28 28),Z1044,Z1044⟩,(R u7 Z1981 7),(R Z4098 u114 114)⟩,⟨⟨(R u7 Z341 7),Z6733,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1208 u20 20),(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z4571 u115 115)⟩,⟨⟨(R u12 Z553 12),(R Z6907 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z2941 57),(R Z5299 u114 114)⟩,⟨⟨(R u71 Z748 71),Z7179,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1753 100),Z3445,(R Z5730 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5812 u107 107) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z7243,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1859 100),Z3550⟩,⟨⟨Z270,(R Z6362 u28 28),Z270,Z270⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z2055 u36 36) u48 48),Z4256⟩,⟨⟨(R u65 Z418 65),(R Z6769 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1274 121),(R u121 Z2551 121),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z631,(R Z6996 u28 28),Z631,Z631⟩,(R u127 Z1586 127),(R u57 Z3021 57),(R (R Z5385 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5966,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u114 114),Z7296,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1903,Z3666⟩,⟨⟨(R u7 Z304 7),(R Z6454 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1132 7),(R Z2131 u107 107),(R Z4308 u124 124)⟩,⟨⟨(R u12 Z456 12),Z6857,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1338,Z2749,(R Z4964 u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z7062,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1640,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z5479 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6034,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z7470,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3868⟩,⟨⟨(R u71 Z329 71),(R Z6706 u111 111),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u71 Z1171 71),(R Z2213 u171 171),(R Z4450 u115 115)⟩,⟨⟨(R u12 Z500 12),Z6892,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1391,Z2832,Z5198⟩,⟨⟨(R u7 Z714 7),(R Z7130 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1704 65),Z3378,(R (R Z5584 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z6150,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1054,(R Z7596 u28 28),Z1054,Z1054⟩,(R u7 Z1990 7),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z6738 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1219 84),Z2414,(R Z4584 u124 124)⟩,⟨⟨(R u12 Z561 12),Z6916,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1487,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5308 u124 124)⟩,⟨⟨(R u12 Z775 12),Z7193,(R u12 Z775 12),(R u12 Z775 12)⟩,Z1779,Z3472,(R (R Z5750 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5830 u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z7249 u28 28),Z864,Z864⟩,(R u116 (R u100 Z1864 100) 116),Z3613⟩,⟨⟨Z287,Z6382,Z287,Z287⟩,Z1103,(R u112 (R u100 Z2067 100) 112),Z4275⟩,⟨⟨(R u65 Z427 65),Z6789,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1280 121),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4714 u124 124)⟩,⟨⟨Z641,Z7038,Z641,Z641⟩,(R u127 Z1594 127),(R u57 Z3034 57),(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5982,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z7309,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1911,Z3691⟩,⟨⟨(R u7 Z314 7),Z6514,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1141 7),(R (R (R Z2161 u46 46) u58 58) u170 170),Z4330⟩,⟨⟨Z476,Z6868,Z476,Z476⟩,Z1358,Z2761,(R Z5015 u114 114)⟩,⟨⟨Z679,(R Z7072 u28 28),Z679,Z679⟩,(R (R Z1656 u94 94) u128 128),Z3319,(R (R Z5501 u115 115) u124 124)⟩⟩,⟨⟨⟨Z87,Z6058,Z87,Z87⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7513,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z1962,Z4058⟩,⟨⟨(R u71 Z333 71),Z6719,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1182,(R u12 Z2252 12),(R Z4530 u114 114)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6896,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u84 Z1422 84),(R (R Z2874 u115 115) u120 120),(R Z5245 u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z7136 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1720,Z3385,(R (R Z5623 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6214,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z7692 u28 28),Z1064,Z1064⟩,(R u7 Z1996 7),Z4196⟩,⟨⟨(R u71 Z365 71),Z6744,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1232 u120 120),(R Z2427 u63 63),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u140 140),Z6920,(R (R (R u12 Z571 12) u28 28) u140 140),(R (R (R u12 Z571 12) u28 28) u140 140)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2953 121),(R Z5325 u124 124)⟩,⟨⟨(R u112 Z794 112),Z7203,(R u112 Z794 112),(R u112 Z794 112)⟩,Z1791,Z3500,Z5764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5858 u114 114) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,(R Z7253 u28 28),Z884,Z884⟩,Z1879,Z3642⟩,⟨⟨Z291,Z6406,Z291,Z291⟩,Z1118,(R u57 Z2086 57),Z4283⟩,⟨⟨Z436,Z6814,Z436,Z436⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2633,(R (R Z4723 u120 120) u124 124)⟩,⟨⟨Z649,Z7042,Z649,Z649⟩,Z1600,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),(R Z7333 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,Z1921,Z3754⟩,⟨⟨(R u71 Z319 71),(R Z6542 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R Z2185 u110 110),Z4340⟩,⟨⟨Z486,Z6884,Z486,Z486⟩,Z1372,(R Z2770 u125 125),(R (R Z5024 u107 107) u115 115)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7091,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u1 Z1666 1),Z3351,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7587,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R Z1974 u110 110),Z4082⟩,⟨⟨(R u7 Z337 7),Z6725,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1202,Z2310,(R Z4546 u124 124)⟩,⟨⟨(R u12 Z547 12),Z6901,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1447,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R u71 Z736 71),Z7169,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1740 100),Z3425,(R Z5648 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6254 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R (R Z7738 u28 28) u111 111),Z1073,Z1073⟩,(R u71 Z2013 71),(R Z4220 u107 107)⟩,⟨⟨(R u71 Z369 71),Z6751,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1245 57),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R Z4643 u124 124)⟩,⟨⟨Z618,Z6934,Z618,Z618⟩,Z1555,(R u121 Z2961 121),(R Z5350 u124 124)⟩,⟨⟨(R u112 Z804 112),Z7220,(R u112 Z804 112),(R u112 Z804 112)⟩,(R u116 (R u100 Z1847 100) 116),Z3517,(R Z5784 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z7232,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u116 (R u100 Z1854 100) 116),Z3545⟩,⟨⟨Z267,Z6350,Z267,Z267⟩,⟨Z1079,(R Z7755 u28 28),Z1079,Z1079⟩,Z2033,(R Z4246 u124 124)⟩,⟨⟨(R u1 Z392 1),Z6760,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1268 121),(R u57 Z2515 57),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z626,(R Z6993 u28 28),Z626,Z626⟩,Z1581,(R u126 (R u121 Z2998 121) 126),(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5954,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z7289,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1897,Z3651⟩,⟨⟨Z296,(R Z6438 u111 111),Z296,Z296⟩,(R Z1127 u94 94),(R u121 Z2119 121),(R Z4305 u124 124)⟩,⟨⟨(R u12 Z452 12),(R Z6844 u28 28),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1328,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4947 u115 115)⟩,⟨⟨Z654,Z7054,Z654,Z654⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z5464 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6018 u111 111),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z7447 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1928,Z3824⟩,⟨⟨(R u71 Z325 71),(R Z6566 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u71 Z1165 71),Z2200,(R Z4364 u124 124)⟩,⟨⟨Z491,Z6889,Z491,Z491⟩,Z1388,(R (R Z2821 u114 114) u120 120),(R Z5052 u124 124)⟩,⟨⟨(R u7 Z707 7),Z7109,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1695 65),Z3372,(R (R Z5575 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6130 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z7592 u28 28),Z1046,Z1046⟩,(R u7 Z1984 7),(R Z4100 u114 114)⟩,⟨⟨(R u7 Z342 7),Z6734,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1209 84),(R (R (R Z2345 u110 110) u111 111) u125 125),Z4575⟩,⟨⟨(R u12 Z555 12),Z6909,(R u12 Z555 12),(R u12 Z555 12)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u57 Z2945 57),(R (R Z5300 u114 114) u120 120)⟩,⟨⟨Z758,Z7189,Z758,Z758⟩,Z1756,Z3446,(R (R Z5741 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z7244,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u116 (R u100 Z1860 100) 116),Z3608⟩,⟨⟨Z271,Z6366,Z271,Z271⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R u100 Z2057 100),Z4260⟩,⟨⟨(R u65 Z421 65),Z6782,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1276 121),(R (R Z2556 u114 114) u115 115),(R (R Z4703 u115 115) u124 124)⟩,⟨⟨Z632,(R Z7000 u28 28),Z632,Z632⟩,(R u127 Z1588 127),(R u57 Z3022 57),(R Z5386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5970,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z7297 u28 28),Z932,Z932⟩,Z1905,Z3670⟩,⟨⟨(R u7 Z306 7),(R Z6494 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2136,Z4314⟩,⟨⟨Z459,Z6858,Z459,Z459⟩,(R Z1339 u94 94),Z2755,(R Z4977 u124 124)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z7068,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1649,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6046,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7485,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z3966 u124 124)⟩,⟨⟨(R u71 Z330 71),Z6713,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),Z2242,(R Z4462 u124 124)⟩,⟨⟨(R u12 Z503 12),Z6893,(R u12 Z503 12),(R u12 Z503 12)⟩,Z1392,(R Z2851 u63 63),(R Z5206 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z7132 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1706,Z3380,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z6154,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1056,Z7629,Z1056,Z1056⟩,(R u7 Z1992 7),Z4191⟩,⟨⟨(R u71 Z362 71),Z6740,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1220 84),(R Z2423 u48 48),(R (R Z4599 u107 107) u114 114)⟩,⟨⟨(R u12 Z564 12),Z6917,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1490,(R u121 Z2949 121),(R (R Z5310 u120 120) u124 124)⟩,⟨⟨(R Z782 u48 48),Z7195,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1782,Z3489,(R (R Z5756 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5833 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z7250 u28 28),Z873,Z873⟩,(R u100 Z1866 100),Z3632⟩,⟨⟨Z288,(R Z6390 u111 111),Z288,Z288⟩,Z1105,(R u100 Z2069 100),Z4276⟩,⟨⟨(R u65 Z428 65),Z6794,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1288,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4715 u124 124)⟩,⟨⟨Z644,Z7039,Z644,Z644⟩,(R u127 Z1595 127),(R u127 (R u121 Z3057 121) 127),(R (R Z5406 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5986,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z7320,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1914,Z3692⟩,⟨⟨(R u7 Z316 7),(R Z6522 u111 111),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),(R (R (R Z2162 u46 46) u58 58) u170 170),Z4332⟩,⟨⟨Z483,Z6869,Z483,Z483⟩,(R (R Z1363 u28 28) u155 155),(R Z2766 u125 125),(R Z5016 u115 115)⟩,⟨⟨Z680,Z7078,Z680,Z680⟩,(R (R Z1658 u94 94) u128 128),Z3321,(R Z5504 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z6062 u28 28),Z88,Z88⟩,⟨(R u84 Z1013 84),Z7563,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1969,Z4060⟩,⟨⟨Z334,Z6720,Z334,Z334⟩,Z1184,(R u12 Z2258 12),(R Z4531 u114 114)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6897,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u84 Z1425 84),Z2888,(R Z5266 u124 124)⟩,⟨⟨(R u7 Z723 7),Z7146,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,Z3386,(R Z5630 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6218,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z7696 u28 28),Z1067,Z1067⟩,(R u7 Z1997 7),Z4211⟩,⟨⟨(R u71 Z366 71),(R Z6745 u111 111),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1235,(R u112 Z2498 112),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨Z599,Z6921,Z599,Z599⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2955 121),Z5336⟩,⟨⟨Z798,Z7204,Z798,Z798⟩,(R u100 Z1792 100),Z3501,(R Z5766 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R Z7254 u28 28) u111 111),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1885,Z3644⟩,⟨⟨Z292,(R Z6410 u28 28),Z292,Z292⟩,Z1121,(R u57 Z2089 57),Z4284⟩,⟨⟨Z440,Z6818,Z440,Z440⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2719,Z4921⟩,⟨⟨Z650,(R Z7043 u28 28),Z650,Z650⟩,Z1606,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5415 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z7334,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1922,Z3756⟩,⟨⟨(R u71 Z320 71),(R Z6546 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R Z2187 u110 110),(R Z4346 u114 114)⟩,⟨⟨(R Z487 u76 76),Z6885,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1373,(R Z2771 u125 125),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7095,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u1 Z1672 1),Z3352,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z7588 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1975 u110 110),Z4084⟩,⟨⟨(R u7 Z338 7),Z6726,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1203 u20 20),(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4548 u124 124)⟩,⟨⟨(R u12 Z548 12),Z6903,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1461,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5287 u115 115)⟩,⟨⟨(R u71 Z739 71),Z7173,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1743,Z3427,(R (R Z5650 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6298,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z7742 u28 28),Z1074,Z1074⟩,(R u71 Z2016 71),Z4224⟩,⟨⟨(R u71 Z370 71),Z6753,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),(R (R u112 (R Z2506 u110 110) 112) u128 128),(R Z4644 u124 124)⟩,⟨⟨Z620,Z6950,Z620,Z620⟩,Z1564,(R u121 Z2962 121),(R Z5367 u114 114)⟩,⟨⟨(R Z805 u76 76),Z7222,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u100 Z1848 100),Z3519,(R (R Z5786 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5808 u107 107) u115 115) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z7235 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u116 (R u100 Z1856 100) 116),Z3546⟩,⟨⟨Z268,Z6354,Z268,Z268⟩,⟨Z1082,(R (R Z7763 u28 28) u111 111),Z1082,Z1082⟩,(R (R Z2052 u36 36) u48 48),(R Z4247 u124 124)⟩,⟨⟨(R u1 Z398 1),Z6763,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1270 121),(R u57 Z2518 57),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z628,(R Z6994 u28 28),Z628,Z628⟩,Z1582,Z3018,(R Z5382 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5958,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z7293,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1899,Z3661⟩,⟨⟨Z297,Z6446,Z297,Z297⟩,(R Z1128 u94 94),(R u121 Z2126 121),(R Z4306 u124 124)⟩,⟨⟨(R u12 Z453 12),(R (R Z6845 u28 28) u111 111),(R u12 Z453 12),(R u12 Z453 12)⟩,(R Z1336 u94 94),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4950 u124 124)⟩,⟨⟨Z657,Z7056,Z657,Z657⟩,Z1637,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6026,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7449 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1931,Z3854⟩,⟨⟨(R u71 Z327 71),Z6582,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),Z2207,(R Z4415 u124 124)⟩,⟨⟨(R Z492 u76 76),Z6890,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1389,Z2825,(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z7118 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1698 65),Z3373,(R (R Z5579 u115 115) u124 124)⟩⟩,⟨⟨⟨Z141,Z6138,Z141,Z141⟩,⟨Z1049,(R Z7593 u28 28),Z1049,Z1049⟩,(R u7 Z1986 7),(R Z4114 u124 124)⟩,⟨⟨(R u7 Z343 7),Z6735,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,(R (R Z2346 u110 110) u125 125),(R Z4582 u124 124)⟩,⟨⟨(R u12 Z557 12),Z6911,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1484,(R u57 Z2946 57),(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u12 Z764 12),Z7191,(R u12 Z764 12),(R u12 Z764 12)⟩,(R Z1763 u114 114),Z3449,(R (R Z5745 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5823 u114 114) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z7247,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u116 (R u100 Z1861 100) 116),Z3609⟩,⟨⟨Z272,Z6370,Z272,Z272⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u112 Z2058 112),Z4271⟩,⟨⟨(R u65 Z422 65),(R Z6783 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1277 121),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z635,Z7033,Z635,Z635⟩,(R u127 Z1589 127),(R u57 Z3032 57),(R (R Z5387 u107 107) u120 120)⟩⟩,⟨⟨⟨Z35,Z5974,Z35,Z35⟩,⟨Z935,Z7298,Z935,Z935⟩,Z1908,Z3689⟩,⟨⟨(R u7 Z309 7),Z6498,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u7 Z1137 7),(R (R (R Z2157 u46 46) u58 58) u170 170),Z4316⟩,⟨⟨Z472,Z6864,Z472,Z472⟩,(R Z1340 u94 94),Z2757,(R Z4989 u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z7070,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R (R Z1654 u94 94) u128 128),Z3317,(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6050,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R Z7491 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1953,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z331 71),Z6714,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),Z2245,(R Z4463 u124 124)⟩,⟨⟨Z519,Z6894,Z519,Z519⟩,Z1393,(R u127 Z2865 127),(R Z5220 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7133 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1712,Z3382,(R Z5608 u107 107)⟩⟩,⟨⟨⟨Z194,Z6190,Z194,Z194⟩,⟨Z1058,(R Z7651 u28 28),Z1058,Z1058⟩,(R u7 Z1993 7),Z4192⟩,⟨⟨(R u71 Z363 71),Z6741,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1222,(R (R Z2425 u48 48) u63 63),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z6918,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2951 121),(R Z5318 u107 107)⟩,⟨⟨Z787,Z7198,Z787,Z787⟩,(R Z1787 u36 36),Z3491,(R (R Z5758 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5835 u120 120) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z7251 u28 28),Z881,Z881⟩,Z1871,Z3633⟩,⟨⟨Z289,Z6398,Z289,Z289⟩,Z1108,(R u112 (R u100 Z2074 100) 112),(R Z4278 u107 107)⟩,⟨⟨(R u65 Z430 65),Z6795,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2629,(R Z4716 u124 124)⟩,⟨⟨Z646,Z7040,Z646,Z646⟩,(R u127 Z1597 127),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5990 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z7322 u28 28),Z943,Z943⟩,Z1919,Z3696⟩,⟨⟨(R u7 Z317 7),(R Z6534 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1145 7),Z2177,(R Z4334 u107 107)⟩,⟨⟨Z484,(R Z6875 u111 111),Z484,Z484⟩,(R (R Z1364 u28 28) u155 155),(R Z2767 u125 125),(R Z5019 u124 124)⟩,⟨⟨Z683,Z7083,Z683,Z683⟩,Z1659,Z3326,(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6066,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7568 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R Z1971 u110 110),Z4064⟩,⟨⟨(R u7 Z335 7),Z6723,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1191,(R u112 (R u100 Z2279 100) 112),Z4539⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z6898 u111 111),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u84 Z1431 84),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5268 u107 107)⟩,⟨⟨(R u7 Z725 7),Z7147,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1732,Z3388,(R (R Z5641 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6238,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z7729,Z1070,Z1070⟩,(R u71 Z2007 71),Z4215⟩,⟨⟨(R u71 Z367 71),Z6748,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1239 57),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R Z4628 u114 114)⟩,⟨⟨Z609,(R Z6922 u28 28),Z609,Z609⟩,Z1553,(R u121 Z2956 121),(R Z5338 u124 124)⟩,⟨⟨(R u112 Z799 112),Z7214,(R u112 Z799 112),(R u112 Z799 112)⟩,(R (R Z1817 u107 107) u115 115),Z3503,(R (R Z5777 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5864 u115 115) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z7266,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1893,Z3645⟩,⟨⟨Z293,Z6418,Z293,Z293⟩,(R Z1123 u94 94),(R u57 Z2095 57),(R Z4291 u114 114)⟩,⟨⟨(R u12 Z443 12),Z6835,(R u12 Z443 12),(R u12 Z443 12)⟩,Z1316,Z2735,Z4927⟩,⟨⟨Z651,Z7044,Z651,Z651⟩,Z1614,(R u126 Z3204 126),(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R Z7358 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1923,Z3757⟩,⟨⟨(R u71 Z321 71),(R Z6550 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R Z2188 u110 110),Z4356⟩,⟨⟨(R Z488 u76 76),Z6886,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1375,(R u126 Z2806 126),(R Z5034 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z7097 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u65 Z1689 65),Z3353,(R Z5551 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z7589 u28 28),Z1023,Z1023⟩,(R Z1976 u110 110),(R Z4088 u107 107)⟩,⟨⟨(R u7 Z339 7),(R Z6728 u111 111),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1205 u20 20),Z2339,(R Z4554 u107 107)⟩,⟨⟨(R u12 Z550 12),Z6905,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1464,(R u57 Z2939 57),(R Z5290 u124 124)⟩,⟨⟨(R u71 Z742 71),Z7176,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1749 100),Z3441,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6306,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z7743 u28 28),Z1075,Z1075⟩,(R u71 Z2019 71),(R Z4230 u114 114)⟩,⟨⟨Z386,(R Z6754 u28 28),Z386,Z386⟩,(R u57 Z1250 57),Z2507,(R Z4679 u114 114)⟩,⟨⟨Z621,(R Z6961 u28 28),Z621,Z621⟩,Z1565,(R u121 Z2963 121),(R Z5371 u124 124)⟩,⟨⟨Z811,Z7223,Z811,Z811⟩,(R u100 Z1849 100),Z3521,(R (R Z5791 u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z7238 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u116 (R u100 Z1858 100) 116),Z3547⟩,⟨⟨Z269,Z6358,Z269,Z269⟩,Z1088,(R Z2053 u36 36),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z415 65),Z6764,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1271 121),(R u121 Z2550 121),(R (R Z4699 u115 115) u120 120)⟩,⟨⟨Z629,(R Z6995 u28 28),Z629,Z629⟩,(R u127 Z1583 127),(R u57 Z3020 57),(R (R Z5384 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5962,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z7295,Z907,Z907⟩,Z1900,Z3663⟩,⟨⟨Z298,Z6450,Z298,Z298⟩,Z1129,(R u121 Z2128 121),(R Z4307 u124 124)⟩,⟨⟨(R u12 Z455 12),(R Z6847 u28 28),(R u12 Z455 12),(R u12 Z455 12)⟩,(R Z1337 u94 94),Z2748,Z4956⟩,⟨⟨Z663,Z7057,Z663,Z663⟩,Z1638,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z5477 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6030,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R (R Z7450 u28 28) u111 111),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1937,Z3866⟩,⟨⟨(R u71 Z328 71),Z6598,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R Z2212 u171 171),(R Z4416 u124 124)⟩,⟨⟨(R u12 Z499 12),(R Z6891 u28 28),(R u12 Z499 12),(R u12 Z499 12)⟩,Z1390,Z2826,Z5197⟩,⟨⟨(R u7 Z713 7),Z7119,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1703 65),Z3375,(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6142,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1051,(R (R Z7594 u28 28) u111 111),Z1051,Z1051⟩,(R u7 Z1987 7),(R Z4115 u124 124)⟩,⟨⟨(R u7 Z344 7),Z6737,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),Z2412,(R Z4583 u124 124)⟩,⟨⟨(R u12 Z559 12),Z6912,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1485,(R u57 Z2947 57),(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R u12 Z770 12),(R Z7192 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,Z1765,Z3469,(R Z5748 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5826 u114 114) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z7248 u28 28),Z859,Z859⟩,(R u116 (R u100 Z1863 100) 116),Z3610⟩,⟨⟨Z284,Z6378,Z284,Z284⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R u112 (R u100 Z2061 100) 112),Z4274⟩,⟨⟨(R u65 Z424 65),Z6786,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4711 u120 120)⟩,⟨⟨Z637,Z7037,Z637,Z637⟩,(R u127 Z1592 127),(R u57 Z3033 57),(R (R Z5388 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5978,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z7308,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1909,Z3690⟩,⟨⟨(R u7 Z312 7),Z6502,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1139 7),(R (R (R Z2159 u46 46) u58 58) u170 170),Z4328⟩,⟨⟨Z473,Z6865,Z473,Z473⟩,Z1341,Z2758,(R Z5010 u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z7071,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R (R Z1655 u94 94) u128 128),Z3318,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6054,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7503,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1957,Z4056⟩,⟨⟨(R u71 Z332 71),Z6717,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),(R u12 Z2246 12),(R Z4464 u124 124)⟩,⟨⟨(R Z540 u76 76),Z6895,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1421,(R u127 Z2866 127),(R Z5233 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z7134 u28 28) u111 111),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1718,Z3384,(R Z5615 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6194 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z7690 u28 28),Z1060,Z1060⟩,(R u7 Z1995 7),Z4194⟩,⟨⟨(R u71 Z364 71),Z6743,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1225 84),(R (R Z2426 u48 48) u63 63),(R (R Z4603 u107 107) u115 115)⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),Z6919,(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2952 121),Z5323⟩,⟨⟨(R u112 Z788 112),Z7201,(R u112 Z788 112),(R u112 Z788 112)⟩,(R Z1788 u36 36),Z3498,(R (R Z5759 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z7252 u28 28),Z882,Z882⟩,Z1874,Z3641⟩,⟨⟨Z290,Z6402,Z290,Z290⟩,Z1112,Z2083,(R Z4279 u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z6808 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2632,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z647,Z7041,Z647,Z647⟩,(R u127 Z1598 127),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),Z7332,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1920,Z3750⟩,⟨⟨(R u71 Z318 71),(R Z6538 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u7 Z1146 7),(R Z2183 u110 110),(R Z4336 u107 107)⟩,⟨⟨Z485,Z6880,Z485,Z485⟩,(R (R Z1365 u28 28) u155 155),(R Z2769 u125 125),(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z689,Z7084,Z689,Z689⟩,(R u1 Z1663 1),Z3328,(R Z5519 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z7578 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R Z1972 u110 110),Z4068⟩,⟨⟨(R u7 Z336 7),Z6724,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1197,Z2295,(R Z4545 u124 124)⟩,⟨⟨(R Z545 u107 107),Z6900,(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R Z1443 u76 76) u124 124),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5275 u124 124)⟩,⟨⟨(R u71 Z733 71),Z7158,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1734 u36 36),Z3390,(R (R Z5645 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6242,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z7734 u28 28),Z1072,Z1072⟩,(R u71 Z2010 71),Z4216⟩,⟨⟨(R u71 Z368 71),Z6749,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1242 57),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R Z4631 u115 115)⟩,⟨⟨Z615,Z6923,Z615,Z615⟩,Z1554,(R u121 Z2957 121),Z5348⟩,⟨⟨(R u112 Z800 112),(R Z7217 u28 28),(R u112 Z800 112),(R u112 Z800 112)⟩,(R u100 Z1846 100),Z3505,(R (R Z5781 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z7267,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1894,Z3647⟩,⟨⟨Z294,Z6426,Z294,Z294⟩,(R Z1124 u94 94),(R u121 Z2115 121),Z4299⟩,⟨⟨(R u12 Z444 12),(R Z6841 u28 28),(R u12 Z444 12),(R u12 Z444 12)⟩,Z1317,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4935 u124 124)⟩,⟨⟨Z652,Z7049,Z652,Z652⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z7413 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1924,Z3822⟩,⟨⟨(R u71 Z322 71),(R Z6554 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),Z2194,(R Z4362 u124 124)⟩,⟨⟨(R Z489 u76 76),Z6887,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1379,(R u126 Z2807 126),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7107,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u65 Z1692 65),Z3357,(R (R Z5557 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z7590 u28 28),Z1032,Z1032⟩,Z1977,Z4092⟩,⟨⟨(R u7 Z340 7),Z6731,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1207 u20 20),(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z4567 u114 114)⟩,⟨⟨(R u12 Z551 12),Z6906,(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2940 57),(R (R Z5298 u114 114) u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z7178 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1751 100),Z3443,(R (R Z5723 u107 107) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z6310 u28 28),Z247,Z247⟩,⟨Z1076,(R Z7749 u28 28),Z1076,Z1076⟩,(R u71 Z2022 71),Z4239⟩,⟨⟨Z387,Z6757,Z387,Z387⟩,(R u57 Z1251 57),(R u57 Z2509 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z623,Z6971,Z623,Z623⟩,(R Z1577 u63 63),(R (R u121 Z2964 121) u125 125),(R Z5376 u114 114)⟩,⟨⟨(R u1 Z814 1),Z7226,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u116 (R u100 Z1850 100) 116),Z3522,(R (R Z5794 u107 107) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19117 ok19117)
