import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954863185889493046) (lf 8560226103384309628990) (lf 90117)) (node (lf 15503646887) (lf 1008922876307046484) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 1130525566220091472) (lf 16577650871) (lf 16577650871))) (node (node (lf 13490135177) (lf 15033171979) (lf 13490135177) (lf 13490135177)) (node (lf 16040452263) (lf 864791188308705334) (lf 16040452263) (lf 16040452263)) (node (lf 122060220809366) (lf 1130531058946473992) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293455) (lf 9395814412) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 7822284261949826400280) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 119860458373178) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099679) (lf 138002668584992) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 11408850976) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 119852807700508) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 13691846728) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444022773874507946) (lf 1130507971886301232) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 83571943637016) (lf 1071950177185087530) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 1138823) (lf 475147) (lf 1044949469739221062) (lf 1138823)) (node (lf 127554490237064) (lf 126455380951142) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436465225) (lf 1053968771272458330) (lf 5436465225) (lf 5436465225)) (node (lf 2105595) (lf 6493929528659879837704) (lf 2105595) (lf 2105595))) (node (node (lf 112711552868493) (lf 136355146457208) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 1103503963892465676) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 10066591766) (lf 3440925) (lf 3440925))) (node (node (lf 116560313335940) (lf 7896161310237346398232) (lf 116560313335940) (lf 116560313335940)) (node (lf 175926222913568) (lf 123153758814266) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 1103492970386636836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244369) (lf 91270471270436) (lf 3244369) (lf 3244369))) (node (node (lf 35736342732825) (lf 13422362652) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745161) (lf 119860189937736) (lf 57730333745161) (lf 57730333745161)) (node (lf 909361) (lf 16443326538) (lf 909361) (lf 909361)) (node (lf 10200743947) (lf 8560289146082511536176) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 4630618117) (lf 1116998270033264704) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 1035926877187293236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 16644030584) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 114358336749576) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 864785696656195608) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 1130517865746268182) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 855766398478565398) (lf 3326247) (lf 3326247))) (node (node (lf 7895918115861830975622) (lf 1008889887871205400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161633475) (lf 981896881838440512) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 134701315047462) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 104464745218086) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 16643981340) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360290619402) (lf 14631403610) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007267) (lf 134702925807678) (lf 2007267) (lf 2007267)) (node (lf 123151744991243) (lf 13959299142) (lf 123151744991243) (lf 123151744991243)))) (node (node (node (lf 581639) (lf 116556688949259) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 8043735278220454035508) (lf 4228259887) (lf 4228259887)) (node (lf 186922882998354) (lf 1130500272620437512) (lf 186922882998354) (lf 186922882998354)) (node (lf 3178761) (lf 936823494653034504) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 9150395792063801491480) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 128655075295286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1103503964831989786) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 104463939911706) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 864790088797028380) (lf 50031738740763) (lf 50031738740763)) (node (lf 918844288368394372) (lf 8265123235300205346880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 1103489672254357546) (lf 8121032807) (lf 8121032807)) (node (lf 3408249) (lf 8560172046994641551398) (lf 3408249) (lf 3408249))) (node (node (lf 12148121765) (lf 13691617338) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 981901275455766612) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007221) (lf 138002668585030) (lf 2007221) (lf 2007221)) (node (lf 1409035) (lf 130856782774366) (lf 1409035) (lf 1409035))))) (node (node (node (node (lf 155659) (lf 12214919222) (lf 8560289153779092930622) (lf 155659)) (node (lf 11208532105) (lf 116559776301140) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 136353804124246) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 1130534362313244752) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 221195) (lf 123154631475296) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 981884780365168694) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951382) (lf 1130493675819008012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227927) (lf 127552744914956) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 8486367048604578218008) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 116556688949306) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 138003608223776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162439) (lf 13959299104) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 900825483422728220) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 8265096218100487585864) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523735119) (lf 1130514568956166192) (lf 8523735119) (lf 8523735119)) (node (lf 819738704125280280) (lf 11811733552) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1204363) (lf 15704612922) (lf 1044957166320730182) (lf 1204363)) (node (lf 10994520702000933650442) (lf 7084369478396991160372) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573325) (lf 126458870415456) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 693629115311538184) (lf 2105565) (lf 2105565))) (node (node (lf 918828891447050372) (lf 810731499300290584) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 137998775877654) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211553) (lf 91269531746326) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 954846692342661144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620231151792) (lf 1032250) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 1130525563267301412) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424597) (lf 114360215797796) (lf 3424597) (lf 3424597))) (node (node (lf 35736342700049) (lf 981901273039798300) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912455598217) (lf 9150593976835685220424) (lf 114912455598217) (lf 114912455598217)) (node (lf 860241) (lf 2007128) (lf 860241) (lf 860241)) (node (lf 83572212875288) (lf 114361960628286) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 918839889179967540) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 1103458883646619656) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 130851011411976) (lf 3187075) (lf 3187075))) (node (node (lf 1433759) (lf 981879286968041496) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 8486484158687564480566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 1130534358420930582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 1071939182068809750) (lf 3309867) (lf 3309867))) (node (node (lf 1253401) (lf 10201579544) (lf 1253401) (lf 1253401)) (node (lf 1459212463588810818) (lf 7896161332227578953792) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 131407277777123) (lf 1130517866820010022) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440993) (lf 114360350015526) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 15704506396) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 15436709990) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 1130531062570352702) (lf 2023651) (lf 2023651)) (node (lf 136348770959388) (lf 15972810822) (lf 136348770959388) (lf 136348770959388)))) (node (node (node (lf 1122313) (lf 14362435670) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 117659824472116) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 1130507969201946632) (lf 14295916741) (lf 14295916741)) (node (lf 3293449) (lf 8560226073697495678984) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 7379517368183718068248) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814563866) (lf 954868679756480570) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034719) (lf 137999715434528) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391803) (lf 10335485978) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897410068490) (lf 98964502642716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630151028807) (lf 123158187999296) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 1103492970789290026) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506553) (lf 8560226090190170095654) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 11543756858) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1008922873220038740) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 138003608223814) (lf 8121147479) (lf 8121147479)) (node (lf 819754097556504628) (lf 882809986475393086) (lf 819754097556504628) (lf 819754097556504628))))) (node (node (node (node (lf 548883) (lf 1116992772475125814) (lf 107758045675588) (lf 548883)) (node (lf 15637733513) (lf 14631141466) (lf 15637733513) (lf 15637733513)) (node (lf 14027448523) (lf 8486511200076538052698) (lf 14027448523) (lf 14027448523)) (node (lf 141303956300009) (lf 1103509466953613406) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269899) (lf 1916939) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 128655074738230) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603545) (lf 16442818572) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408153) (lf 8560145011103226118156) (lf 3408153) (lf 3408153))) (node (node (lf 12147957893) (lf 7822320290746845429784) (lf 12147957893) (lf 12147957893)) (node (lf 105565935485086) (lf 117656200593466) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018385) (lf 1130496975964553252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293511) (lf 15972810784) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 1008911876090232860) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 954873080621727816) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877774) (lf 1103509463866605616) (lf 131407344877774) (lf 131407344877774)) (node (lf 900803497418096664) (lf 127555160834096) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1597587) (lf 981890277923356683) (lf 999913472794493008) (lf 1597587)) (node (lf 96218878664867) (lf 819754096684089396) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085556881) (lf 1035951068054077536) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 7453223270889304653832) (lf 1810621) (lf 1810621))) (node (node (lf 81605370723245044590002182) (lf 963853888912588824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856932) (lf 981896881167351862) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426767385) (lf 1103478675795738646) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195173) (lf 104463671476246) (lf 3195173) (lf 3195173))) (node (node (lf 100615582834835) (lf 9150548914451132366872) (lf 100615582834835) (lf 100615582834835)) (node (lf 140750441906352) (lf 136347898544186) (lf 140750441906352) (lf 140750441906352)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 130852890460196) (lf 3178841) (lf 3178841))) (node (node (lf 87046201075363972919820304) (lf 14630469660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114362699776136) (lf 136352864600136) (lf 114362699776136) (lf 114362699776136)) (node (lf 974947) (lf 16443572328) (lf 974947) (lf 974947)) (node (lf 3892543499) (lf 130854635290686) (lf 3892543499) (lf 3892543499)))) (node (node (node (lf 13221601413) (lf 136353133191288) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123812) (lf 105565196386356) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 134699301470216) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 855758701897170952) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 1116987275789402136) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 8486511180285328752694) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956382669815962) (lf 1130496975293464602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260721) (lf 1071939182068957206) (lf 3260721) (lf 3260721))) (node (node (lf 48930482233353) (lf 11543199772) (lf 48930482233353) (lf 48930482233353)) (node (lf 117111478853827) (lf 1053958873922830400) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 1103509463195516966) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 130853024677926) (lf 3285391) (lf 3285391))) (node (node (lf 8338730055520019054755) (lf 100067101327414) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509461699) (lf 128658297159782) (lf 129206509461699) (lf 129206509461699)) (node (lf 2056403) (lf 138001863196740) (lf 2056403) (lf 2056403)) (node (lf 11543863354) (lf 13959364688) (lf 11543863354) (lf 11543863354)))) (node (node (node (lf 9740205143286557491204) (lf 1008926172627337306) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702699) (lf 981883683269722164) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 1103492968507588616) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 84671790792716) (lf 3244301) (lf 3244301))) (node (node (lf 14027202705) (lf 819738703521300504) (lf 14027202705) (lf 14027202705)) (node (lf 12685058221) (lf 12885426234) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664121374) (lf 138000520839200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244351) (lf 7231979445490303877146) (lf 3244351) (lf 3244351))) (node (node (lf 119857170497674) (lf 112162400288796) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217785703672605851654) (lf 126456722931776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 1103503965905731626) (lf 136355080093896) (lf 136355080093896)) (node (lf 3416479) (lf 96768432144426) (lf 3416479) (lf 3416479))) (node (node (lf 10847144912192639614982) (lf 105564660023360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990906280989769924) (lf 14228111444) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800631) (lf 1130517869235929162) (lf 8523800631) (lf 8523800631)) (node (lf 12080021515) (lf 936853181466984510) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 1138821) (lf 105562444922938) (lf 999906875724726340) (lf 1138821)) (node (lf 15637815433) (lf 1917100) (lf 15637815433) (lf 15637815433)) (node (lf 16040714443) (lf 126458467762266) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437736) (lf 1130534363923857512) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 9887580933094851559428) (lf 16644137080) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 864788446912544912) (lf 7822284278442500816950) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 134699570216972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 693636808134836246) (lf 3195163) (lf 3195163))) (node (node (lf 98966248243332) (lf 9150485864056349065240) (lf 98966248243332) (lf 98966248243332)) (node (lf 35738356162593) (lf 128657490919482) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315920) (lf 1130507971080994852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195211) (lf 999903577189629984) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 1116998268757737500) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1053959973971345480) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 16845881406) (lf 131407076245678) (lf 131407076245678)) (node (lf 963853892201398296) (lf 882802289893998640) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 872488965) (lf 12886007872) (lf 1071984262045827160) (lf 872488965)) (node (lf 783720904639398026) (lf 954862082686664756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 941365585509941392) (lf 136354877866086) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563640382) (lf 792708307113869320) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433745) (lf 1116976278524887064) (lf 1433745) (lf 1433745)) (node (lf 12685058227) (lf 116560447045686) (lf 12685058227) (lf 12685058227)) (node (lf 1794139) (lf 1130507970141470742) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 10067050518) (lf 3211559) (lf 3211559))) (node (node (lf 118209782161559) (lf 981868290106933272) (lf 118209782161559) (lf 118209782161559)) (node (lf 5033746499) (lf 8043681241621995257920) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 16845684774) (lf 15772442819) (lf 15772442819)) (node (lf 3391835) (lf 8560145024297365651492) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 1117015860944044060) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 14228750420) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987)) (node (lf 116557561364508) (lf 122058944790596) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 846773498580074636) (lf 918844287226544180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 1103473177297993736) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 882780298453483528) (lf 3449251) (lf 3449251))) (node (node (lf 5435957261) (lf 7379508360984463310872) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305045) (lf 1130511268944838682) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 91269800181786) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 1409052) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 8265105220901695832128) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108013067185963174) (lf 1130500274902138922) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424627) (lf 8191210143922015158310) (lf 3424627) (lf 3424627))) (node (node (lf 1315079680977813508) (lf 128655075672118) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8634004080183119200394) (lf 1053959974776651860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691)) (node (lf 116559776407636) (lf 14898937944) (lf 116559776407636) (lf 116559776407636)))) (node (node (node (lf 13490004101) (lf 119855828156506) (lf 13490004101) (lf 13490004101)) (node (lf 11745452199) (lf 15704948788) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 137997836812296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 7453232280287582666764) (lf 3162383) (lf 3162383))) (node (node (lf 1237139) (lf 10201022488) (lf 1237139) (lf 1237139)) (node (lf 35738356211759) (lf 105561572507706) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 138001863180320) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 8781559990880253329434) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305635340) (lf 100064014286876) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1646665) (lf 1053968769527627840) (lf 1646665) (lf 1646665)) (node (lf 1126030764498763978) (lf 1103512761998884906) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3441023) (lf 11409227818) (lf 3441023) (lf 3441023))) (node (node (lf 12282290339) (lf 1117002670294368328) (lf 12282290339) (lf 12282290339)) (node (lf 990906280989720716) (lf 9150566962934502342742) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130775) (lf 1103509465611436106) (lf 16712130775) (lf 16712130775)) (node (lf 100059450884107) (lf 1071961172301365310) (lf 100059450884107) (lf 100059450884107)))))) (node (node (node (node (node (lf 155653) (lf 963870384875814966) (lf 999903577189843006) (lf 155653)) (node (lf 127005875298467) (lf 14228488276) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1008923972731666518) (lf 7449747535) (lf 7449747535)) (node (lf 1117028512710705334) (lf 1103509466014089296) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7379382255801213173892) (lf 128657893974112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 900819985864540214) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 1130534357481406472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 114358605185036) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 7896071238244798824472) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 1671226) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708973774) (lf 16442392608) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178821) (lf 12751192096) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 123151745237020) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 1035940077903855688) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1103489672657010736) (lf 1957999) (lf 1957999)) (node (lf 83572212072472) (lf 999892582073565226) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 1204359) (lf 1138746) (lf 122052099637318) (lf 1204359)) (node (lf 127555161342088) (lf 136355146727544) (lf 127555161342088) (lf 127555161342088)) (node (lf 6510223433) (lf 1035947769519194202) (lf 6510223433) (lf 6510223433)) (node (lf 2056413) (lf 82472499068936) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835717) (lf 15704612990) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 1053947878135300150) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 1130525561656688652) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 855766396733489174) (lf 3490077) (lf 3490077))) (node (node (lf 116560313385092) (lf 8265096191712208519192) (lf 116560313385092) (lf 116560313385092)) (node (lf 106115691421873) (lf 15435874362) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490641) (lf 1130514568150859812) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342673) (lf 792723700276658212) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 109959619084316) (lf 53328528777241) (lf 53328528777241)) (node (lf 99135754527527676485877768) (lf 981894678385999944) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944145) (lf 16845979722) (lf 7449944145) (lf 7449944145)) (node (lf 1035911486239457304) (lf 107764890763326) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 4630814725) (lf 105561572507659) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 1116991671687921716) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1117021365884354662) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 9127526408) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 900814493675225112) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 9150548930943806783542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 137998776336406) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 8191210135125922136086) (lf 3162411) (lf 3162411))) (node (node (lf 7896026202252887867526) (lf 126454038577176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15235375299) (lf 1008918479602712640) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 137999849930790) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 1032220) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 119860458668122) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 138001460691006) (lf 2007251) (lf 2007251)) (node (lf 229387) (lf 720966) (lf 229387) (lf 229387)))) (node (node (node (lf 1122439) (lf 981902375571374166) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 8265096207105371308084) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647172) (lf 16442785800) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211529) (lf 74772696842248) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 810731504266543128) (lf 5436088337) (lf 5436088337)) (node (lf 34638576050203) (lf 1116992771602710582) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1130525562596212762) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 10335338522) (lf 3424567) (lf 3424567))) (node (node (lf 50031738707987) (lf 954862082686615580) (lf 50031738707987) (lf 50031738707987)) (node (lf 954873085387358340) (lf 119859653066816) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274569) (lf 1130511270018580522) (lf 7047274569) (lf 7047274569)) (node (lf 3424633) (lf 91265371258918) (lf 3424633) (lf 3424633))) (node (node (lf 11611185285) (lf 119858310889530) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 123159530176596) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 16442392646) (lf 2023543) (lf 2023543)) (node (lf 15704883339) (lf 130857453863016) (lf 15704883339) (lf 15704883339))))) (node (node (node (node (lf 286731) (lf 12214255627) (lf 8781650082664010203198) (lf 286731)) (node (lf 15637733541) (lf 14362706006) (lf 15637733541) (lf 15637733541)) (node (lf 6375989319) (lf 14362329174) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 134705073340504) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 352267) (lf 15436144742) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 1008906378532044854) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348821) (lf 1130494775330652172) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 130851279847436) (lf 3277079) (lf 3277079))) (node (node (lf 12147957907) (lf 9150449835259330035736) (lf 12147957907) (lf 12147957907)) (node (lf 864796144030826654) (lf 981902372551442490) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 134705744511008) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211591) (lf 720928) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 954868679756480540) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 116561655005256) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 1130517867491098672) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 819738704393715736) (lf 114361021104176) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1335435) (lf 8456192011) (lf 1071978764487606342) (lf 1335435)) (node (lf 1342097980609806346) (lf 8043600170231632674868) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085573321) (lf 15705309280) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 9127067656) (lf 2105533) (lf 2105533))) (node (node (lf 647185) (lf 83566776254488) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1130493676490096662) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 747680006213517334) (lf 3244321) (lf 3244321))) (node (node (lf 84023517438318590189256710) (lf 8043744270026546003992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140750441922748) (lf 128658296324154) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942032) (lf 1103509463061299236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490133) (lf 11006574628) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293657) (lf 14227767324) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595131529) (lf 1008916276150272072) (lf 128106595131529) (lf 128106595131529)) (node (lf 860209) (lf 2056280) (lf 860209) (lf 860209)) (node (lf 11543863324) (lf 12751405118) (lf 11543863324) (lf 11543863324)))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 7822284277342989189172) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139))) (node (node (lf 1695903) (lf 1008900884732313624) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 9150566945342316298294) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 137999044313114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 936831191771381782) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768329) (lf 1035911485635477528) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868501719538221060) (lf 8043735284817523802176) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726957799) (lf 137999850078246) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 11140792358) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 136347898544156) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1917132) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1103512763341062206) (lf 2023635) (lf 2023635)) (node (lf 8455946251) (lf 114362765934666) (lf 8455946251) (lf 8455946251)))) (node (node (node (lf 9739988966106397196292) (lf 1035945571099918422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 8265123228703135580212) (lf 4228243495) (lf 4228243495)) (node (lf 14832804037) (lf 1103489669972656136) (lf 14832804037) (lf 14832804037)) (node (lf 3326217) (lf 999873890375893000) (lf 3326217) (lf 3326217))) (node (node (lf 14026940557) (lf 8264961083723387158552) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 963875879145439290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 137999849668640) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 122056126218266) (lf 3440955) (lf 3440955))) (node (node (lf 120407194820755) (lf 100059450884124) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630687899719) (lf 8486511185782886891584) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016103) (lf 1130514568553513002) (lf 16712016103) (lf 16712016103)) (node (lf 3539321) (lf 1044926379995103270) (lf 3539321) (lf 3539321))) (node (node (lf 56628540203047) (lf 1008911881190768704) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 126458065109076) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 134705744511046) (lf 8121147447) (lf 8121147447)) (node (lf 864790088797028363) (lf 8191237178713918963774) (lf 864790088797028363) (lf 864790088797028363))))) (node (node (node (node (lf 548899) (lf 100064618856502) (lf 1044942872669372484) (lf 548899)) (node (lf 11879620745) (lf 15033794656) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 1053965472737525850) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284712) (lf 1130531064717836382) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1400971) (lf 1917067) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 1116992771199549494) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 16845471756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424537) (lf 76971720097804) (lf 3424537) (lf 3424537))) (node (node (lf 14295441541) (lf 7896107267041817853976) (lf 14295441541) (lf 14295441541)) (node (lf 864796144030826654) (lf 1008926169741606970) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1130500274499485732) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 882809985133166624) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 12885426204) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 8043744296414825070664) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877742) (lf 1130531061630828592) (lf 131407344877742) (lf 131407344877742)) (node (lf 900803497686532120) (lf 130853695766576) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1597603) (lf 981890281211904064) (lf 1044949469739286608) (lf 1597603)) (node (lf 129204361732267) (lf 864790088797077556) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085524113) (lf 128657893867616) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058959936684220) (lf 8781388844198808289288) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1187979) (lf 1008889885857382424) (lf 1187979) (lf 1187979)) (node (lf 20669964338) (lf 13691699254) (lf 20669964338) (lf 20669964338)) (node (lf 103971162662587912732344344) (lf 1130500273559961622) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227941) (lf 10066903062) (lf 3227941) (lf 3227941))) (node (node (lf 118207768879251) (lf 963853891597418520) (lf 118207768879251) (lf 118207768879251)) (node (lf 1597507) (lf 918844288031850560) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1103478676869480486) (lf 15772475619) (lf 15772475619)) (node (lf 3227993) (lf 7231979450987862016036) (lf 3227993) (lf 3227993))) (node (node (lf 87046201075363972919787536) (lf 119855223881756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1044949476249731208) (lf 13422805064) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974931) (lf 16846225512) (lf 974931) (lf 974931)) (node (lf 105557411463179) (lf 13153910852) (lf 105557411463179) (lf 105557411463179)))) (node (node (node (lf 1351813) (lf 963886877818667092) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 8486367063997741006900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 137997836353544) (lf 14698602707) (lf 14698602707)) (node (lf 3260675) (lf 8191210127429340741640) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 94568201568280) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 9150593966940080570422) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 1130500273828397082) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 10335027226) (lf 3309873) (lf 3309873))) (node (node (lf 1261056276323049494) (lf 105564659515420) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 117111747289283) (lf 9150539929242110165056) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787996386) (lf 1130531060959739942) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3309935) (lf 7231979452087373643814) (lf 3309935) (lf 3309935))) (node (node (lf 1351717) (lf 864791195556511798) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 126457528434790) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056371) (lf 1130517868833275972) (lf 2056371) (lf 2056371)) (node (lf 109962706640968) (lf 122059750096976) (lf 109962706640968) (lf 109962706640968)))) (node (node (node (lf 9740205143287027277830) (lf 14630469643) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702695) (lf 123157382692916) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 693631314334793740) (lf 3260685) (lf 3260685))) (node (node (lf 936845489248239752) (lf 864774695634288664) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 2007072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277119) (lf 855768597501820954) (lf 3277119) (lf 3277119))) (node (node (lf 981871590588432522) (lf 12214255644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821732469624815622) (lf 15705047104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411962059) (lf 1130525563669954602) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359103) (lf 792726998811541546) (lf 3359103) (lf 3359103))) (node (node (lf 10847144912193109417990) (lf 954873083708735560) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 936861435992506508) (lf 1035944470984310868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 138002265997386) (lf 7986798679) (lf 7986798679)) (node (lf 12080734260) (lf 104459510792254) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 1204357) (lf 119855827861562) (lf 1044942872669519940) (lf 1204357)) (node (lf 96768164659336) (lf 16644407416) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 15705260122) (lf 16040845519) (lf 16040845519)) (node (lf 140754200461544) (lf 630578720528236552) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9887580933094851559428) (lf 1106046) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 7896071254737473241142) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 137998105100300) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 84672461881366) (lf 3244315) (lf 3244315))) (node (node (lf 116558434287748) (lf 900803496814116888) (lf 116558434287748) (lf 116558434287748)) (node (lf 175926223028272) (lf 119855223881786) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315872) (lf 1103489671851704356) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293515) (lf 1044939574134423584) (lf 3293515) (lf 3293515))) (node (node (lf 14966579351) (lf 105561572507676) (lf 14966579351) (lf 14966579351)) (node (lf 57730333810761) (lf 9150548940839411433544) (lf 57730333810761) (lf 57730333810761)) (node (lf 1076488969238724782) (lf 16443277380) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 981868290710913048) (lf 1044931877553094704) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 8781695136252470034526) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 981883680853540916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322190992) (lf 15436071014) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 104462731952136) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695889) (lf 83571339657240) (lf 1695889) (lf 1695889)) (node (lf 12148170917) (lf 954863185017077814) (lf 12148170917) (lf 12148170917)) (node (lf 52232909840411) (lf 1130511268676403222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 122055857782806) (lf 3227943) (lf 3227943))) (node (node (lf 118209782145171) (lf 123155503644696) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 109964048269376) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1130507971215212582) (lf 15772442787) (lf 15772442787)) (node (lf 3440987) (lf 8781505953182282924068) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 123153758814236) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1035944476218802260) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 138001460543550) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 117653515763723) (lf 127556503011396) (lf 117653515763723) (lf 117653515763723)))) (node (node (node (lf 73735) (lf 14227767307) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 8265042163909842763828) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1130494775062216712) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 7674728314962298044424) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 8043591147639215128600) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161174) (lf 12214845494) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305037) (lf 137999044624410) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 747682205236772890) (lf 3473717) (lf 3473717))) (node (node (lf 32437539397651) (lf 136350985551900) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996326) (lf 16443064362) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539315) (lf 8560145025396877279270) (lf 3539315) (lf 3539315))) (node (node (lf 11611185315) (lf 100067101884470) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478226456714) (lf 9150548947436481200212) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224480056518695862450) (lf 1103509465208782916) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 117659288035414) (lf 15570108504) (lf 117659288035414) (lf 117659288035414)))) (node (node (node (lf 10268844169) (lf 119855223881739) (lf 10268844169) (lf 10268844169)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 1103503963624030216) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 93467883945996) (lf 3211535) (lf 3211535))) (node (node (lf 1269907) (lf 1035911484024504344) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 981894675969933370) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162959) (lf 16844898336) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440961) (lf 999883785980543002) (lf 3440961) (lf 3440961))) (node (node (lf 156132597514252) (lf 105557411708956) (lf 156132597514252) (lf 156132597514252)) (node (lf 44535120453701) (lf 1035933475868033088) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498763946) (lf 1130534359763107882) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3506559) (lf 122057199960106) (lf 3506559) (lf 3506559))) (node (node (lf 15503515811) (lf 109962706534472) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 981902374967394390) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 1130534361910591562) (lf 16712130743) (lf 16712130743)) (node (lf 864791193341919286) (lf 909831584239665214) (lf 864791193341919286) (lf 864791193341919286)))))) (node (node (node (node (node (lf 286725) (lf 981884783653765174) (lf 1044939574134636606) (lf 286725)) (node (lf 8486322024707295297670) (lf 1035944474071318612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 126458199326806) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 1130531063778312272) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 1117015862219309152) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 954863182198292534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254360342678) (lf 1130485979237498892) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162391) (lf 9395961868) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 8043645190834743672856) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 15705145402) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265145767599913156766) (lf 16845045792) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195205) (lf 13153894432) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 136347495383068) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874311) (lf 1117004871196672072) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735143) (lf 134701986136112) (lf 8523735143) (lf 8523735143)) (node (lf 94568201642008) (lf 104465416306736) (lf 94568201642008) (lf 94568201642008)))) (node (node (node (lf 1335431) (lf 126452897726522) (lf 127550328864838) (lf 1335431)) (node (lf 127555161325704) (lf 15704883326) (lf 127555161325704) (lf 127555161325704)) (node (lf 12396644407632502259728) (lf 128657491214426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056381) (lf 84671522357256) (lf 2056381) (lf 2056381))) (node (node (lf 774698310208405636) (lf 136348771008632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 9150449851752004452406) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 1130534357749841932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 82469277925398) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 141300197744817) (lf 1916986) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 134701180977188) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375445) (lf 104464611000356) (lf 3375445) (lf 3375445))) (node (node (lf 53328528777233) (lf 1671196) (lf 53328528777233) (lf 53328528777233)) (node (lf 99135754527527676485861384) (lf 123158724870216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944113) (lf 16443375696) (lf 7449944113) (lf 7449944113)) (node (lf 1116976279532273688) (lf 12751257662) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9463472261) (lf 105562445430848) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 98964502691892) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 128658296520806) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 122054918258696) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1433735) (lf 954857689203769368) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 963870384271835190) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 1130525562327777302) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195179) (lf 82469278236694) (lf 3195179) (lf 3195179))) (node (node (lf 7896026205551489900678) (lf 15704719384) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1017928978064244931) (lf 13691781184) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273252903) (lf 1103492970520854566) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342687) (lf 11140644902) (lf 3342687) (lf 3342687))) (node (node (lf 15235063971) (lf 128658296324124) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 15034056800) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 1130525565012131902) (lf 2007219) (lf 2007219)) (node (lf 1138716) (lf 14898937926) (lf 1138716) (lf 1138716)))) (node (node (node (lf 1237127) (lf 1008923973604081750) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (node (lf 186922882998340) (lf 16845438984) (lf 186922882998340) (lf 186922882998340)) (node (lf 3227913) (lf 1044909887320539144) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 819738698957897752) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629418) (lf 900825483422728250) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034767) (lf 1103509462390210586) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522871) (lf 111061009776666) (lf 3522871) (lf 3522871))) (node (node (lf 85231410240267290920763402) (lf 12080021532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 954875284410613892) (lf 9150566950839874437184) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755017) (lf 134701583482922) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 999890383050162214) (lf 3449251) (lf 3449251))) (node (node (lf 12148056197) (lf 1409082) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 1053965472334872660) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 16845045830) (lf 8523817079) (lf 8523817079)) (node (lf 136350985707640) (lf 882809985267433534) (lf 136350985707640) (lf 136350985707640))))) (node (node (node (node (lf 548875) (lf 1035927978913873974) (lf 8781695118660283990078) (lf 548875)) (node (lf 11879637129) (lf 1035945573582946390) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 1117010363788755030) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 134705744511064) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 614411) (lf 15435874315) (lf 614411) (lf 614411)) (node (lf 1369129474381430800) (lf 12214288438) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603593) (lf 1130496974353940492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 7231979437793722482700) (lf 3293463) (lf 3293463))) (node (node (lf 14295441555) (lf 864774699795087384) (lf 14295441555) (lf 14295441555)) (node (lf 105565935550638) (lf 14362001466) (lf 105565935550638) (lf 105565935550638)) (node (lf 1004422578034032798) (lf 138004682096672) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227975) (lf 14898937888) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 963875879145439260) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 1053958874459701320) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411994831) (lf 138000521166896) (lf 131407411994831) (lf 131407411994831)) (node (lf 83572212318232) (lf 11811881008) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1597579) (lf 9329164346) (lf 1071984262045827142) (lf 1597579)) (node (lf 1342104577880973322) (lf 100067638165556) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123709085556937) (lf 136354475212896) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007261) (lf 6125057697579801018376) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 864774695634042904) (lf 385055) (lf 385055)) (node (lf 819754100241744018) (lf 900819989488533558) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287234073) (lf 1130494776001740822) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277089) (lf 96767089967126) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279848181766) (lf 8265105198911463276568) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1153027620231151792) (lf 126452293746746) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668560) (lf 1103512761596231716) (lf 140752589668560) (lf 140752589668560)) (node (lf 3539285) (lf 122056797306916) (lf 3539285) (lf 3539285))) (node (node (lf 87045020344130017658339344) (lf 116556688949276) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035209) (lf 126457259802696) (lf 128107132035209) (lf 128107132035209)) (node (lf 663601) (lf 16443490398) (lf 663601) (lf 663601)) (node (lf 98965375057948) (lf 122058542137406) (lf 98965375057948) (lf 98965375057948)))) (node (node (node (lf 1155205) (lf 116561923440651) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 8043645206227906461748) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 1130485978969063432) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 855758700689211400) (lf 3219847) (lf 3219847))) (node (node (lf 1695919) (lf 11543969816) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 981884782781349942) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029609626) (lf 1130493676758532122) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211569) (lf 999881586957287446) (lf 3211569) (lf 3211569))) (node (node (lf 48930482233367) (lf 1117021360649863192) (lf 48930482233367) (lf 48930482233367)) (node (lf 1459205866317692932) (lf 8265096213702441074752) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777063) (lf 1103503965637296166) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 122056931524646) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 112162267037748) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 16644669560) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 1130534361105285182) (lf 2023603) (lf 2023603)) (node (lf 9329164316) (lf 13556711498) (lf 9329164316) (lf 9329164316)))) (node (node (node (lf 79791760533807327459983364) (lf 1117010364661170262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 134699301781512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178765) (lf 1044909887320686600) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (node (lf 12953559221) (lf 981890277923356730) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 138000118136864) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 127553684439066) (lf 3506491) (lf 3506491))) (node (node (lf 86871821664394) (lf 864791188308672540) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687883331) (lf 9150593972437638709312) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257865) (lf 1130517867088445482) (lf 15638257865) (lf 15638257865)) (node (lf 3187075) (lf 8560289140584953397286) (lf 3187075) (lf 3187075))) (node (node (lf 10846928735012479320070) (lf 12886310976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301325) (lf 15705210964) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 138004279394374) (lf 8523800679) (lf 8523800679)) (node (lf 981883684142137396) (lf 8560172060188781084734) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064887291958) (lf 8560199085085080240196) (lf 77978150488493595035746308)) (node (lf 15637815461) (lf 1117015864433901664) (lf 15637815461) (lf 15637815461)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284712) (lf 1130534363252768862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1663115) (lf 16644104312) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 100064014319670) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1130507969470382092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 936825694213242892) (lf 3490073) (lf 3490073))) (node (node (lf 14295670937) (lf 8265042148516679974936) (lf 14295670937) (lf 14295670937)) (node (lf 105015575691422) (lf 14630469690) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332689952801) (lf 16443015204) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457353) (lf 936853181466918944) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 1035933474257109020) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 8265105225299742343240) (lf 57730333745221) (lf 57730333745221)) (node (lf 1076488969238724782) (lf 1130534360165761072) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 112160387686424) (lf 7231979457584931782704) (lf 112160387686424) (lf 112160387686424)))) (node (node (node (lf 7158066364012550996100) (lf 1008911876090232839) (lf 8781695128555888640080) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 900818886352912436) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322191048) (lf 1117015861346893920) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438225983) (lf 91268592222216) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187975) (lf 10200776728) (lf 1187975) (lf 1187975)) (node (lf 169328347856932) (lf 128656552149046) (lf 169328347856932) (lf 169328347856932)) (node (lf 103972048137830297584074776) (lf 16442900502) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3309861) (lf 111060741341206) (lf 3309861) (lf 3309861))) (node (node (lf 100615985504407) (lf 8265123213309972791320) (lf 100615985504407) (lf 100615985504407)) (node (lf 4765294659) (lf 7822320312737077985344) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 855774095059959844) (lf 3277145) (lf 3277145))) (node (node (lf 87046201075363972785569808) (lf 15033171996) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127556839309448) (lf 1053968770064498760) (lf 127556839309448) (lf 127556839309448)) (node (lf 974899) (lf 16443621486) (lf 974899) (lf 974899)) (node (lf 105562444922908) (lf 114362363281476) (lf 105562444922908) (lf 105562444922908)))) (node (node (node (lf 1613957) (lf 981901276328181844) (lf 1613957) (lf 1613957)) (node (lf 846773498580123788) (lf 9150449850652492824628) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134467) (lf 1103472077786349576) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 8560145008904202862600) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 810731499703140376) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 16845586458) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 855768595756744730) (lf 3375413) (lf 3375413))) (node (node (lf 10268893321) (lf 109962706092060) (lf 10268893321) (lf 10268893321)) (node (lf 117111747322053) (lf 954868682575216704) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 1103512761730449446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 855775193363628070) (lf 3482023) (lf 3482023))) (node (node (lf 1315079680977813508) (lf 12215222326) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 129207314768067) (lf 8265105231896812109908) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 134703328460868) (lf 1859795) (lf 1859795)) (node (lf 13691617419) (lf 127557308317776) (lf 13691617419) (lf 13691617419)))) (node (node (node (lf 9731907717) (lf 128657491320922) (lf 9731907717) (lf 9731907717)) (node (lf 12819243183) (lf 1008905281033994292) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 9395503116) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 900803493190123544) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 128655745876026) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 2056224) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1035927976698888220) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768226848774) (lf 136352327729216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 1103509463463952426) (lf 131407411765419) (lf 131407411765419)) (node (lf 3383707) (lf 11409080362) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 1008916279237279816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769868) (lf 119861129461846) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986667575) (lf 1103503968053215306) (lf 7986667575) (lf 7986667575)) (node (lf 98964502642699) (lf 999903577189695550) (lf 98964502642699) (lf 98964502642699))))) (node (node (node (node (lf 1335429) (lf 119856096297018) (lf 8781695121958818873412) (lf 1335429)) (node (lf 127555161342116) (lf 1409150) (lf 127555161342116) (lf 127555161342116)) (node (lf 1071978771065200842) (lf 136354072559706) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056427) (lf 5682272789415183171592) (lf 2056427) (lf 2056427))) (node (node (lf 1206973497100812292) (lf 1032203) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691421747) (lf 8043645207327418089526) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 1130514566540247052) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389))) (node (node (lf 116560313385106) (lf 1008918476918358040) (lf 116560313385106) (lf 116560313385106)) (node (lf 175926223028256) (lf 15033172026) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457250336) (lf 134701180829732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178833) (lf 1071961172301299744) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 112163608395804) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 963880279876485192) (lf 48933703852041) (lf 48933703852041)) (node (lf 909417) (lf 2007110) (lf 909417) (lf 909417)) (node (lf 981868290979348504) (lf 909823887658270768) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 4630585349) (lf 128655746490432) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 1008905279020417076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1008921229322158224) (lf 16644915320) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884026638398) (lf 107761266884616) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302667) (lf 819749700382408728) (lf 1302667) (lf 1302667)) (node (lf 12685058213) (lf 8043744286519220420662) (lf 12685058213) (lf 12685058213)) (node (lf 1558297154224275530) (lf 137998776188950) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 127553416003606) (lf 3260711) (lf 3260711))) (node (node (lf 118209782210711) (lf 8486511163792654336024) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161584323) (lf 900825487046672448) (lf 14161584323) (lf 14161584323)) (node (lf 1053968771877191842) (lf 1103489671985922086) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3490139) (lf 93469628776486) (lf 3490139) (lf 3490139))) (node (node (lf 2886000675) (lf 15435874332) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 981902380201885782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669)) (node (lf 119852807454731) (lf 130855037943876) (lf 119852807454731) (lf 119852807454731)))) (node (node (node (lf 188423) (lf 14228217940) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 109963242962996) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 1130496974085505032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 882780299661443080) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 8264952076524132401176) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 1053968768856539190) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 1130514567479771162) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 747682206444732442) (lf 3506485) (lf 3506485))) (node (node (lf 50029725442067) (lf 819754091852234780) (lf 50029725442067) (lf 50029725442067)) (node (lf 954875284611965122) (lf 9150548936441364922432) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1108016365720846502) (lf 16845717546) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 8781505954281794551846) (lf 3252619) (lf 3252619))) (node (node (lf 12148056227) (lf 105564659515450) (lf 12148056227) (lf 12148056227)) (node (lf 8634058123378647646346) (lf 963886876946251860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040053) (lf 1130534361507938372) (lf 2040053) (lf 2040053)) (node (lf 119858311290970) (lf 15972810840) (lf 119858311290970) (lf 119858311290970)))) (node (node (node (lf 110511187435657) (lf 119856096591962) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452267) (lf 12080627764) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 1130525561388253192) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244303) (lf 96766418878476) (lf 3244303) (lf 3244303))) (node (node (lf 1466515) (lf 1116976278525132824) (lf 1466515) (lf 1466515)) (node (lf 69823350956087) (lf 13422362682) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162911) (lf 138002265882656) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506497) (lf 11140382752) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 109955995090972) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 128655746383936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498567338) (lf 16443113520) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539327) (lf 127554758180906) (lf 3539327) (lf 3539327))) (node (node (lf 12282355879) (lf 1671340) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 123159664394326) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 138002668650576) (lf 16577781975) (lf 16577781975)) (node (lf 900819990360948790) (lf 936853182003937342) (lf 900819990360948790) (lf 900819990360948790)))))) (node (node (node (node (node (lf 548869) (lf 1008906381418037302) (lf 1071961172301512766) (lf 548869)) (node (lf 11879637157) (lf 1117009267364134996) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 15705227350) (lf 6375989323) (lf 6375989323)) (node (lf 66528440295513) (lf 1103512764549021776) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 106507) (lf 123153758814219) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 963870381587251254) (lf 1450033) (lf 1450033)) (node (lf 135254830145686) (lf 137998104789004) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211543) (lf 122055186694156) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 14227767354) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973726) (lf 134705073340448) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342661) (lf 573472) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 8456192028) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 7896161336625625464904) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 138000521019440) (lf 7449927727) (lf 7449927727)) (node (lf 94568201674776) (lf 107763951239216) (lf 94568201674776) (lf 94568201674776)))) (node (node (node (lf 1597575) (lf 15703949319) (lf 130849266401350) (lf 1597575)) (node (lf 1400875) (lf 819754092120686644) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 1117012562812010586) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105589) (lf 693629114103578632) (lf 2105589) (lf 2105589))) (node (node (lf 918813498284261508) (lf 94568200765464) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 864791192469504054) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 1130488178931875862) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178785) (lf 999881586956828694) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 9150539907251877609496) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624304816) (lf 16643981370) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 1103503965503078436) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391829) (lf 11006427172) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 126457528238108) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035269) (lf 1053965471529566280) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449747505) (lf 16846028880) (lf 7449747505) (lf 7449747505)) (node (lf 83571944439832) (lf 111063425695806) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1122437) (lf 963880280480464968) (lf 1122437) (lf 1122437)) (node (lf 95119232770189) (lf 7379562419573154644020) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 136355146350712) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 127552476479496) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 963864888458526744) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 119858981978166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1103509462121775126) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 1044917583901933590) (lf 3244331) (lf 3244331))) (node (node (lf 7896026205551422750854) (lf 136349643374616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 112163071967296) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 111061815083046) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 126452293746716) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 1117015866581385312) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 1103509464806129726) (lf 2056439) (lf 2056439)) (node (lf 15704612892) (lf 15570108486) (lf 15704612892) (lf 15704612892)))) (node (node (node (lf 1368199) (lf 14362001419) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 954862085505450036) (lf 4228243499) (lf 4228243499)) (node (lf 14832804051) (lf 1103486371437723656) (lf 14832804051) (lf 14832804051)) (node (lf 3260681) (lf 936823495189987336) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 7084369463003828371480) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629402) (lf 112163071459386) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 1130534358689366042) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 114359544709146) (lf 3359035) (lf 3359035))) (node (node (lf 85232590831888008332066826) (lf 1116991671687872540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284611965060) (lf 981890280339488832) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8121032777) (lf 138000118366250) (lf 8121032777) (lf 8121032777)) (node (lf 3473785) (lf 936839987864404006) (lf 3473785) (lf 3473785))) (node (node (lf 810742502000967812) (lf 15704883258) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793849485) (lf 9150593983432754987092) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 134705073340486) (lf 8121147495) (lf 8121147495)) (node (lf 11543863422) (lf 7674728344649111994430) (lf 11543863422) (lf 11543863422))))) (node (node (node (node (lf 286739) (lf 128655075401782) (lf 936856480001867844) (lf 286739)) (node (lf 15637815463) (lf 117659287928918) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 123159932829786) (lf 7449862223) (lf 7449862223)) (node (lf 206716307046488) (lf 138004682096728) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1155211) (lf 15436177510) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1035927976698921014) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 1130500272888872972) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 855760900920426508) (lf 3326231) (lf 3326231))) (node (node (lf 14295670931) (lf 918844285347495960) (lf 14295670931) (lf 14295670931)) (node (lf 105565935550622) (lf 128657222451258) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 15570108448) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 981890277923356700) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 9150539933640156676168) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994799) (lf 1130525564072607792) (lf 131407411994799) (lf 131407411994799)) (node (lf 864774695634010119) (lf 122057602613296) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 1335443) (lf 900825483422728199) (lf 8560226109981379395658) (lf 1335443)) (node (lf 10994520702000933650442) (lf 9150404814656219037748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724066449) (lf 15033417824) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007229) (lf 738665110377365512) (lf 2007229) (lf 2007229))) (node (node (lf 647215) (lf 900803493189877784) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 963882482657837110) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 1130496975025029142) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326241) (lf 792716003695263766) (lf 3326241) (lf 3326241))) (node (node (lf 84023517546408279781031942) (lf 117657945423896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140750441922736) (lf 15704506426) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589652176) (lf 1130534359360454692) (lf 140752589652176) (lf 140752589652176)) (node (lf 3490135) (lf 127554355527716) (lf 3490135) (lf 3490135))) (node (node (lf 87046200935750735069642768) (lf 14362001436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127557309112516) (lf 15705112648) (lf 127557309112516) (lf 127557309112516)) (node (lf 7047094321) (lf 16846143582) (lf 7047094321) (lf 7047094321)) (node (lf 100064886702108) (lf 127556100358206) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 11074117765) (lf 1671303) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 8265006135112823734324) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 7674701293364533772296) (lf 3227907) (lf 3227907))) (node (node (lf 7600842271574581133446) (lf 1035922482496585752) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130494776270176282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 1044917583902081046) (lf 3244337) (lf 3244337))) (node (node (lf 48929945346057) (lf 1116976278928293912) (lf 48929945346057) (lf 48929945346057)) (node (lf 112713432342723) (lf 116561118134336) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 1130525563401519142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539297) (lf 127554489745446) (lf 3539297) (lf 3539297))) (node (node (lf 15235113123) (lf 12081004596) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 1671294) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056419) (lf 134703328313412) (lf 2056419) (lf 2056419)) (node (lf 100067101990966) (lf 122059347443786) (lf 100067101990966) (lf 100067101990966)))) (node (node (node (lf 9740205138888510980100) (lf 117656200593419) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 9150566944242804670516) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 137997836664840) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 82472767504396) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 9150404799263056248856) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 1008911876090232890) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 134701985955872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 130852219371546) (lf 3522875) (lf 3522875))) (node (node (lf 119857371897994) (lf 900819985864507420) (lf 119857371897994) (lf 119857371897994)) (node (lf 98530627489893313900199942) (lf 1008911878103760960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 138000118513706) (lf 16712016073) (lf 16712016073)) (node (lf 3219847) (lf 8781650069469870669862) (lf 3219847) (lf 3219847))) (node (node (lf 10847144907794593103878) (lf 1116998272247857216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 136353669906516) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 138004682096710) (lf 8523800663) (lf 8523800663)) (node (lf 12080701492) (lf 8781532989073698357310) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1106053) (lf 105557411708939) (lf 936856480538820676) (lf 1106053)) (node (lf 15637717129) (lf 15436447846) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 1008926171754922074) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477940) (lf 1103512766159634536) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1155085) (lf 16643981323) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 7379562420672666271798) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348761) (lf 1130511268005314572) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162395) (lf 999876089399148556) (lf 3162395) (lf 3162395))) (node (node (lf 14295670917) (lf 109961363914776) (lf 14295670917) (lf 14295670917)) (node (lf 1581121) (lf 1035947767908483130) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 16845668388) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 104459510726688) (lf 3162443) (lf 3162443))) (node (node (lf 14966579355) (lf 128655745875996) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 117661166649416) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407344681134) (lf 16443228222) (lf 131407344681134) (lf 131407344681134)) (node (lf 954846692946640920) (lf 855780692129726512) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1089541) (lf 1008911876090232843) (lf 1044957166320730200) (lf 1089541)) (node (lf 129204361715875) (lf 112162266103860) (lf 129204361715875) (lf 129204361715875)) (node (lf 8265082710607389065360) (lf 15705358438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640414) (lf 93467615510536) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302673) (lf 1035911484024258584) (lf 1302673) (lf 1302673)) (node (lf 20669964324) (lf 112162400878646) (lf 20669964324) (lf 20669964324)) (node (lf 103972048137830297449857048) (lf 16845553686) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162407) (lf 114359276273686) (lf 3162407) (lf 3162407))) (node (node (lf 118208171548823) (lf 119856968712216) (lf 118208171548823) (lf 118208171548823)) (node (lf 5033730115) (lf 7896107289032050409536) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 16443031590) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 8191210142822503530532) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 1035951066443415580) (lf 1335331) (lf 1335331)) (node (lf 127557309112456) (lf 128656283254856) (lf 127557309112456) (lf 127557309112456)) (node (lf 811059) (lf 16846274670) (lf 811059) (lf 811059)) (node (lf 116553869918219) (lf 13154058308) (lf 116553869918219) (lf 116553869918219)))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 864790092957876276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1130493675550572552) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 8781505937789120135176) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 7084360455804573614104) (lf 3288473613) (lf 3288473613)) (node (lf 855784546461073558) (lf 15704965174) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853197) (lf 1130507970409906202) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 84668301180954) (lf 3391797) (lf 3391797))) (node (node (lf 10268885128) (lf 123156845821980) (lf 10268885128) (lf 10268885128)) (node (lf 112713432342661) (lf 8043744292016778559552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071984270166999206) (lf 1130534359494672422) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391859) (lf 855775194571587622) (lf 3391859) (lf 3391859))) (node (node (lf 160531180961796) (lf 1035927981396901942) (lf 160531180961796) (lf 160531180961796)) (node (lf 8043708269824413548682) (lf 117661971955796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 138001863344196) (lf 1859763) (lf 1859763)) (node (lf 116559776374868) (lf 130855843250256) (lf 116559776374868) (lf 116559776374868)))) (node (node (node (lf 10268778629) (lf 1117012563684425818) (lf 10268778629) (lf 10268778629)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 134699301928968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 91268860657676) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 112160387055640) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1116998268757737530) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 138001460477984) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 8560145018799807512602) (lf 3375425) (lf 3375425))) (node (node (lf 156132798865434) (lf 1116992771199516700) (lf 156132798865434) (lf 156132798865434)) (node (lf 98531217821735768159698950) (lf 12885934144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 1130531061228175402) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408255) (lf 114360618450986) (lf 3408255) (lf 3408255))) (node (node (lf 11745419427) (lf 13423181896) (lf 11745419427) (lf 11745419427)) (node (lf 990904631520952460) (lf 1053962173934157910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791)) (node (lf 98965375664180) (lf 1044939574134489150) (lf 98965375664180) (lf 98965375664180))))) (node (node (node (node (lf 1597573) (lf 123154631229498) (lf 114355115524166) (lf 1597573)) (node (lf 1044931881714614408) (lf 128658296897638) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712209) (lf 14630764634) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 675614713043927048) (lf 2056411) (lf 2056411))) (node (node (lf 1206980094371930122) (lf 1138814) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3959857203) (lf 105565330604086) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 1130517865075179532) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 693636811892932630) (lf 3391773) (lf 3391773))) (node (node (lf 954862087250788484) (lf 13691453464) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1441187619047604256) (lf 1117015860944044090) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401054597152) (lf 137999715713060) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211601) (lf 122052099637280) (lf 3211601) (lf 3211601))) (node (node (lf 999903581552459926) (lf 981894675969933340) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 8265123239698251857992) (lf 57729796874249) (lf 57729796874249)) (node (lf 909393) (lf 2056262) (lf 909393) (lf 909393)) (node (lf 1008889888743620632) (lf 1071953475720118320) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 2483134469) (lf 1116998268757737479) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 12080070708) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1008921229187940496) (lf 1917054) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 9127378952) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433739) (lf 94568201011224) (lf 1433739) (lf 1433739)) (node (lf 1098981675319574692) (lf 8265105215404137693238) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558297154224275482) (lf 1130514567211335702) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 855766397270605846) (lf 3309863) (lf 3309863))) (node (node (lf 6715326495144419672198) (lf 9150593950447406153752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235326147) (lf 954875284074168384) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 96768163708966) (lf 3539291) (lf 3539291))) (node (node (lf 11208532131) (lf 1916956) (lf 11208532131) (lf 11208532131)) (node (lf 1486230763019452426) (lf 14362968150) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2056437) (lf 1130517868430622782) (lf 2056437) (lf 2056437)) (node (lf 119856096296988) (lf 13556596806) (lf 119856096296988) (lf 119856096296988)))) (node (node (node (lf 319495) (lf 1117009265149542484) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 13691682868) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1103478674856214536) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 8560172030501967134728) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 98966247473176) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 1035927978309894198) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008927827197329612) (lf 1130517866014703642) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3522869) (lf 96767358402586) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 98959939239964) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 963875881829974080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 1130507971483648042) (lf 1908841) (lf 1908841)) (node (lf 3375481) (lf 882796792335859750) (lf 3375481) (lf 3375481))) (node (node (lf 99517413499043) (lf 109962706092090) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478159274122) (lf 119860995244116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007253) (lf 138002265882694) (lf 2007253) (lf 2007253)) (node (lf 123156846174304) (lf 127558247841886) (lf 123156846174304) (lf 123156846174304)))) (node (node (node (lf 13490069641) (lf 15033491552) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 1116991672091082804) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145746) (lf 1103509461182251016) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260687) (lf 104463000387596) (lf 3260687) (lf 3260687))) (node (node (lf 1728659) (lf 83571339903000) (lf 1728659) (lf 1728659)) (node (lf 34638576148511) (lf 109959619084346) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 134704133701664) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522881) (lf 936839987327189024) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 13690683420) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 1116998269160849472) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126029114627145898) (lf 16845766704) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 117656804573195) (lf 8781505956480817807402) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 15503581351) (lf 963886880033259604) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 1053965472469090390) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 1103503968455868496) (lf 16577781943) (lf 16577781943)) (node (lf 112162400985142) (lf 8191291221909447508030) (lf 112162400985142) (lf 112162400985142)))))))
set_option maxRecDepth 524288 in
private def p37530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f487951b38196165a8c8d191194e05fc6545119845602c488c86c48d871db436151b1a33246be01c809aa35b06f42a381f4a3571d7435d51a98d56469e3ae8664a34b10346a151a380ba02c48a7812ea3430394058519f8eea1b9a6f6c5430a8e37b28cec38b1be5466e0658314a333187c30e809507b6326c1f18de0a32f038406e8c52a32b18745bc858516f9464e867860aa32306040c38ccaa31f4344305518d9a8e151c6ef46cd8d9a0272337c76f0cdd462e6db91898b4235fa326c08b00be19328a6d14d0d75461e02f9166a30b023c07580a48c9b06f43269166a30705fc0ba91818162026c8bfc6790eda19b28bec38b1add451604780450149441630e8b2a8d6f10448824657881210346ef46558e2602c432b86828c931adc35f86490caa198438891448ca319448bdc67d016145e62d38d6ca2ef02c433c867d0c921944330870d228b451403751758eba1c328b9c247047945c635f87430e2145be2d38d48a2db017c0308d42a2d707bc8b4c1b70481459e0de81eea2cb11c46c651638826456402f861f220a36248b0c50d08de361c8afc54706720dda882c08f0c3e1874882515d8b0a30928adc05f0c3a07b487d81b71ab209ec120464d8d721934362822aa2b310346c35131867212ec1e14173812205ca875c27f226205f487551378c42189419851319b6e44c413f86250c420cc4186831105820b3c0ce81951afe022c65b85a5226e08446d95157881a37a2898d131224a43fc6ae511181ea03dc8888cd0a2ab01ac0018128a293026414686cd8cde1dbc3665133812a10440675131a26609fc04791311b6e1894310914902fa06740cc819506620c341608209196e35fc8a19136a297452c05851538eba1a228a8c477196d453e344914d8eba19f289bcc6500ba098c06e8cf519aa44dc0a580f7229719fc83d8128a29309fc875c6250c4243aa369c6550da5451e0c3818b198945160038370a28702240458cd0a26709fc04791310c4a0944899913ea2830fac1a2513f811e43ca89ec76d0d0943de05890f70cc144ee14686cb0c921b0c115513988ee04ba89bccb71b5e017420780b0a26b16946bb51338c4a188405b90eaa26318740e38240a25f0c5c160830ca20f441c35b512d830e04a2895c27f05b944a6146908303d9449e3b686b6a24b189430e825504b2024c13d9120a2470964890c1c10481447e30f83e507c637bc6ee8e0900c20ffc19a837b2236385420b85090a1a143c2379060a23b1db4384511b87fe01840c580b10cf219f432486510e3a1c3421284e306dd44663b7867aa22f1a9c0d7511381ee01748895115a1ee1a9a877c5d30b8e019403382dd21dd444e33c867b0cfa192432686510d4e1a6434481af02ce138c0955111832a4392887c04f0149443634587510d79442e094806b22131a14883c76d0cc143fe30e809321fd44161f183daa0ef025483b51038caa1afa880c6bf0162195434041738c3e05ca87fc27b047905be048816ea1fb02440b950fb837a07b20b9c10102e543e614680b10d9643de3b68678a1eb039414686cb0c9219e405883ff1bdd43ce02680a4a1e3102c6f750ef8186031418a50ed816e02e418a50eb86620c42874c5e50c72439e8258608a1cb187c871c09102e5413e2f2904e861f158450b430d861e032418650e18c3a0a0c2cd80cb062142be25584230ace423a372c5df06aa1374236465d8cba1b9230bd0af0dcd072e2ef8616839307240e585daa1bf1184395860d0cb7196c3b4465f8cbe1dca86ec1a30a35436e17385b9097d436609c82dca1af057c0bb50d58e560a7c32d86dd0565434e2f2863aa1a30acc867c7610daf1dc436b46598ec6196437d831a8cbf197c3af860ca19b067418890cb819a142a864c5fb214d431e2dc82b2a18b179430650c3838a00d2860c65f0ded42fe3948460a17b111425f50bb8be218ea85cc1ab063942de37b86e18eea1b8285ac5190e4e1dc43a350b3834e0c7236cc6d9063a196437d50b18ee642be3ba86d4a15b0a7415950ab81020eda854c127058d429e32090a58bba185a3acc7590b75428e35087298eca1ca239bc7370eea1a7234ac65b0d294286392909f8eea1cda84ec6590dc60b1a84dd0950bb5426635090978eca1b6284ac02f006214f2849c27b0471424626b83cf07e1423e304908d8a3210fe3b187650e9110d621a80bb087d422e15d80fd023142262f082ed057d421e07c8118a10b2f342b08bc89cc3398473383851cc5186e31f861a9cc341fc73483891cc1420e35b876d0d9542061778632a0ff0e6c1c18e64a0fb1c3c83dc7510d1541e606080c7006907160e181c50bb541de20b83dea0eb106c067445d81fe1172839c4db07e941c62e485d5090541be320861aa0db17dc30c506b81f2046a834c4db07f1419e2ee861aa0cb104c21e50638c3a2cba830c36f084a1c243b6871c83bf042c0ef8034a0bf09dc2cc4487890e172c240505d8c42188c297505b8a4614843195059882610f405b8508a0a731cc25d8c7c8a0f025419d90528a07141c0658502a0af104c284505580c603bc1d48082a0a70f8420883d6a0a3071c11c442b885610cc067504f8c16413631c904b8ebe41263ba8772a08f17a424e860ca08b17ac3065043889e114401a504185420bd4172503f838e09e4102503d888e12f25e3c423178d) (ReplayFast.packedGroup 6 0x3334160830d16420b0c66b8089086e47843328dbf248600dc01c803b007a325468c8db9014e092c1f292251b7a097c1fe90f700e5490e9148cd701ee04940cf814b01b605f402d86230c3e188403686610eda1a14095846f0a5e140a332c4372452335c07b8089024a067c0a580db02fa032c05e805b0c3e1874921806d0cc21db43238685002a04ac199846f07be140c6de850f0cc9490e05b80bd006e00e401e8c95248e36e2332d22919ae022406d817d00b601b433086650eda1d7432386ab002a06bc19b92491b71478606480bd0c3a06dc0de91e0886f0de49218dbf086e36e41cb8dc2a4870e746e14437a452335c07b80890296036c0be80cb016e016c921812b0d0a1db433686a7249206bc287843707d646bc64a5249816e02f40ba8c95009a491e1f580a6a487370c23a8dbaa47f036c91dc05b00e51a6e30f869b0d321d743b786890d5204ac91cc1af242711bc287850296430c5c66682c1061a34ec17a82fd2452333c05b80bd0c4618844c38175034e322c590804d014e352c29783eb085a34fc1cb8afe999b052c06d922902fa016c3468ccf0112480c342868b0eda1d44330867f199a02c49098d0f246f00ec035521381b602dc05e805b00d600dc01c8c8b0496029469a8247237946de01c923e999b46dc6a7819d1a760c649098d348d1b052c06d922902fa491491b8cd30d1a3334904923919a11a360a580db245205f406580c900b618740dc910b0d1a09b43a18ce70d7e490a91bc17d248a48dc0a580db00b6480c342876d0cc248ec647803900d549160a580db04be442a91dc05b029605f4901868b0ea21af4342876d0cc2036c06580c90c3a48ec885806b04da001401d923d248707c4920c53f0b3548fe0ba8098a47b35ec9048d2ea477052c0be80db24730994885523780b6052c0be923724061a143b686610d161d4435e814b01b605f406580c900b61874885806b04be09941368005007644840f892150a7e166c6bd52378296036c914817d0192442c12f826519a64854668523584ce09746c0523384de35ea918c38106e148be06580c90c3a15342cd5155819202f430e90fb03da45a4676510b80b61a343a186bf03da003c002910a8d1b016c334868d22a948b620790f0a29b45340f94a898c3e2b3417b8a888de71d44379522b99da48246745115816244540d9522982b22762913c407016148966c082c31965488e8a9869aa443418c57a521f83320b62890c61d1a2635640499120a437486c67352098382482290ec70d06dd486e1718d7aa43309c469852178dea1c4a90ac08f0c3a091411e52138c3a0fec8d28d57242309dc2cb517fa2fe02c2907cd5905c63602906c09323d9482e8f78320992705d41258c92a41318740498243047d330e8d481ac98f3330c63c520780b6034c04c806d240b469c338520381ee04a2900c2e3045147fe22384e3097d47f613a8310a3f70bdc18d51f984e209028f6c61d23d947de3bb86e98ee21ba28fac05b01b606040d6812923e7454c35546778dea19da8f8c6c90e8619d2887c5e509ce42ba125c08f01d2092c88751ef8ec61bea8f6c1c704f20902682ccc50c6a3322661ccc3195205446264cc3829e05346294c79998634140a58c78a3d7111425490de8cb7196c395443f887e146a8f3c5e50c1544de3bb87398ee21ce23b1c7650ec51cbe397874d0ef51c9e3b88726a1830a7c15949d993b244dc66a90c11b3147861208d5ea18305cc3128621218247848f2c32d23b547862e985c705b543062e985c705b6418e18b861d2182478483151db8c3a430457a51cd80be187487d81ed22d2334289bc9d90c3a472c8c59137238f46cc1885137a26e27662e985c70c3a27648e591db19aa05cc8e6819506220b7414982010b26471c50f51db8c3a30fa4ecd1db0c3a276466b91e505ee30fa8f2d1db13b2335c8f2829321820a3c2e985c723ce47a610082d8a3cf18742c9919519cd479630e8a18a183187486082f506022df2860c61d15c20bdc55146e78636430437351e3852628624ecc17323b6174c2e3861d05b6478c1498a2523ca27628f1c5d30b8e0b6c8ed861d23c62a8c5be91e5860236628f1c5d30b8e0b6c8ed861d1b320bdc17a8ae0a3b7174c2e3861d20c6279c149828f15ea478c66a817305b6476a8f1c311032a33528f0c2fd1521477e10382d8a3bb433c15851db95220bf46cc51d9845e1b1c3ae86bb23af459c8eac53f0b21474e2f784eb0c75474614f82b0a39f36f42048dcca39b472c0ca831482e7064c0b951cb8506472613a918aa38f16146db51c585420c0417351c18c3a0a0c3bac4150b2d1dce3ba877321a5414e8298c4ea2731874870c41b0b2d1c6e14386250c421c6c198830c8e3743fc870828723160a0c87785d30b8e0b0416e819906220c5c0b99143237a45b489c80d10156035c07291c12386106420a841b1a92337c7008df11bc243ec19c84bb0d7e1d0c38d83bca38718742cb51c1991a35b404791bf882a033a8dec25d04be34c289cc173227146ee8b68d311ace07cc0f68545037235dc10b8d10a2730a34367875d0d7645b48a1861d227207cc8dcc53f0b2544e68b6861d199e165c1fd841b21f2062c6a750e1850e462c312862106624382888c05d1ae6359c888818f22714386186820121c146de2058d42a36b039c8a250f3816e)) (q (ReplayFast.packedGroup 6 0x16c34d5265886e4834676922919a205f402d8c8d02ea498c6b9869b833632bc0a592030d360bd40d652638c3e18d425d89b2a467099c9194cd9a4aa2c849148437241a450c0be80cb017a016c30f861d07b60f8435b8cd91af6358c1379261a4be02c266cd255245210dc906914302fa016c13380b124be336464b8039230633e292fc6790eda198402d925d807a496e1c0806ea4ab2c842068db6a49f052c34d522f87be35aa6c9d1a70e41334e21b922902fa032c064805b0c3a493c66992551b0206640ce90eb19e232cc6c7859b245e052c07b853f1b26361c1c6840b08ee04ac83e8374a4ab493c06580c90c3a49548ac85971b2949660ba897ca4ab10dc906924f1ab2099c9148cd305c6450c0be805b24a9495e13382e3045f004c117524f8196032430e8597249d45de02d9176a49f493c686805b245210dc92790eb241a455467b914313b233b40be82e3045a1b143b7867b21ee02c292ac0b10cf61dbc362822ca4a711dc8d15251886e48346af9229228606ec115524f886e032c064861d0b2e43ac92783191b31493e21b80cb0c3a03242cb90eb0c421894196920d22aa48a4928924f24362bd2927d229086e48348a1817d00b6493a928d229086e48348a1817d00b63734927d0f90b1318742c48b7ca49b052c8fa524b8296480a32bc6571bde10146fd52499b8a066c65c522b8cf202c28d8c6b71b79455e18c82e313b9455691a82611abd10de06580c90c3a165c21b5113837a4402885c2e31625324e2058dba886f10dc0cc8c9321e343c4136826f1a7543c66ab826b1b99324e8d884370332442c914817d019202f402d861d1926355c6738d0d1b9a38548788089016219e43b68661222635ec12081c11a5e19940a88e0ea22748a4673808902fa016c87880b10cf61dbc3629112992746c421b8199221648a46498d4f1b8a338c8aa8d7305c6455c8aa8d73037a48a4671808902fa489602d91e1816246de33d876f0d8a08ba8aad22919c602240be80cb019202f402d861f0c3a090401981b707be37dc20491010a8e37a2649d1b1086e06640be805b0c4a187c310840f22aa0cb48db9225011202c433e875d0e1a49246498ceb1a76351c69a86352455324e64986210c4a066419680c9017a187c30e81b70372478412091210c6a33b46b5922b863212ec5b34c93881e05f402d8089016219f43ae86bb0c4218940cc832d220207b42a382c11b7618d49158c9319fa12ec346522b8c6a324c18c922b0d19324e044840f0c3e2d9c649922b89763622912c6210c4a10dc0cc832d081e48a40be80c9017a18746678cd71996334c66886350632090442181b7192546de3108625086e06648aa832d081e48a40be808b244a333c66b8ccb19a606f418c8c92a2ab276420791b1086e06640be80c9018602f402d861d011202c433c867d0cfe1db43ae87510cc21c3435d8741244a49248db8ceb19ee33f4676922b0c6a12ec120866509e600bc8aa814908de0b040a151b7881e46c40be805b011202c433e875d0e1a4894924867f0ea21d0433c876d0cc219b421b81990192493431a924b097635ac90a91b71939493604480c91abe48548db8c94a49746c40be84f10a2635bc064861f242a48244d981a302ea199464452498196032405e805b0c3e18741ef803306660cec1208d631a6248c46b35225881e46c40be805b011202c433d876f0d8a10dc0cc9224a487151c8b352318a8e48c291bc3870849489604491e51a76478411551e58c3a18d41718b2ea32b187c30e919519ed46c621b8199221648a4064861f0c3a036c06e80d301be332c67b8d0919e2321c68092150d6e33b48caccfd05c612ec58c5101a20207ba21bc437196d442e21b819b033a32e42e985c705c2418c21b819b195a46540ce8cb904d6032c064805b0c3a442c0f7853f0b3633242a38cbca32b032405e861d036e06f41208caea21710dc0cd819d1972174c2e382e10c4a18848f2819b086e48a46538089195a067465c826b0d7e1d0c35d875d0d8e19d48858caf222706f4900510ba452066c65380891952036c0649215236e321287bc40d19f5345e1718a90999b03242cb4c9384da016c06e80b10cfa1d7435d81ef0a7e4652590c0cb0192470a21bc43719e92a260ce8cf68eaf1dc43ab85ba8d1b187c54482f505fa2c6a342c61f153a2d9c1808aec886f2c8421b8d390c421a34160830d0c4a0cc40ce814b01b648a40be805b19aa36bc07b8c931a2e1994330876d0d0a04ac2398daa992748a466a80890296036c0be80cb00b648246498d5d035a444c13286ad01621d442008407081619cc8d88da28ccb016c91b44379642052c06d922902fa016c3328ccd248a43dc66b8d8101ee480c8fa868502ea1db421b8c950cc201b4125803b1a3143de0be8665199a052c06d826b2215333633292291642052c06d817d0192016c6678d3b240633343448c8b0eba1bc487990f71a62099c8d7c2e30609199659086651a7143de02d9215048e34d4687826100760a3403591a70d9d33369148ccf01122c840a580db02fa05d40d686ad0ea219cc8d7469b81ee022434d81648ccb48a41618cd70112478406d812502fa02dc05e805b086e19946df9243006e00e401d803d192a34646dc80a704960f949128dbd04be0ff487c4b218296036c092922902fa02dc05e805b062e) (q (ReplayFast.packedGroup 6 0x37c200924f2226350a88dc05b0c3a37c46a380df080206f48ea9100992712ec0c580890c3e1874649911b012a106401383dea30311bc0a48140a23712ec0c58089192649bc9248d66992737c420092471bbd00866d7815f02c2022402d80212236107c93a825b050644c464980d30072460293bc415238548be01380cea237008404486230c3e1874917809508320f6c1ef833306760fe404b927504b60a0c898911b1b7549ae20c91c2a45f12ec6d140218976187c30e82e324d600940108027018a031c120922ea4eb187425d8da324e710642cb52718506165a935c4bb05c649ac6b38ddf24df024c30e827d048200cc30f841907bd49b629f9100a4d70b8c0b092498816022402d861d2492107c20a925b19da44bc06d80392306499612d8596a4b7105492ac61d24a309f42cb5249881612ec044815b0c46187c30e9247012a10641ed83df00660ccc19d83f9012e4924927912f04fa0902927c0892237037c1c3911aa493187412d8261019e09040748d58a48f016c30e8cfd1ad637c406d809323da09f412083871a8e07041358d23192f02c401d8c96a473385423b8cc8a46f328c35b8e00a363329435b8e08a26337146df8c95097646c2897cd73191a35b425d86b71ad5056e0ad8dcd81b633d2688c635184933a6171816899a737bc67d8657080605d48cc4cbba41a3572590cdbb1513187c30e869b85c62c62341c68301611a2e058867b0ede1b14171822c8c9f331425d8cbe886f1d743274163a46637320adcd9f13b2187c30e815b1632056c898869b02fa016c0b18437033a2a249278cb8886f44c492a8b21245210dc906914302fa016c6db8cbb016209a434580f7195d32ee65d8163a2624954590815d19a606743458ce882b7056c898869b24aa2c849148437241a450c0be805b02c644bc05892370c3e171c30e85d1091234446db512fa26248a421b920d228605f433d876f0d32059c07b8cb682c7056c898869b24aa2c849148437241a450c0be805b02c644bc058868b246f06746e6cd5f04d23732345c437241a05f406580bd00b6187c30e8db704d233b46578d7308ee12ec8ca8d6b0d160f7c3a8833306761c3c1b783811ac544be34d817d0c3e19e433e876d0eba1a9c3448cbb09c206745449249029648e48ca4cbb8cfa1d7434486790eda1a9c898922902fa016c0cf8cf51976052c0d6912f240532ee89880cb017a187c30e8cc5097632fc1ef925f067632ea898c69b24aa2c849148437241a450c0be805b024a06649248d5f1b9a09a4058867b0ede1c6491b91311b7948de9148437241a450c92a817d00b61a6c5908dcd1abe09a405880cb017a187c30e8db387be497c19d8db882b7057c0ad8cd3033a2c846698db7033210dc906861f0b8e18742e8848919d234461348caf1ae6341623b8bf699d3334c0cc843724aa48a4906914302fa016c058867d0eba1a2467a8cb7232a11dc6d74cd38d3649545908cd3245210dc906914302fa016c6af8dcd19ee09a40ba80b1192a19ec125876f1a321b14928469b8d36276266cd1430c3e336458d816901ee341266cd21b05c632bc6b9863508ee13ca655c0b1192f19e43b6866100dd1a6e34d8c97245210dc906914324aa05f402d8b21246602c433d876f0d8a1a641718ce902c91a6e64b8cd9245210dc906914324aa05f402d8b21246602c433e875d0d1219e43b6871d0d4e35b467683870d3635cc28a8424992f325c9148437241a450c92a817d00b62c8491980b10cf61dbc3628699195633e6171816919d3003c1144cab99b248a421b920d228649540be805b164248cc05886790eda1c743308cd31ada33b41c38175191a092c688803b084a068c0364c97a45210dc906914324aa05f402d8b21246602c433d876f0d8a334c0af8db3192e001401d82291a21325e66c86210c46325c295819b0a1e10dc906922922862c84919925502fa016c058867b0ede1b140af8cd31b6619e43b6871d195633a491b8d0099d348a421b920d228649540be805b164248cc058867d0eba1a2433c876d0d4e052c90181b30582418a64bc437241a48a48a18b21246649540be805b016219ec3b786c502be334c33e875d1b660574344861f192e066c281846f245210dc906914302fa32ac8ca8ce8995732bc67c8caaa32b016c0a5812a99d333b46748cf9837608a264bccd3164249549148437241a450c0be805b246602c40af8db302ba19ec3b786c50c960bcc06580c3017a188c2df861f0c3a17440cf8cf902ea03e464b9195248e11b41a983df006a06dc00a8339045235aa923c0f90c4a16fc2e982bf0241465606580b7017a187c30e83db014e327425d8ca2992f10dc9068b2124664954914914302fa01540269261192d33e621b920d164248cc17992552452450c0be80cb017a187c30e8ced1a1249848ca8cf906760f7a6d9c207086d33669148437241a450c92a817d00b62c8491980b10cfa1d7434486790eda1a9c66c8db31af635ac93286790eda19846698437241a016c1258d11009a00ec923925b1ac536ce59089d9245210dc906914324aa05f402d9233016219ec3b786c505c608a45909229086e48348a1925502fa016c91980b10cf21db43308cd3000a36cc1c6806ea4d30e346d9c20f1b65498602d9260a4cf11dc65f5247816e02f4923469ba45210dc9068cd102fa) (ReplayFast.packedGroup 6 0x49d464d415d8112016c058867b0ede192c33c876d0cda322401d8d231a8e322c19c815c9a47016c2c54c898cf61dbc32586790eda19b4044805b1a46322419c803902bb057404c524984de02240c4805b016219f43ae870d1ad634c46b3815b00b6187c19c854706ee374c2378d6d22e7104c2864d2f804245ac6fd86571af6024c8f682f321e20624044805b016219e433e876d0eba19843868def067234bc707c38b1c1d34be049815b00b6187c30e836f00de11bc01c803b0a1a329469780cd22e548de33e875d0d7619e43b686611af6024c8f68d5705e643c40ad805b0c3a48f413881b90cca09040f68149004a00bc16082c3027e33228b5c61d083645ac918c2810b2d45ae6ec921122d6489690a8ddf1ace0ff492d8de0a42b10141ff8d6b24b637c2908c26104d634d28b5c41b0312022402d861d016219f43ae870d0d7648446b3916b04fa49028b5c05b0c3a350c6b3809304fa45aa908c61f02b6106c286846f00b618748f2833906ee0dbc29f838b0b3609f46b751e59ad6496c9234dd98836209630e92108b17151c880422f8b1602240c482e3045d162e06980df246d08be70a82691bd2103402d80b10cf21db4336822f1b1e169c70086b70b1508be6ec8e151bd21034134805b016219e43b686610cfa1d7438686bb104a19ec3b786c502b609cc9178e01045e444c2a0820f1c2508be134822e904b38541348de9081a056c02d85cf0b8e353c2ae81bd0a8e07d4412837106ea0b04161800708de331403691c9829205126ecc61f1bd20e041c38dd90a0e3802898c541165531162ae8b0f8a8e2caa3a9c271242900860108dae8b1749d4651415d82ba0052010c02102b64794587858b188a472406d80d301be44c413f875321d5472658780210b1631146db8269245a062c044805b016219e43b6866d239243ac6c085a724ea44c28e4c02123ca162c6db815b04e648bc2cf8da69c0b15046dcc20f1c09162e58791e50042162c6228db901ba034c06f913104ea49226dcc02123ca2c3c2c58c45012a187c30e80cd07be0cec199825b245a062c044805b016219f43ae870d239200846db805b1b7634ec9188db8988b0b8c30e924d1b6d162e8f2815b0b16036c06e80df24921d4e9178d008b1700848c58021245a02240c58b0f244a36dc134805b016219f43ae86bb0cf21db438e861d23ca056c9178753188a2cbc044818b04d2016c058815f0b1634e2622cc451b3d1d4e93c8de08b1719e43b686a702b6162c92f851519f5162e34087430ea609a42a3858aa45f025430f861d245d49e6134815b00b635246df81bd0a8e0c5416081f4a4bf36ec1888317036233ea912c0210c3a4794587818b01120b8c912924d8c6a2cba912d22501a6037c8d852259aae06f4133922d244948be20880f1245e0f7a622c38709ce1092587c61d02b6171c2e88c4524be48346b38d5f04fe0c5418882c1059e0c5c657848919da03dc23b924d02be2c3a92fc0211b6e171c2e7855d1393272488fc61d0b0a44144e2c15f138931168f28095004248b40c5808900b6187c30e911f019a096c1ef833b188a48341398d671ac6356401e838101ba32aa622d1e5223e033412d8c4504e2497c06e80df2493492435b8d8aa4bf008430e861f23ca02541ef833b245a062c044805b016219e43b6866124ba18d44e4c61d1391497602d8def24ba3772622c021188a35ea88fd1e5004248b40c5808900b6187c93c911f241a359c91980b124fe141c92f8d62a4ff48346b6922d0112062c02d923301621a043a187531af618d42c585411aee083c93ec5a71ab149e604a815b0c3a034406e80d301be44bc1208025019e10446c59215193d447e01082f321e218748f2922d0316022402d80b10cf21db4336911f0c6a27264e4815f165d49d601c809c939318744e451778a8e45da622c6350042171c30e85cf0aba359c69885471889447e04a808902b6187c30e8d7b048200cc0e083dd1a5e447c01d809d1949479625d927524fa12ec93c8d6b0042479293cc02124ea12ec1388d890b4237ea93ac021097637ec93a8d6b04d248b40c5808900b649e405880db19f949e601084bb1bf649d46b582690316056c02d867d0eba1a2435d91e51b7a0c54160924f24f2351a93dcdfb0b9e171c93d5275804212ec6fd922d0316022493a80dd01a6362490a8c9ca4fb472c6de527b8aba46345965279859e193c9258cfca4030224900527580b6187404991ed0482351c0db826d231a4402927c05b21f547968f28dfaa3b308a4037911ba34e1b1a6e9c3fd00b60ce46e9511380b6374e1c38370804300846d74c93a1f646e4324465180b618748f682411a9e07041358c971a510086649841f24ea09f4140827704b6033405f84bb03160084044861f0c3a446c1ed86b707c20f7c19991132492016c30e85910a7e19446e98d428ca3016c205865123b1492606e80d3191d476602d870d0d760dc41c091671a7d444e0c5808900b644bc6b38d6301a600e42059112a23709f4140825b019a016c6b58d471ba706f430e91d8992749d4141825b019a02fc25d861f0c3a324c6dd8dbd1b7e0f7c199924e992749d4140827704b6033405f84bb0316022430f861d1926446c1ef8333067647546e95113870232aa6e9c18b0112444c6c58de11ba60374205838122ed444e0c5808900b6)))) (q (q (ReplayFast.packedGroup 6 0x44e48754c7992aa187c010815b2332142403482731b860c54167905d01e231e40ab8db90f1a057c3c14955a29e46246e189550c3e00840ad91990a1a174c2e38e0504ea03c418a90ef05ba033c09c808f19f6379464d815102ea1e0a8a7d1991b6e2c146e14e058c3e41742844dc392aa02ac6dd4c9f8162453c0954b058c3a49c24aacc9f23164664055861d1b86466464f8b052392381420280210c3e056c28480ab0c4a18748e180bf050609f46df8dbd0d6e0f6c64a825519ee10b40ba8954a39318749324e05a33202ac30e8e051b870e2c9388dc29c0b008430f815b23321434237808900b6381405886790cfa1db43ae86610e1a47241b74e05815605fc8e1828319ed2c1664f919901562c1492692311b6d2c161c383ff193e187c010815b23321424287850d08de02ac044805b20c236dc5828e0502c24a040584e058b8e173c2ae8e04a0c30e1c1ff805b2386096c141827d1abe34ec0de906106de0ccc19c928b1b79418630e87110e861afc8ea81ee993f187c010815b2332142428680ab0112016c2e385d1193e4a1413992491b6e195c92c8269232202c493490611b7946460ac817f232233dc946c2cf062949a619c846f00b619f43ae870d24d20dba92cd20d0c3e14342e385d11abe418618a82cf0909327e8cc88251b6e1034044815b20c2496402d8021220a1c343ae867d016205840bf8c9ea20b103430f815b0a1a11bc02d910506660ce4945918d233a0dd2945c61f0c3a4a2604a83dea4b3096c134826d21e234c46a4809301e247e687780cea20b103430f815b0a1a11bc02d836f06ee0e2c2a38d4aa0c346644128db7081a187c010815b0a12143c044805b070e418494091050a8e47e413480b102fe33aa882c05b2332008430f815b0a12143c4128db7070e4a0420685c70b9e15740449259220947e630f861d231a151c04a83df1a6200cc8fc5281881a4a0433c5061870e46644128db7081a187c010815b0a12143c286846f00b60ce483052818eda49f638e8424a4b30584058826d1a7146c630e91b0a333008420991991b4d48c687591d98b4e36028d8d1050b0a2cba8ccc0210836167c6db4e05a20a151c2d38d34960b098c1368d3482bb188c04b83f50c3a2c12055c15d01b602ac67d4a9185862a42622c4131bc102ae0ae80db01a6321c04780dd19e2311417180d102b602ac64f8db980ce09cc06740ab8042105c0554c9f8b9e171c30e88250aba34345878cea8d171a2c7044c4599da1d4c64349519af61d4c65240ab82ba037c06980dd0156008402d8413083634bc6f88d8b193e0ce43a98d6d05c61a2c116876f0e162544702837092a3037406f8d8b071a36e2345c5cf0b8e18746228d4882bb00840ad861f02ba099c1719281082e142434591b112a24a1493e511f8c3a100c9188dee92a3025430f861d0042105c1ef833b1ba2089c04486251a86447c41291d92332025c12a8cfb02ea25428ecc1bd007a016c1c991d8a23f105c2e785c71bde1574669911f130d46c6345802125020574171840d07fe46c44efc0950c3e187420b83df0676056c28483db05c6089c31288251b4e1adc21682551bae277a8d8c0950c3e1874010841707be0cec0ad850907b637748d88e09070210b492c8d0ca50f0e4c2125285812a187c30e83df0676009c1ed8273245e033c0749068a50737941ce84249baf0e2c1c08dd6a50300840ae868b24ee0b8c1fd927d104a195a93ec2f30c4a188430e8d8719f60cb493cc31915e949de30f815b07f61424287818900b610141ff8657233a37c493b8cfd1be609dc0a88d89063249b6039926ba35206ca926c61d2461492613991c2a467164402d926ca427016c8e4c00700dd1a2e0ae82670112062402d868aa2d719ec3b7822d8d8a0b8c1338089045934be209841b1c111b3602d861f070e0dbc909842482bb062401080890c3e18740ae8095082e0f7c019833b1a5e35dc937824104e245ac6f78d871ba2100c01e91990d9a47228b5c40d07fe37748d8925d007a481404e4d77812a187c30e841707be0cec0ad850907b60bcc31286211ace358c20683ff070235ec6b686b724d610b4646827719da0cb40ba8d591a7f0c644c44d2f8c3e056c20b850d08de025430e83df06760ccc01982f300b634bc8f6926f048243c413880b10cf219f43b6875d0cc21c3492e924d00b60dbc1bb83810a8e34fa697c61f082e025430e83df0666016c6b38d770e1a1d7433e80b104b649ac919415d804245ac32b8d2f04de0624010808900b602c433e875d0e1a05749068d6b1ace322690683391aee104c644917da4fa35b26bbc15b00b6187c286846f22fa0dba644d20d082635b46e98541041e35da0aecd2f04de0624010924902ba32240c4808904de016c058924d8cf21db43658d87239309bc146831919f53226049826f0112062402d80b10cfa1d7435d870d0cf21db4330815b0c3a32246a3918d03de07cc0db8013000a0b04161824106ee01ac65f80c508de4722644c08900b602c433e875d0e1a056c30f83391912497c066850d08de49341b7525f812619e43b6866100b6187412081c11a1e00ec037924d8716352a644c3390126016c058867d0eba1c340ad861f0c3a151c1bb846f0a1a033412081b722010576049808900b602c430e827124121d4c12081b702ba19e43b6866d0112) (ReplayFast.packedGroup 6 0xdb49068dd102c6022402d80b10cf61dbc34c86790eda198420e838700423774171905d82d2000c0374ddda41a35cc20b8c898cfa1d74386920d246e32246b5441d9ba23664044805b016219ec3b786990cf21db4330841f09c210741c380c10042187c30e905d05c62c6c9308afb02d218d46ee80f500060cec03683dd029201541aa811aa0bb107c93f836c9ba30db490680210c3e187420d8e051ba236ec707c69b1acd38160c4818b1b893746044805b1ba202c46f282671b31379665d836c9ba310641b682730c3a347e8dc83c18cfa1d74386867b0ede1a646e99113015636f21b6c15b06da0f041fd8d1f104a09d46db840d1bc248bc32b4d1f87f6107c1ff8e0523310f061b680210782347c13a815b21de187c30e8da71b8703c443a80ce9a3f0f040ad841f1c0a347a691c5971b6d0f061e08d9e9a3f33d420f86230c4214ac6d780210c3e187428a8c1287830f040bf8cf487830f046db8d3902b60db413a83150582022402d826d0a8e25521e0c4150782369a4aad14d01610f061e08d9e8e27099487d43c186da106413a83c11b460ce46e98021011225521b6c71300420db4412887990f236ea58bc61f0c3a21d243ccdb724ca34ea1b6c36d0e2636fc69d80210c3e173c2e3861d082a41746dd471386da008438983fb10f2209458b8cd38c3e0fec0ad85090042187432b8de1012a0f6c283842d1ba2334c6f28397133d2c5e30f83fb02b6142401081590c3a103432b8e09012a0f6c9178507085a09c46eb921b15f521e643c922d1c2a103489c487987f62092389c71306da21e40c4808900b6056c41290f1016219f43ae870d162e441433c876d0d4e198430f85090a1e33ec6f28151035e19940ba8d1f0496326a58bc61f02b61434237805b1bde383c69148798042187c2e785c70c3a104c20d8d2f188a370c6a4471386da00840ad861f0e26209458b8d4f1a92355c31a80f1163621e443e80cf05c6486258bc1890112016c389882521e22c5c0584dfd82ea498a58bc0210c3e173c2e3861d0aba44e46a591768e2737f4878914f0312022402d80b10cfe1d443a080210b9e171c2ae8b171a9e355c279c71309e52c5e0c4808900b602c433e875d0d76033406080210c3e187492b8547162e308c17183010c6a35cc8b481f4a4af0624044805b016245de010861f0c3a1a6c91b4dfd819a06241b6808900b6106420a8df11a92378419c826b016219f43ae870d07820dc41c58dfc878318748dc436da2ee0f0469d836d0042495c4128db71b76499630f85cf0b8e18746e152578042022420d84171b7636dc6de8547067225546e952318e16484e3b7871887830f048bbc3fb07fe100c4128dee87830db41e0882521e245da8fcc09304e2033a8bbc61f02b6143423788250112062402d80b10cfa1d7438686510cf21db438e85090a1e4a0a366c09507b5194602d83871a450f060c4836d0112016c20d841721e202c433c867d0eda1d7438e870d0782350c6a383390d990f06044818900b602c433d876f0e32105c0108651070e0f046ef46518112062402d80b10cf61dbc38c86790eda19842e3841b0b9e157420b80c7004219446ef921307791946044818900b602c433e875d0e1a19ec3b786990cf21db4330802102b6187c32882e302d22c5c07a8011000603dc2a3836f00da460466446518112062402d80b122ee48da1b6c36d0ca236ea8ccc4011bd11946328836d0042209489c518980b602c433c876d0cc201bc00291008ca30db46dd836d0042016c328914e89e718d4279514f804244e630f861d1bd234446f7465183120fec04484191bbe350c13580b10cf219ec3b6876f0cda1b1438c83bd000e495c6b38753013a326a1b6c0210c3e173c2e3861d0ca220942ae836d221734ec6a58db686db194441290f107fe022402d818906da02c21efcd310ea6322a1b6c05b07fe0e1c412867d0eba1c34691867b0ede1c6434c86790eda19840c485c70b9e1574010861f0c3a30441b6809507be0ccc8ae911286db107c31086230a560e1c1ff802101120db488983c32319304620f86210c4614ac010861f1c2a343491b851522150db6010808900b6187c003801106720db4036816719fa068c6084d2386de0dd41998339251646346fd46518042187c2e785c70c3a194469d8d2320bb36dc6e1c55d1a97151c6104d23819a0ffc01080890c3a10646de833912aa31e68dc8dd292ab1c2c3b78719077919de64a87531abd19461c383ff0112016c0c4867721e202c44aa846f18f2194266cc50f084931e6063815b0ba6171c07c82d9028d1946044818900b602c433f87510e8219ec3b78699019a030401081590c3a336491c8651048211dc0db8d231959255633e875d0e1a19ec3b786990cf21db438e866103120e1c1ff80210112016c1b78375000e0044036816902ce0b8c21292370346151c675467783120ffc044805b0cee2554058826b1a9e1c4e2388d4a8cef10640c4838707fe022402d8c790162099c13591e51a620ce43a9836f19161c4c33b927498f3016c33d867d0ede1d7434c870d01560dba4aac419019a0ffc30e867b0cfa1dbc3ae86990e1a02ac8dc911281570624010808900220ce40b482e323c900860ad80210156255406880db01ba034c06f8cf719e2321c13a808f1a02104c8fc49558042255463c8dc304fe)) (q (ReplayFast.packedGroup 6 0x49c4056924d02b6187c1e081891c0a14342379060878302b41c381630112056c02d861d078248d405886790cf619f43b6876f0eba198434c870d0d761a3c1718d3b231243ec03780730a7e0b0400381490b360dbc062846f024e051465c41698112016c0b19235016219f43ae870d0cf61dbc34c86790eda1984113802102b6187c907881b02d203d4008800301ee0dbc036918119650f060b1841d0782484412f8d3a878302b41c3808900b61874058870924de09f492083c08e13022430e8d3123aa462220ec1631b0235649378c12815b00840b180ad241a107487586898d12169c6db468f8042022402d905c8d13187c30e84f1a41e2c6220ec0ad019a056c20d841d1c0a4a348a3441d8832106c056920d019a0e1c0b1802102b6016c30f85c70c3a174420e831505820b3c24484f10d1209743478bf68d130e1c044805b016219f43ae870d0d12453c6d7870924cd1a3e6c78477196513c66b98d6b195e0ce488884770d1e485c1b7441d883203340b1808900b6187458b8419015a483406681630112016c30e8d5f1ab2098427840ad82c602b48c5436da2fa35ea056c0cd070e058c0ad805b0c3a106c1b680ad031638146a78d8f06220c5418b82c1083a324c6b9441d819a030430e8241036e44a21b6c41b02c6022420e836d1a9e363c12f8c1086db058c1b68227188a46f41328d34988b0db40ad80cd083a0c5416084190112016c058867d0eba1aec384924f1a8d1c26044805b016219f43ae870d1c1d0db6066841d083203041c381630112016c30e836d048207046088c4504be351c687803b00de19843b6870918f13116066816300b636248908339007601bc330876d0e1245941b74c11819a056c188831700b602c433e875d0d7643e40ad80cd062a0b04060915b1a690db630e8d591a62097c1b6441d88320334060838702c6022402d861d1822107412081c1182634ec6c08d1904be325a609c41f02c60084044805b2422304c9234c11883203340b1808900b6187458bd23509e3347c058441d819a058c044861d1ab2357c698826106db46e48c441638042056c30f861d06da019c139816307f610748e1922d1b6e10246e1861f1c0237c49428508883b0fec30f83ff07fa466428492851bbd058e1b6827302b613c420e836d04e6483403380210112056c02d861f0c3a058c58b8311062a0c5c16082cf1822470c6db8c8904d202c433e875d0d12370c6224c8982b635b46768caf01e2052c07b80cf23ea023c0ba8c8c9823022402d8d67182209a4058867d0eba1a246f24c4580b634049258cc0962f058c20e836d04e64834033802102b631146748dbf01e22c5c0674c45988a359c6088dbb19122c6e30f82e30c6a2c6a608cdef045f10546f0416386da09cc010808902b6187c0b182f3062a0b04167822f104a36dc68280f7182236bc286925908de09a48d1422f82c60db40ad8273062a0b3c20e920d0042022402d822f1b6e34146088daf0826105c6b68df104d2304a608c5c70ba213842448c109a0b058c1b6815b04e60c54167841d241a0084044805b198232bc9178269197e304e05890ef242619ea608c61f0c3a3412117c61f0b8e18742e8841b082a348c2448d051981058e20e836d04e64834010808902b6016c30f8c132386058c058867b0ede1c646d98d11182208bc284928521de4672688c08900b60db49068273083a304c8e181630162019c010815b0c3e34441718b1b103a18d406780f11c11304e20e836d241a022402d8c131a46058c0588ddd1b7e104c6e24ddd8cf61dbc38c841d1a460db49068021011208bc209841721de37c2691c41b082a3802609c41d06da09cc90680210112056c02d8c1302c602c433d876f0e32348c6d9cdbf245e44e2691c08900b602c4010861f0c3a1a6c688c0210c3e187468892369827187c30e84151b7e1a6c6b6441d86da09cc0ad841d09e306248c8441d89e20db40ad8273062a0b3c160841d241a18746098d2289e30db42788dbb19d348346ee4c898c3e187434d8d7289e310741b6920d004202240ad805b0c3e0e1c278915102c602c433d876f0e3230446e290ef0a124a146de4c118cfa1d74386867b0ede1c6434c836d241a0084044815b00b6187c117850d0a1211bc942836f19120044674422f804202246b9822f21de37da278c41d06da4834010808900b6187c30e916902c602c433d876f0e3213c48778dbd012a36ca278c67f0ea21d04270836d241a008430f8c110c6a2c6c27882e30a2a33b28b4c41d22a349241b6514d869e0eca20ec41d1b3d379665e924b19f5304e044805b1aba09a4058867d0eba1a2465b9203029633d220ec41d06da056c1398315059e0b04188831705e64644010808900b6187c1c38c131b6e45346d784171bca09a405886790cf619f43b6876f0eba1a9c38c870d0d12453c23785030a1e43bc67e8cbf029606ca8a7c36f00220ce40978cbea29b00842e385d109c212248a8861f0c3a2fda609c41b1b5e174420e836d02b609cc18a82cf0b8e106c244841f0c42188c29580210c3e18746128c1309d62fda585c61f16362c4c2758b0a9c1f187463c441d883a36ec1b6920d083a3776010861f0c3a383a20ec41d1ba306246cc441d86da48346e881630042022402d80b1083a19ec3b787191bba371420b91399b7a43be19c83bc9bbb) (q (ReplayFast.packedGroup 6 0x2ac0b1861d02c2024c13882410ea6089c6ec92250d7e193c6a38cbf1bbe37c464e8df704d60b0c07b847701b2468a327cdd90b8e174c170916d01121d4c0b1861d012609c412081b7047a482432780f70d9612ec384c29307811b2e7008de91a52328c362c339007e036404e8015086f10dc338464f8c460fd430f864f16022f0c1808ab08d7f00bc01285d30b8e174416c847f028d1ade0108c5b18ea315c625826b007e03640b9d17f013905862e785c70c3a05cc05589d9031234ec6db855d1b7621e42a38161165502ae35b8cd71bb202aa35bcdd91c091a6e25d864f0586353a34cc96b05fa25ea347c61d058632f45878cc88d1b008430e8c5b15223132201c5cf0b8e18746b3855d08062b72278c127196d05ce6ae817309e22762342ce150c461884342468b8522033a278c5c70b9e1574278861d0d160b8c2e385cf0aba187410c868d165637b46a185411aa51a362e385cf0aba18746ab8def1c32151459546858a561a14704468b9a7636ec6db854710f2271459546898d163782342c61f05c62c6c58985151a1913c601085cf0b8e187462d8c6919060b8c2ae8b0f18dd10862ac859282e7058c0b984f119be332c0718421104913c641281631aba05cc20d842109e21a243428d0901c6348a344cdf101c633f2342c2e309e71884311852b0b8e174425d847f161513c66df80e319ed05ce0b9826704ca34ea0b9c1731abd10868b6841b07f6058c8a180b1084213c42798cd507f645b4058867d0eba1aec20d80210d0a31a469d8dbb0432459c2a28dc88d0b0b041e08da30ca312ec6d744f387f645b4058867d0eba1aec060827709e6473466744f387f645b4058867d0eba1aec20d85d30b8e0b6487d8d3b1a8e353c25d83c089e31884312832a884319fc3a8874107f635ac6688d671ada35cc67684bb0a2a13bc2388d6e804300844ec44039af6151c698426f8c6a0b0c56f417384d634c20b4d11d0cc1058e20a8824815706340c88cc502e6338a039c05b011a19546e940219b9a058c8c5802101560fec58240218042187c30e81690d3601ca0adc31915d901ce055815b245a01cc6db826f1b89056e055815b050218741fd859682b7056c6dd802102c60f6e312862107b60ca41e043db8ba6171c16c415b880605a405583fb0042056c30f861d080a102c2108dc51b7a142467b80950d6e141c1ed842d192a375c0ba899e884302ac205840500e6058c01082e30842277c93b4421844e189430f8df70d6e09544f1440382d201cc6df8de1015601cc202840b1be2277c70043c18d1a1a120b4c0ab00e605a49168db7081a334c6f443bd86321a12137c40d19a508be8ac8d9482d302ac0568d5f1ace102c90a8d771ae502b61fd92548157058c8c5861d01560a0c039815b062a05a4056825d04de1dd416080891a920b3c9268cc1045e348c07b818724a509be0b480ad04ba056c0558283062a0b04039808900b6187487d86bf0e861a04058818b1a46165a056c16900e602ac14191c102b60c541608311062e016c30e8d6d012647b41208d49036e097c89440ab804209bc59080731ba2022402d816902c602ac9069155016219ec3b787190cf21db43368021015a36fc8778dbd0d6e49d464a40ad815a09be65d80aa815b008454440ab815a36ec0568d43015a3744044805b015643c40b480210c3e1874137915d1bdd09be05886790eda1b2c4aa82c10d1a0a32056cdd10112016c05590f1016219f43ae86bb015a09bc1718d3b248636da137c0210c3e187458c40ad8b8e02ac2e7855d0042187c30e910b004202ac6e8808900b643c4058867f0ea21d0433e875d0e1a02b46ab8d3104de44142798d4e84df033492f40ad8156374487885c70b9e1574010861f0c3a352c0108073015a022402d80b10cf61dbc38c86790eda198430f925d0a0e43bc6fd40ad8b8e173c2ae861f0c3a35246a58e08815701cc6e8816301121874055822f04de48d41de80ad1a750ef6044805b016219ec3b786c50d32008467c426f80e63744055822f24aa359a055c0ab04de058c91a80210112016c058867b0ede1a6436283bd19f234ea1dec67d0eba1aec20a805b0c3a475a137c163246a05a40398d491b7e06f40c483c081570084044805b0c3e09bc20a925b2392357c0c480b10e1219ec1c0876f1ac61a6438c850701560ef48f2426f82d201cc30e8d491ada36fc135809304fa09040c481b7078105a60b1918b02d201cc0b191c11b1505a60b18d8702c636040c4808900b6100c6ca826f016219f43ae870d00e60084210920d02d110866ca8d8b0d1e104c882440380e6058c6c584150042187c30e925509e105a66ac816907163632039c07307f60ffc2018def223e2c141ff84031bde18741fd859704fa359c2c880210c3e173c2e38dbb0ab20b8c210856d15f50f06044805b016219f43ae86bb004243e40f682c10d1901ce0398d9e815b06f4919407382c6008430f85cf0b8e18741e0807321d636dc2ae85a71a9634d2039c3c100e6483401081630d1101ce0b183c1015a0084044805b21e201cc058818923b236da039d0f1070e056c30f86790cfa1db43ae86610e1a1aec328846f0a1a1a3c2d3923900ca11bc0ad805b1aae48e40378073000a05240f682c102891a3e2e385cf0aba187c6c08d351b2a363c20ec6350a8e308a1e0c0ad0c3a) (ReplayFast.packedGroup 6 0x173c2e3861d0aba37a41efc54716f10ef63278e14850b05d44cb422f8c4248440c480890c46187c69a8cf1045e36543278d8f050a0ef4284852f07be361c2a3916322e207ba1efc0930c3a06dc0dc823f048e344a0f7c05f03dd0ef602f8cf10126187406684130482362c6c381b701c6162a142c05f0312022430f8c8f01aa02c433e875d0e1a08b40669160845b024c312861d224608f20adc6210c4a026419680ad242206240448285045a056c0ae8063077a023c07380cf082645b41ef82e30d1245ac33d43dfa2f235ea1dec6210c4a026419683bc82bb008430e8c5d07b6314a0adc099015a1884312832d080605740ad867682bb484421b815d1a9d08b6908861d1a6a35649078d95104e2cbc57a82fd045a1dbc35c91ad1b0d08a62e785c70c3a1082056c229013248440c4808907be351c6c48cfd00be0c6407080ad21f10f7e04c861d045209f48d986250c3a024c13e823d0482070412c81b7004a48440c48089004202b41ef841b019e039c3468c6087bf1884312832d2422062404486230c3e1a1434680e7019e1054295916d083a352467583df1a9d107604481892422107433e875d0d7618748dc81ee8d1b008462d8c53232e017c18c90f88d0b0084311861f0c4231846788d8f01ce12ec06784150a56362c28a8b6116260bdc60b42298c3a08a4340c0cb199919de3278d4e880718843128099065a34c40ad8402845308a46d144f39ad60b8c6c486250c421874196927919f908a604c86250c42187419682291a6234d467583db85c649e2114c6210c4a0264196822900be056c1ed82e309e633d430e927889e702646bf43db8c3e1054284850f0c42189419692110c3a3564676831901c20f6c57a81890112057c0d886ad0ea219fc91280b0877b189430e82550cee18746ac8c8d19da05d418c899682b7017c310862501320cb430e815b09e60ef4171865707b612ec93c8d088caf193c6c743bd812e1884312832d083e48440c480891ab233b46b9912f01c20ef420380b1058219f43ae86bb237513ce312825509e60b8c32b86810976455c68446818c3e278a32bc61f19e2323c6c7817509762602279c61f1ab232346768d7302ea0c6425d898e82b7008430f8c5d18c2314c82982e302b508a669c809924220624044805f09e6195c17181bd1afe08a436487430d02369c33dc3fd2341195e20d861f0a1a11bc9088189011235646b68d6f01ca195a33bc2e313cd195e1fe80b10cfa359c3ae833907064872279c05f2422062432b82e3037a13cc70083fd0112363c07291e08caf35cc327c4bb07b510de02f81890112100c17181bd236e107620e8d8b1a0238040709226883b0ff405880e501c633c2201c6210c4614ac30f8d5919da35cc6b683df863212ec28a8b60813302644ec426fa10a38620b0c0211906414c63e8c53163631743a98dfd1895057625d8b1b0d0902ae31086230a56008430f905318fa31d46298515162502666cc85c70156032c41285cf0aba174c30e80991a8e37ec8c68403019620946fd918d0b8e173c2ae861f033637dc31a927b1846057c4e340998156032c41290f10b8e173c2ae865722da02240be80c9017a174c30e841d05c219dc0ae822724121d4c12081b702c209bc6a18cad19d60f7c687833901ee05d401f80d5002a10dc04c426f858632f46548c850a8e03548804161804209bc0b08d4318b6150410c8d5282c309bc0b082191bd909be30f864e82c300846378c4b18a6151c0ba897482bb171c2e7855d0c3a05740b0821904de350c6988d5305c644c233bc5c70b9e1574010861f1906355c6648def04320b0c70c85450c9f2a3c564815f12e910762e380ab0c4a174c310819b05b20cac1e0c6510781100e170841d197d09be161868f05c632ba0b0c61d1a2e100a0aec02118ba0b8c34640ab99aa0584113815d0cee482468c803f1a76017c05591cf1b7a0224878861d012609c412081b71b760ce41378cb901ee061c00a864b0ede19ec05880d519ed09be2e3802118d2058430e809304e2090401780250ba61c620aec189011202ac0b0861d012609c412080250ba6173c2e3855d0c9e0b8413786cb02ba351c65f8dfb231a10761618adc82bb188c3a983f5012609c430e82410b8e173c2ae916d036e089c20e869b1a72188c1fa82c3190a32f40ae854706022f4a34dc61d156910760448cc91c12254491e8def01ee1b12137c5d30b8e02240c4864f05c202ac2e7855d083a351c65f8dfb231a09bc6fb441d82c218740498271048200949048753047a02ac0448189083a171c10c864f0ba60b8435b869b0e111ade2e385cf0aba187c35b8d571a86353c6a984bb0a822b2235bc5d10b8e122430f86b715922af46f692391bdd1ade30e84bb1c2a37b456e441d8cae45b435b86cb0839193e2e380ab0cae45b40b0861d012609c4120802f004a1d4c90485d30c9e1b2c35b871985b2055409f46cb81e21afe20980ce8c9f058430e809304e21afc120441d8b8e173c2ae80210c3e316c6418c6f20a6107463e40ab82c21874049827104821d4c31185d30b8e17440b183f50c9e106c0558ce319b6335c66786bf05c2329c24482c308ee2aba055c1610c9e106c311875302c60fd430e809304e2090430f85c70ba202ac6de8dc51b761afc25d8cb9091211dc5de464f8c3a09c42cb40ab8112))))) (q (q (q (ReplayFast.packedGroup 6 0x107602d841c8e9b097489d474b810e4522058c087016105ce04381728e8b017c880474381aa460a039c40500e51926030864883bf04440ef474181be4a1a39ec08d21dd1cd604392068e67157c730472b83024652391c18124891c661ff91128e2f021c93a464d84ca193238ac02120a51c4e1ce907e80df016c037406b80b601aa038c05b00e101b602d806c82cb02240b241ed80be07b204ec087013908ae045822a82cf02240b3437380c20dca1b8c06106e10efe04683be86df01841b7437780c20dda1bac06106e907c602f81f083eb017c0fa41f380be07ca097c05d025d04ae02e812a825b0174096412980ba04a204dc0870135027e043809e878702341e143c18bba0f02386c7650eb11b8e3b286e28d271d94349469f8ee21a7a384c75d0e651c1e3b6922a8c8f1db432347018eda1c5a37fc7010dfd1bbe38086ee8dbf1c0436f46a58e021a92382c74d0e951bd63a6873c8de31d3439546a38e9a1a8a364c7550e291b1e37a87448d8b1bd439146bb8dea1c1a35ac7430d691ade3a887348d5b1d44356464b8ede192a358c76f0e09194e3b786b08b771d6c2dd40158ca60052325c64b0029191e32380148843036c02d8420860b0b8c0c4826706091ace02f87128d3703dc02e912c839717e40e546978126424a30dc5dd0c351a3e2ee906c8d1b014c84546898bba41ba1ebc09507ad02a604780a887b302541ec43dd812a0f722bdc61d0af5081603382048483024c1204239812608e211dc093047508f6049823c8d0b024c828423f812608fa265c61f099515fe30e857e899b187c26644cf8c3e133a264c61f099104fe032813e828b01940a2414780ca051a041c0630105029e04780a6814b023c052414380ca050a0a0c065028111b62ef846c8afb18742be45818c3a16022bcc61d0af10afe2f082be8c2b177430a46198bba18620b6c09102d905c6048817089a3187c2684229877608a233fc067207d19f60108c7c8cf700846394679804231ba33bc02118c1195e0108c5a8ca30084629464f80423132309c021189516fe0108c4e8b170084634458980423202279c283237d10de0a881ae8843330c035441d8a2e0e7493644038a7200d21efc6450c650f6e1788250878317e430943bd82c21b1a1b6c26101c20c64146432f8a12142c22984ce851709ac02f8189235e0a2c87d43278c5218c4194428b8d761d743784285865e18ac193426f9e8e0b0c75a4229813209d411483150196187c2e785c70c3a09bc61280ab0432165c2aa82851b6d09be4ec809904ea08a418a819d0ca108a604c82750ba6171c16e8199062208a414990fe845302ac04c85c70b9e27641148dd90aba36dc30f861d13920a2a114c9d904ea187c2e785c70c3a086411485551b6e09bc25d828b984a0a162c28c2084df353c6b98e1304ca150c326422f8eda1a5a0b0c75d0d66075a0aec03106c9056e04881970d9502b6018801b07520d8a04cd22901323352055c02118c902666cc86210c4a02ac1968099241a18740568d8919fa0f6c6b540ad813202ac3108625065a05740b0815b045e03bc906826f041202b2137c2e3241a173c2e382110aa646c431282551b2a455c686422fa41a35646bd82112269056e04c80ab0c421894196815d241a082412891b50c4a026490680ab0c420cb40ae85bf0b8e084430a816106da0b8c117820102b508be31183f5236209ba0b1c1370909058604c828101561884312832d0c3a493420d859304020f020aed20d0042057463040ab813200840b080ab013208340108c830042483462e82e30c4a18848d882010656056a055c09904e618748708099004202ac0b0c20d18d102ae04c80210156083463940ab813202ac1068160815702649068163041a008462e82e30155026604c89d8845b012c82a4099813236620adc61d05c64882058c0d721f102b61289144813302b404c92110c4a174c2e38621065a02c40ad8d471b1233f402f831901c208b46fb819b0b15056e05886210c4a026419685d30b8e056c0cd82e120c6476a0adc099077a195a058c6210c4a026419680ad2422062404480210c46187c0ad8c731a8e36246fd8cfd00be0c6407084f3012608b46fb822f050a142429784210d5a1d4433f858901610a161fd8436845f33f430e8285193908b667e8dfb0312022430f922d0c6a02c45b38af90cf2057c3b686a70362144c6f9415b8c42189404c832d015a484430f815b045e0ef4116840319d634341ef864f0a1a11bc145841c8c9f104c2d38d008b170b848ed43df9a1a33ac2e785c70c3a15741ef8cfa883b017c87b818901121072201c0932422062404480210c46187c310831901c2100c6ab8c5b234a162c284852f08421ab43a8867f22da02c22c5cd57082645ba201c0e1063206240448403081210de02f90f88807017c07083190126062404480210c46187c3108c830806142429784210d5a1d4433f80b1080a37ba210c50f01ce011403181b30292029c21680828807017c87a8d2e845b48440c480890c3e08b4066850d08de100c6758d0d21ee321c02f80d7083b02c433e875d0e1a457c67d44038632038420e8c8b02ea100a20ec1890112017c2018175194a1024058867d19361d7419c85470e1a0dda201c61d132d0ef604c80ad08060ef433b44038c9e34221dec3bd0c421894196864f0632) (ReplayFast.packedGroup 6 0xbfc41487b50fd21fea403c1e104ad1fa6318808f01261f3c12a8257050e074c18d86f90dae47440f087e88f6b0bfc3188829024a023c04982a10bd6201c3da82c70dc61bec18d828704aa1eaa403c0bd017e0c2c400c08f1ada024477047af81221ebc3fd880702be069c76a47fd85ea359a3f6d09d0ef11976163865d0ed51efe10983308f5b178465942ff817a02fc18a8029017a051c6c38829024a0bfc3d688050f7e0bb43f687fd0ed91eb641487ad10021eba3d6c2ff105204943d6880182be20026b3c3011089200605e8029027e20a40aa8149100120ce21e83f4900302446bf8d811c4a1fde1c58ee28f5b1fdc3da82ed0f5a1db418087cc8fef0bd43b687ad05e21eaa17fc2ff012a02643dc86328f7f20143fb87be8f7300a400c85e10bbe048217fc2ff0f711fde6b388328f73030405f809501261ee43fb8b0f0afa1f1a3fbc0c1017e02540498d670fee190c587857d11051fde06080bf012a024c587857d10791ee606080bf012a024c587857d101d0bfe01480bd027e051c6c3882905fe04543dc87af100220140af844509421184392909f0fee215627384be8f73143c6c3808f01221ee442a87fd0f7e36267798f1702ea3a3a6c3c095012231be22984ce8f731ee418087f7818202fc04a8093161e15f445147b98fee057c3dc84a11afd1fde28780950132030405e80911de63b54289832f18dd0bfe2878095013200a405e8829028e030400c80910242112c26782ff0fd21fb43d6815f0fee0cbc18084e718dd0bfe05e8029028e0064090844b08da04fc0aa8829029204946bf84ab05fd1ff6180887c85ff023c04987fd0eda0bd417f8d8105c639ec71b84211e01360604780911da639c471280d50fff00e403692050e2d1ff63fe83550ffd1db62f582a105661db4163485590aa12844384d7f812602447748f7905c63eaa32dc65b08c135ee2fc90a49053030405f809501262c3c2be88289aef0bbc6754d738c620cc26b7ce8502ea3c2a6b5c5f9214d2076273881c9acf023c6b58d671adb39fc0ba8f029ad702447708d6785ea0bf44164d638272357e22584849abb189c31081cd839a073c2ed4d598a1602dc21d4d5781e210ea204c4090672151c1bb4d5381ee327a6a7c1b903a9352e0a7812c9a9306540b64d478bda18e2121c2710486350e0e082389a7700c46869043023534d602480828ee71dcc3af4d3180ca121a645cc8b2089315e62b836e9a5f44dc25f4d299d8e3b242a18eaa9a470ffc1c38c6106e9347e25d83c29a3318fc3194165830e03dc0b24d17812609ec0674d1384ea0c4a688c10721c5327e02e8c9e9a1f015c01a4d0d8a6a17fc2ed4d09817602e42cb422b84ba06ec1154d05832604040a34d018bf6429267ed0970df533ee13a831499f3106c82f4cf7a09218da67ac44309161182678d1d30a3633b6382877a99d70a4c1984ce983c20afa671c6410c65337e26c863299af13642364cd388a6132a091c0fb02d90476091801b0239333634f8746999711343724cc9889a11b2662c41b0b310d9e075843a86bb0d7400f8366998718fc8524cc189ce146a65fc3cf1899131627684c4997b0bdc1744cbb8c02122265cc60105b532de14e82fd058d32ce1768632995f14ec01a4cad8dd6425c8604ca98c0204e416d4ca7891e437a652c4d7079e1322651c6010272120a64ec4e70981326e04083b8992f111464ad0bf0e75324e13d8310991f1d1c3a487270ec611842d9860c991b16a428f4c8ba3de0c72644d19f0d390bae14f82ea990f0a4c1944c858112021c0d38178990747fc39d8c818ec6183263ec4450985002e02f871122ea440c8bd800b03dd31e604684090e0d31d626b84ce98e7014405346cd8d9a4a2419d906898df042477a4c6986720e34632c37118c305a40374c5d8a6615e262dc03d07020dc462bc16900d9314e02280a689ff13fc22984c88a5b064c080816c8a4f14b43148526989f041c0b6482581ba2092626c45309a613d4264410982da05bc08484c89897033421c4c45807601ba201c53b080530961aa83f0984709d414c426f84de3e9a379c44b08d90c1637983049843441c0f64ab5956a07c260bc2a3057d209601c8824982710043834c1181d244fa5fbc0650332033a3adc75b00d92f4e0cd813e978709dc14c4bbda16e0c6a597d13d222d2cae0698a8980722a22590c0d3163700e40354b1989ba18ca58bc275033a1b2a55ec19d15792c4e08d812301fa0afa587c5990b2e2c2e299857e960b112c3724b018a2e109257dc33506dd2bd607c814689e7066403284f295db06bc04d866f0d512b7640d8362884300e40ba84209593106c4cf4abd850641d255ad17106e92ac62998558955f48ec548cd93084920960de826510492a263ad806a82c3058433849e78a2e06ba4f1c0b9016e0c421f6c0eb07da029a4efc03306c127668f9812a939300bc0f349c78582468a4e2d1a700dd267e141859892eb06644aac0f9027d2546141831090f31acc886869a904f469c91d48258456446c035474d811606ec3a643bd807e06ec1de822a90370cfc19e85da8ee3062c383476f80d6442434d476d8dc21b523b2c7050a311d7612f874b81ae00fc3a542df85be05023adc6630cde026a3acc14b0d351d5633486d306d90b7e30082d885af0b5c2e682de8ea707cc3a8d17106e1)) (q (ReplayFast.packedGroup 6 0x469c769806a9de741846ea4e15873a3f023d1c7a31f8537a613291868f473b24707852306f2031c062806500c63bcc0ab8de91c1238543cc84990f4a42942fb85990f461e9c2c28fc89ac718046b1476f80721dba291cf1d070e0e2c7ec85231fa13c767e18fc5073a148c7e04e0f9c1e3c7282ec77323cd0d7e013801708d6136c1af4f1d80c638fc72183831c81383e764905d00ce019403185231c7e38d47118e431c56055c7078389205235ec3d387a50bca479c252875f0f2e412478e86370a8e1e8a815c37920554206732837d1cbd41fe12f81b902e602741b48671235607ba83acc6d06fa31aa82ac06320aa19da837c14d030206ca836c5eb20c7464c8564e159e3a38542b85061804e005c2ef8362a0bb018c7225055818e019c03180272516414e114867a9b17362c8604ec99d9221fa828c761207f1b5c856503ba0760e741cf9024a077407c1d09020a057031c05a8438951305d45445029829a11d43cc4f6f8e1e45d483d917b001204aa764c50f108e01940318ec9095612b40ab87a49d93108c7648379018e02d4031843d1ccd1d0e206826d011200fc3a14f6d8baa17242424f658b0a18da78ec5fd10d5156e36b82b68aaf156c2e485569d93108c1bc80c7016a3b242118379018e02d41c5843d1f813bce77983a107163f1a779cfc3071a3f6a769ceb902963c2a764c43d1fa13b1e2f286369d6b0f3c2bc4e7b83723772738c2f721a5354e0c38d529cc3398471f4c658ade2122002c013000a3192730c38707263eca724c661223a0dba71bc5fb0ff9316e19a8c5a9c2b17e4435c0651abd211e0318e151c8a3854032848700ce3f647e28ebb1e9a0e2c23a88471c3217dc43585450ade3f7a70cc56f0c31385606380c300ca142c28485f908a61212707ce0f00ca018c709ce43029a388a707c0631c5538260118017023538160a58f0c9c0338047b68f650a823dba700ce012052150c8154e018a8a151c81d4dfd9f8a151c7f04dfb8c761d963b2877a9bef0314061806700ca0b5c2fd87fd062137ce17e90bb1be30c6c6f7c6ff0ef937b636b82b29bd301940318eb31c7e052c7834de580ce019415182dc9bc3031c05a843c9bbf199c387838706de001c0364ddd84be1d12324c64903dd37662ea85d903a1375e19a837d06dd37460dc8dcd84da07ba6e4c371015e07ba4e2c425138a1c826e2c04501ce020a6e1c27f251936fe1f28dbd86760f5a097c18701ee04ba6ddc4551b6f0d0c2ed4db3816a02cc19d8055006907d613281f49b5f135c1e384fe8a4b1494698842a8e6f1bb437a84be82f31cdc0bc4da38896367e30085da9b33190c840480f8b6616d44074d938bca18226c7c3cf07ed35b6300847e93b3139c25e415d80360572452c2fd0639222604a8093161521f67de8e4907023f22438c5f70ffb190430a47e58892023c04982930fc7078412947cd9d5a3cfc1618f8488931f443e68643089242943f187db812a024c2e4857e889311243f247cd88921f943e68d6b0fb51f3e45283f2884305fc21047cd88de1f3c06080bf017a02443fe8505062a21c47758fad060235b40af87cc90e3222443884eb10f9222627184ed1111229606080b308791ff623786410ffa4292419c0c10166025404788328ffb030405e80950122172c28584d08fbf10b429747dd8102055a3ecd0490c711f4e04a808f005a00646c747878b0618e23abc56d0769112645287cf08921f6415085eb005200643ab87df0c861f543c382ed02411e1e3ef84db1b251d5e04a8093094218343b087d50f0e1d5c29887ab8afe1f8a3c3c095012211042228c750fb911263e782ff08921f1c3ee80910f0e1eac0af8e9b024e1f6c2258ee9096227643e947e78ec21b5c86044498f561f1c3ee815f08921d8437487e688931f1c3ee815f1b32367c39f904508921f7c3fe84950fb6112c4ecc6e50fa911260a487c70fba0c5c04780910a1e190c0ab8529010213843e984bf093211247388ed31d3603540c089d90365367e3e387dd02be1bbc3f3d1c50fcd366626e87d49b2b12a46c64d93812a023c01680190c661f542ef8d8f87ee0fd421683629b1b0acc6c5c6df0ed618326c3c44b1b0317f42424d7f8ec21b5c8e848a5817e02f404a83150131228e2518883888a11823e3c095012213543e348778bea42a2428c44309221182408c5df0c65203e230880185661b7c39647c9811e024c12a47c7889a133a3d7c08f0126095a17fc7af017e02f417f880f062a00a405e81471ad620043e447af901e0bfc4148029017a051c05f830b0f8e1eba2a4c5490bb51f1e3e387c90542025404888110dde0b9c0af887708a631d4428481181221df4408887710eb057c770480785e2201a408c0950122114c26888a509c242ea3e3c0c1017e02f404a80931af618a431f8d870a122c3c2be88110f8e057c43a481181223bcc77a8ed50a26220a402c1a71e391ebe01480bd028e20446bd86290c7e361c3d78804901f20a43fd82ff1052228c320880e914702f4014814705fe35ec3f282ef011e024c659480f90220c0445247fd8fbe12ac3e947fb8ffa205417b87fa85ff024c41482ff018202fc04a8b0f0afa203c18088a29adb21f418088049acf00e4634c40518d11ed6049808f0c6232ca17fc7b505fe02f405f83150fd132ce14982548fd318c4314832a8f6b) (q (ReplayFast.packedGroup 6 0x24b27ffc0bb0a093c5678a8fff0a2e3c6278ac5130a223c52906cf171ffa1454801517fa2fe0fda905c5e90bd62afa904c33b07b1481e2f28d8ca18f431c25f520389d612543b28ec6a3d317fc8f44df19be218e2900d15b05fa37c2830c4eb092a41828c0c447230147d62b58870a3e715ac3474cc989aa332286ec4eb21b90f7619d83dc99ef17b42c284eb19ed450e2259142a3db159c5d751e5834e146a8b7c4e722dd1b660d086d8a3c317fc29b85daa3bb13b42738c00847709ec11d51db89da2ff28ecc4d5089a11b48ebc33b23ab01541b051cf8bfa176a73dc0e11cf5196632c860aa39b42346c951c9834e1b628e1c4a1159d47062de85c10aa546f62758636a37717fc16e51b98bfe46b28ccd199208920064008850a36f0a741584db7868236da8d9c48f09422ff28d8c419019d013e02780a6a35f12848a251ad840215628a2c80f22891b6617e86d88ab7203c2ad51a5844a314c12c51a3985a122c60451a18bfa154a8cecffd1fe60dec7f45199853a47728cbc4dd07c21044236844f089a4a228cac4990c1146462fb855ca31b4304159829d151946260d381a11275448e1779122a30f057c4d0455b8ab618328c1c5a10635460627684bca2ff4a2420883f8a217442c4c9517d895612bc48b517981960c4a8bbc5b30c7545be2758bf499031794640516d85de338a8b5c0fb023141fe06b907ea2d3065418851678062007c08f5165885e033a8b1c5e523d534662ee8d18a2c3115401a515fa41618328aec139090d456e2f882fd0c71456637a877b0c6d455e2fe847ea19f430486791e6a22f445c3bc5155894212945d351518baa172423f514fa15a42c431c51498ace18228a3c5850ac243a287ec19321f945163068da38ec21b5c3938da2a26b16ac18d46d98db242b264ad135088a128464a4f658bda3d928a1c5f908fd44ee2fb8552a057128c8155139892a12ac5c3455b8ab61d8289ac44513b11c4e22b85da8a47148c3894ca78886329a898caf502ad338e2ee8ce2a25f1da43b587050dfe147c2d683208ee71dcc306512d85ee2c9a678c4eb09160bdc0d38cf0a2531bc43b48d92a2470a4c12c4ca78bd2329a890c49f09162e6288fc48f21a30a748689044a237167431c51178ec6479a6a3c5851a8d444e84b90aca223127c2508bb0a217068c4835107834e05da882c56d0aad440e5eb8493171543de2498bd884f3071c13c8240a1cb03ec0905055893e12842458b9aa057127c24589129c1f12544904e0b852a09626efc301238a370e8fb86389b1f363c28885171a0d368e86384609b1f340c28a8e0a938b037c4e24aed81aa2bb220ec0df08391d6606d87588cab102c32a4d5981be377a21bc0db086d353e2098d589a47037c691407381be01ca5dac41f1769027601f809c8c97017c32547a38f46383a673c4d71b1d33762ef8da299b700ec6a74cd181b2026a262c4470989333e13392008e7b101439e49c787fa40aa3e9c197098d1c5e26d87d28e2b06646e1467d85fa42ea33cc0eb014d195e06987168c9f02240468cdd19b6022c668920d199e49bc67385cf0b8e43da013c0250c3a03141208023018643948a1806500c6193c2df80f70cf2009c30f80c7251219ec202905500ce195c12f87150cfa143423781870132465c4e38314a20318fc6bd43ed809a0fb2342c2790d0900162a38004a1ff022404582eaa1f7106c13e80cea1ef151c2ae888ca1eb158430550f18ade1a22877c5ff05ba43ae2eb8558a1cf176416e50df866a0dca324c41904fa15d42ca4005800a192281dc19d0a1107d60de81f49da7014c0904b238ac22c8a734c561186d2ede2b1856718712ed61c38ed28e672edc2c28bb48a47148c39947138a4639a43898e6c8a47148c81d50bf976215845d650b7a21a04b2629c0e718a542a602380f902aa046a84ec44d0995424e0cb8122a11714dc01a50618bca439c31b502b866e0f0a597c0ef075a020a3acc18702962cbc3ac50298a720f342bc4593837e08122c8c591019a164a80cc0510149404e2488497093a2f9a32ac08900c211c40c586551bad404602583ab010537362a38dcca01f170c2de84888cbf197c31b44c7898e438a7c0c18101c2327a73cc087011a39e278ec3210a3e1c1437e4ef3831e11dc0954ed39da60e4c1cc90209da7403c1cf90129cb309b41328f808c97022c0de864a86ef151412f80e100160ddc00680131bb9218e2fe85588e2b138406380c300ca018c01380230ba2171c30f864f2516439424484770e2a218a711c1b903d92a265448e3f072e3eca544c38b06fa38f23bfc5e90c1901ae06d8a8880b3102c02c818f08ee1dfc06e825f0e0e327c330800300d50e561c483951cb10d7e1af84e11a6201940318ed31c7e388c7218157205238aa769c4e11a6201940318ed31f863acc239814f02ae1e62769c4e11a620194031838b1d7211dc0ab8ed30f313b261c38fd09c1f383c80883a12025383e1cb839920491e8e1c0838d0716406a291c38b070e0e34819435f9d92383c3d18f1d06f20e1c1c0838b06be3bcc2918021018a02d403280630046005c31981570a420a6417681188a43008c00b82f102310d7e1af90190a42405a78ece0f0f460e2c1c38fd11c1e1e8c1c583811f6e383c3d1838b1f1a383c3d1902b07d60e2c74280dd0716019401c809d0ce2) (ReplayFast.packedGroup 6 0x494299ec0eb08220f8c053801f07ad427626a909ca6773d2c1618faaa6730374037533781a631a299ac4e10a354cce2f48d8aa6630d543ca476f81a61dba81fd03f0eed4cbe3519106a65b01940318023002e055c08c50b1a1624302995cdef1cc54ca617a9322a64f1da438285ad0a3d381675d8e051c891d4620681b90ea14c961dd8578a3ff057c8ff5323853e0b9a990c4af1b194c7e06d81ad235346a403648138f4e13ac3cc4803900613ac409531d89ba11b2424c35f10914c6e7a284771e994c662eb85c905b94c5e2b685588cb7196c3044d5987fe3562938c56d24e1027606b809ca5d7134c9754d3b806634ea83fc06120fd452e02e914a9edf01747b753158a8e1024989d17103e51d462a387511b994c461c9803d00d9315e0a58d59070e41ec39580110006315a6a9c0891aa54c3e26c852ea61b011c0414ce985e233a2985c2f10c654c2603d80cea60f435c84cd0992181428e22284612146435a67eccfd1cc545568aa8b8d09562f92982c4e721754c0e2bd86850ab94c06047809507ed39b60488095099d0dfe3d18e5d06fe39b297fc13b1ed94bf609d8484a5f704ec16e4713a44e1c4a098c13105b94be617f8156a5ef175c2e482daa5eb07e40e852f385ba0b6c0fe83108aa315442ed52f189c214a2472c2f711c94bbe0ce8310a5db04dc0ab51dd80aa047a5f3d1dd17ce3052967d2cf16fd49263009248a54f0a8c6864b37a54e123c2528b36a5d713d466952e989ea14a2973c5b50c754b5604a92d493a30bf417b89d0a5cb0bdc17352e38826142a970c5cb0ab14b7e138823c865f0cbc26652dd84e209dc2bd52db84e208e20c9c193028133460208cd0a5b3055c09c819906294b5e0c98101027d4b5619d8034a5174a2c04c52d386820f5a968c2dd05b206640a05283816e4a0a89cd139099d166e141859a996f17c465b52cf96620bd45714e6385ee0c726cfc2a31b3d0b7e16f82d686ff0dfc7314f8181ee3e0232ec5e50cba431295cc5ff244e176a552d2b915494846139855495070bdc541520fa422483a966c2dd259704142ed47138c021c4a4f9c9f5094227ca964c2a5054e00d2913c2a9244d4aae03380c5255527e64fc8a15093e281a927c19b02ad489e1558034a437486c48884af1711486e25484a1122941362f2904c8cbf179432f4fcd85020812391cf4d1c8a3e3c75d87231e192a9657b830115492fe67d485171e052f9e2758bf89693489c90d924f17cd01ce7e88fcd1e963eac7e18e431fba3ba41368547031201ca366cb490d994b1e30084570556176a962c13905ad4b0e7218b2b1d094b066b686011b87176416c42e985ee370c1744a8785ee0bf454352b7a2b64adc31c52439f563e3418c8f0a926b0bdc17248ff85ea23fa495c92b126a13b4496502ba056490a95fc93909c624ca95ec6030bb54aee574830115314ae617e92b785ee2a4a65dc13d197547de17b82e523ee18f295acb6509ce2db2959c6e30ef14ac607e80ff0bb52b0e2f28ac2a55f0aac16c4d7f9afe479a956c2f71a8d4aae03280c306220b5a954c4f90a4d445e88b8ec6a54b4aa495284a7091a24ca954cbdd1252126c5c846cd8d9a2d4a5a4cb49091e2d242548902a54b2e74248891aa0ef04e43ee4b49969212744804b8f971e4a94253849117350f161e290728d9b2d74248890a878b1b341e2907693ff27fc25284a9118527fe4f984b11189248625284b11241231e4ff848f0952231a4ffc9ff093a23125eccbd9094a123c5cc4bd9971a12645ec52a7966a12645a44b8f97b6249c24d8b8ea54b24642468930a54712145e9847ea5433c3c7c883191f5d4a7e31f8d00a53b0a6410d529b84e2086a94cc0b9016e0c4a94bc08304354a560fc82dca527088c69a821ca523190c3d6528f89c219f2946d275057d4a1e17e831a958717bc2f88ac2a50b37bc31c4d2f8bde13b42238d2f0c6d4a0e05d850ca50310c421480cea4ff0494164527b927612745fe5279892a12bc4975277892a2f5a919c5fd0bb6422e29a908a8e5f14dc91944798e5e11e2524ca49160a291a3b9c5e50ee532068e98c810ef1320e24a8c82a4eb07740f28034a4e317fc100926f8a6a1562936c60121b149a622a8535239d499e22a8d0ca26f139c42a91372175499604083b4a4c7427c85e52618952123c4965247a48e1b5292fc4130a0949762f7844709da34bc31d43c18ad20f0292dc5ef0be22b02495c4e709d624aa92cd0b919fb33f415946918dae1a428b2c42722c9495e2b783c0a4ab138c28d5243a4862e1c24b8910a48b49145ca84911229494e05d850aa09b4134306524f895a2e3a641c5e919054936065843aa49711541a2524988aa176a923d09f097d491624684a71259490e24984ad124149062758f64a47b127c2458b9ca473105c1ec5237883e138428c5235a0923b1a919c1fb0ab148be10483b4a45b17fc2ac508da11a183242ac44510a9489e913921aa457128425284a91229489e25184a7175148965f484af1251487614e85eb0589486e49f8919093e249a89cc4170a15415690e90552272486a910c06302ad48769129221243948965ea8be709322e22910c48f094a2e5290ecba9091a300290dcbdb09262e3a90cc5e50bd6179c56f52158ab2154c0ff8596a42312bc24a84ab1225483e907849d09622e52907c9150932)))) (q (q (ReplayFast.packedGroup 6 0x1d4e135875286e73bf47818f0b1e1a3c1c2a2826b08e24c4c1b9471181f2050c16083791dfa3c2c7868f07037a1514238840b156906a61bc80f900ca11bc96092d7027e02f4064817d0e22384c0d48f0f1e023bf47828f0b1e0e15146eb91711bd106a647d9355035219567c88fc71f763d3c7768fdb01c2097c32a41a99c264b040d48ed91e823d1479f8f431e9603841308654835311bc0d48fa516363e12709c1c10232078411c48fb8bfa1cbc937803483530a140d48af30a8a3b8c7ba82e30ac22bda0d4c26b0632490c76f8f871f123dc42a2865505c606a447d4af396f62bcc1808aa09637102c1bb47119e1a3d347ef8fc51f5a3ee42a290df0e221b4c1b68f8e800b10340024ab181a601ba341c18301c61a0a452c27d04811b9e82082f50dcd1c6e100821c8da337bc45246a98b2e2ac42cc4161807e058404e46758d6a19d20f8c2ed0661027e35686d08013035400481f1013e19de709815102963ae225bc4b702a2052c75744b79c42053471c41b58cee449438d409f81aa12dc18b850f036a1aa4337809e91d300bc08c48d9805a0d82408c0f7025510262c782370af507c626c86430a5214bc2348055096e035400483170a1e177c03280f9033638740da86ab0d5245d48d3866f1c4a07c404a83e10a0e0cec96a905709ea14ec57a92270bb60b4c14292dd0d9507c626c86430a52066c23481f10246133a0f8c64309b214bc29480f900aa07c419582ed02320a140cd80650826143409c82ff05221b2a0f8c64309b214bc7128529033603e4032841308d201542ef881105da0bbc08c88e911b2389c183828304fe2bd434d846f006a071458d81f11c6238b471984091c5d389e3218529033601942978413019e4b6494148d98166112409c88d89023190c26c88109c4b187c312850701321c5482983309c3b190c0a480ab01f201543d68118921f073411c47f784ba0a3225bc4d90c8612dc06a800902ea14a484987f71c4923a60ce82d308fa44c23fbc1750fee4d723c9c1831d3916fe91485be8f2311d425944b7a00e13643218529082601540ba80d500120c5c287845f212616fc3d68791096e10cc47490f90f2641bc35591a70e1246a425984751c4d23a618b90930f2205d406a935d2412066c18b845f0d5a1adc0d984b3030611bc57a8ee111b3066c1838e6f17ed1e4e0ba8e9a8f2305d40a4811901f2387487c44b7896e190c26c80d5001205d429490930b7e1eb480383170a1e117c90691a90cce1ab435b81b302fa060c0c0935d096611bc77084d90c8614a4849841308d201542ef8791021a055c0328af5059a0b4c183850d1cde206c2ed9281006a14ec1a147918f26243c3c888f511b24a043b6830711d1483632184d901aa00240ba852921263892461c339080a0dc225bc64309b2035400481750a52177c84985bf0f5a366418b850f08be230c8498175012e4d7c0a480d5096e1adc904c6671c4a46a601c806c918701540ba811901f243e44618e1d82a2053470e50f981aa38a474f80390302052c8d481b2a10f02dc0658438a0af104490450078c864c3a72cc01b1cb13be615082e69dbb167432f4edb832e05b20a2c19b028939be06087c70a19002632184d9001203bc2974e5980620d8234dc03300620ab440d426f8116097487c40098c861364294909309b2190c4db8149001214bc0aa826f1cde136432189b702920c5c287869b02fe06cc354866f02ea027a34dc64309b226dc0aa814900123a6a137c3eb18a507c601f809a801f0554754400989b2190c29781810a52104c1d48063062e143c0d986ab0d521a9c8a991ab04de1a6c096812908de00240079057050a083414982910872056c1f08edb03e2396429f905e9cb33b6c02e81cf1df23964136826b08ea401a76dcedb08ea3b7277cc1ed0e0e3be476d505788d20674091819d082631e41f084cf0a1931e6209843884df1364321852f08d214a420983a900c60b041378331050a0bbc0ce844921261afc55e825b18f23b961f0843898f30174267850d08de04ac07b8ee518f23bba77cc405081a3be2137c2c12426049420983a9041a0a4c148843907c2112435f826f20ae0ce420283bea0af3d141618fa4936f08b429749958bf6386245bc9b7116e06ac4ca4b6f8c7e14ba4f3c19b20ad240e07189e683273c5490641018202064a3a2c047210d047e023811e802730a45f584a11871002e0058371001a004c3a248b1920606ac0d388b09207240c0d1898c937726ec5b7890d0346266a4ddd369137606844a053698356069c45d4b0187062c029b3cdc504354d961e78c74a6c703e40a15361833205129afce851e164d760ba90931dd14d6e09c8156a6b30a042c942c99d8e4acc164535780ae079a9aac5f90c3137ce2d58df2990312546405239821600d2894c443091e44a423043438baa132c267834324714d462ec85cd090523169a888cb094223129a9ca07142a128c4685351895e12a450052a78bc24a9a9a7c4dd07f14d3621e83c907ed4d2e1848284a6930bb460b534788ae12121b3c3e306cd12ee7a384bb1db14d162a385431f8d1fb62f887ed2175005619b8043002932ae02d8caaa687186c21e4dd78816375a9a0c3ff08ea375a35fc0ef00c6067435f475b880a0ce41b7423d872e1d6a0e7c23d0472073c2bc44378a26061421b533f8aea) (q (ReplayFast.packedGroup 6 0x4f5e04093d58ada08929e9c5bd0b8e366211fc033047208fc13e9028a7a3187431953cf8c520fe29e6c05326914f2e1518ca8a20b080488253c98c5618c484753c78a6a154a9e2c2a324d90b8e7d78f7d05c63bb29e1c5e5183d4f062588fdaa77f0bc40f08c16a3bf0bb4151934923be0ca2930c33b2511404e018801f02312f6e8098bdb095212bc5ea51b1812a019c14091b097b7404c5ed8c009c1f10b48344bdba026128c5ed49279c1e24fc493848b1261383e70792611245383e2508e0ea77b172c2ec82daa77714cc2b853b981e241929a9c67726a54ede86a8464a617178498551cba3960c4232ec3010542049c24e865ca76b067428553b3879e15fa9d8c62907e246141fb48ff8bae172416c48e591ca23fc17e830111e5304e0718c12a21316442cc84190afd19961e48c5c825304a48848664a75f1c842124e67807a0e4c73346c388224eba115c03b00de1984361822aa75f0e9c7724f6f870e399a35ac6b50cd1327e1ff8181029a0e0c23a8f6f001a327a7b7c14d07063dba9d6c41904ee486a7b7c18108ea3dba9d4c18327514eae21c84db08794ea618c81b2a37f03c48df53a78aea22929cfd39f025507b616181ec8aa34a241ec84d70995153e2a785508e8319ac362874096030ffc58051bf84ee46fa9d2c0db02a201b27b7cf6f06dd4e8e1bd8afaa7431b14212539fa21248ea9cec1cd04814e6e23b8374a59706640a343bf87fa0cdc1df522b841a0a12911c1032595486e03180ed019d420e0c182610e0d415e045826722f5343e40d8d0ea02f066c0a04e6781be01ba0f9d08303e5152e1f0905682cb32b4991412f825e488c0b245498a96152272ece671cba0e1c80b4e6786f60e047334b499692486c91584b10956248a896c2bf165b014c08d4af393862fc459490a3183d2b7e25484af17c52a3e8968b7493e32d3c17b8b0693d32bcc59682f515bd277656d8b7705ea2ca24edc9db153e0c0457849db85fa0bdc54649d395e60bf417b8a8e93a327444e989dd060227c24e8c9d113b60bd44f448ff91ca23fc48645938b260892472c8e511e14d4e7858e2b029e3a82967caa5259d231646293529973489c65c412d829604b200ad07b00294e660c084750259452e045914aa72f015c1b247ff81a61ffa9cac04d02414b0602885df25814e4e02a8120a5830cec960539186760d8a64fcc9f1ede239e008836e91cb23944734a8b85ee0bf45454b5f8a120cbc0674b0981de4c32541c2fd15052aee55d8b0905ea2d52588cb11158a0bd45af538f82ea2bb272fc38706f6397a9c6c1a721ad219622591ce90af0804111485390a6123c250886490a7214c24a8856911f110c24784608fb7224c3ed8561111d201e0478093100d1b46368867ca7171f1c014801902354e2604a808f07e90cbe30f80c1017a0254048832ea70f023c049862b04ad452e133914a9127222444953858b9a175c2a9538385de11229c0cb0f0af94dfe781814b1d6133f614f8cfca6fb17ec30c537b817e02cc14c47db8fb62262875c5cd21d51f6e9bd87db11254dee2af8618a6f30254049857ea6ef05d40d74683a42e1a0a9bac55f26e532ce047809308920bbc6594c8785de321a9b9c2010ab2175c16c5371806600c41564edb8062116463a8edb099113de1e384f709914dbe12b936d81d2029a9b5c2f103c20942942c2f7250a398a9b4c62d0c4e14ba989c5c10b7a17742b8820f0ab9380e63f93131c0548169028656a6bf1384652535d8aba15c28d6c5c10b7a46b2989c3871bd54c462b08a76a5b336e42aa51938bd6464c8db52d7a23a1cc20b4c1690eb5120e2de85c30a0204f42414d8f837207be12f81ee99ff363c96b8cfe8e07447438152d78a26145c6ff52c187ca0d92718c3b5076e38c4639c3eb18e54afe102821aa41b02041d8520981be4c428b8c579179543e63168627211f13f4294506f8c5a189c0ce8528a0a717742ef89f89f9f2fbc8888c2c9ee312947b84f75974a44445c54f7189562f8a780c4a9122d3b8e2ee85df17dd3b7e1288a18802715840094e9d8bbe39be2b08bea9c7316f42e1847f08260eda719c4a9125d38c607580e7076d38be31686271c5b10cc297492b92564afc4a04e278bfe0b82712cf4f1d7a0b0c7d74e2181f61f4a70ed2b10069384e2ef82d905ba06649668cdd0281370e63a8ca3a12613224efc01d13bd2d662b6822096af013405447138e2600d20d8c51503612c6e3008ab5827212123a9c4e71d8d1c462f484e3211d11e62f784790c751b362258ca28cab136425dc05508d90dde18082a105c90a2e07d80ff099506a613581f2801701240aa80f90412002c0cd8bd305be0aec08c400b81de01240aa80830412084c116821703520404005828a86e7172c6e1428b9fbe1954787400b81f206a40a0817d050a0de41b9828b1e963e347e18fab1fb209ac2a280e10816002a145c0f9028205f406580c902862654160810106f21d4c55a83190d9a0ddc7718f450516384c7ba43778ea60de41608ab506320ddc7758fb91e9a0a2c19a8f7b0e220704206840504823f842ba8fce86ef3324205851308e22d641bb8b57085a335c96984ba956b3cfc7c78f871f12102c19a87108ea73e947a08f851f5a11c458d47118a8a1d4a1b9c0f90352050405e814305820de403287111e02070401a833306e5) (ReplayFast.packedGroup 6 0x431425b81cb133112de17b867d273a398c72887591d8104be237897b096e3c5c76b812f1d4912de25b8e5102963b0225bc31905fa12dc4b586cb0c0209cc17053298c5643563188528931f263c86a898a825f0bf409749b39366261c14f90d5135a195408c82b301f21b7c3b58d5f0bc617e430689caa613112c24052e7915622ec6bd88ad11724b96978942ea1ab43544415163931e262c4cc916311594a1651991c51451496684b8a54a3934b9c9724a55a18229527c2cc9304a539b617a8ef89c4b0bdc17a897899a7262424f8990995b069c7314ab59f523e142d38fb08f9b180424240258f9a18042298ab505e2009408e4bf9834e4a12571ca7312ca069c52849a5a81a43124c1d4250cf925ce0d581a1130522ce27081250fd90c7e0d3831f0a3921e697584f50a5a121a3e6c2f105de18c431587cd10f22acc4d28b4514be47249748bc490f321e445983cf14f22b5c4df91c925d230aa459c4530992133c62684e102b222cc5168973151a4cbc56748b38cfa1ddc36b86e9238a42b451f487988a62dcc5788a9f14a24d940ac8cad23891f365e78b7708a62ca453e8adb187e4d948c681590daa467c99440258c56072c0124501964a2dcc8fd8c3e804b50e4012423181460462012d43d08a618c46e1943d004a0f3c6d78631160a114c17882ef0c5611b4974881119a6465c1ad83e50a4200bc07c80fb0a0250dc3e69353010602e412082530412085c11847cd861a23947818bf91dc239fc0ba88b284630c3411888790b561f3243cc879185e23c49ef84af15c521e68f6925884633f6c75e8e251dda3df47a78f0f029a21e2012cdaf0c620f2c2298e6d05e218aca1a846d25d2334c01281db07ca1404a1b8253038e08c4984821aa87f083c13c8252a8730bc4a1c543d8c6218ac9748b03287a0bbc5a289a5179e33f40d38bc4a87b0bc452f543b8bca4c82a1cc4530c02358c24280f9102150de147829516bd50d62298e6d265a47ba669c45319a614b424054338b9a1212a18d0b11ce150be17b877293bb069c67e49db93b62772a16ca79185630f48d78beca65f4e7499786eca73b0bdc9915259964e2dd46168947151e29ec14f9258a21b28fc5838b1d235e2c9a6f4c5cd0b8a174c2ec939c85cb3be417286c1221a37a2a15c10325954fee2eb85cd0ba617640e68279114a15528a7c301229d05b60b684cea7a7041c0b8539b860242ea562c5eb0bca2b122facac30bea2b8a8f7c10d022600d26e8c17f1ba109ae0d591ee83db09ac0f6539988164e6a64fc0e3193d46f60a69398825b060409651ad8bde46f272fc3851cbd21962ef88649db715b48d643cb87963b6a3fbc0d70fed4f1e06e923aa75b1754970502b81e240aa9d1c643281d4dde2198526a67f136c9e9531587fe4e8a966c5fd278d3b8e04a93ac89ef134c27b474582aa1d12204c53708113a7674e8ee2a353034c8d44ab180722ac2937c5fd24dd0d9e2088366a3c3106499f4dd788e2375a32ac44b0ca931ce0758c729a7700b469d50e785564b326cfc26d262910760a8841c971f17846cf491192222e3a5d1c4db0fbd2e7e15491e097272e4c5d184eb173d164e2c98222a187014c8614dd181aa4dda408c119023a015466446c1830e204235cc1b91b9a1ae43298dd10d82001c0eb4dd18b4e3e3238cc05106760f941b046c18a8e374436092170ea21c641c28e4304323f6a772c4111dc939860ca8d1686470c8c19286329cbb172c8734e5b9cc239741c5838306fa396a730ce611f8149563209254a3df398c8f793faa85315b48554f1d834e3c726fdc4eb1bf5509e37182c4a84b33b48f254238bf238628e6c59f2399451e1809146887f10fc3bf48718ad221c2368c1a70da150862b7861a9bdf17bc17b91fb1bde18eaa0fd29f15e950761a8846ca8371614827541984020b5aa0bc5f7214950562af861a863f16b418f54138502088aa08d215082a4682a07c4d90a5150368f78e62a817057c17b93eaa81315a4347537f984e057c4e54c438b0a310a922d37f1c7540ae20a843c97ab1ae4337809c9713044491c4b87879e370c22d811b00aa013467349218afe15e4489c27d0b312446488849912412446488849d09522e1a488c911091e244a491d02b248a2e24491849b17a9446604591188a9713d4626854b0a4d2fe65fc8faaa80f121407c92a28d23049c34854059dfa3aa40a58e34a807086ca00c27f0409495617693fe9913057c0d082f521ae322477c4ccda1ae333492a53ff857e1734852478788a632922d8c5310b621e1c2bd53fda76617549b253fb895e43129fcc4ab21894fde47f8554a7eb12543bf51d385ee474a780cf0117154fce14b83308887110c2f4865a98af0ffc62b53f1830206ba9f7d0130a7a425400e8118a7db11341e78dc2a7d7434c86dc7770dd21ce486d5261882e49820b6c16d02e2065c26453e9803a00bc08d53e780aa2b729f2c05115b94b5e205851308e20dbc96b84b2a7c70bd41808b3c9a3f0e046304407880e347a724cf6f07fe3922630cc610eb5458607f9160a45748ac16b52c583fa0c1c96253e189f6121a651cca318dd19e60268678814f0134053469182a61a4485653df93763c2a9eec5e125924a2c2ed50d98bfa080486c813927b717642424a9b950e2a6a9ecc57f04ae10646df50bf97ce30d25dbcbb7217d))) (q (ReplayFast.packedGroup 6 0x158417245218c5618c49788b2905e218ac318825b22020bbc1e0812f0a42276c173d05d0b3a0b9a290cb31148642b436a852920924a3a173cdf3222d04be31586310a52096c17883c105de0094290910105ce2a4c54a84e1025e4174869877d0dfe44d2173c62b0c620b9c17b932909c22054a1889771596057c2b2939c902b28ac4ae8cb9145d1d661dd857c85cf2b344bc8a31102a057c14f90c10daa1b7484f919f0d460b9c1758177044e068429488e509c212fc260844507762aec5708ab70caa2584086857f06a632ba2b2c6ed0dde1bd43be9177097d1486032806302ae14821e0c2ef0aca4f241e08565027218049ed46f785de47f47c2463d85ee33f418e86f90dee1a7c82490d314de435c4b345658aca096c00a802505e218c4315873710d618f429484e10eb222ec4d684a913951d663ac89391252265c471475983421d642548c27260e29fa3acca670eb22f8231ec56504b60bc401280150e6e21ac318862b25e20bdc31e8829108a12a44208962905329bc4b388e1034220a231ec2f721821b5436b90490df218f42d091fa90d7180432a811901f2357a422c8a91972236a420c2f7034220a4537932b21a520a617b815f21ae1a74824919f23911cde3158d7a8acb20a42b2470d8062007c09045658c6218ac84785650c020bc417792ab0e1a19548098119244e03e4979470d92f6159630082ef279204e49ed83c1995249b413f831084b71894177825b07821c3439b862b0c5e18c41788025039619542b282b30daa1b7c8cf876b108a21ac420899890d70acc36f876b0daa427c8f3899b16ce057c29484e1097e16cc8c7484595f2479c57b473785360a7414f8cdd150115961778af105de009412d862b0c4a18bc17881cb07821c3432a90c10daa467c39b856510832d945bf815f26462a9496388199ac604622b2c25b05de009400a83c10e6e430436a919f0aca2c145a24565967612c42b2890716c62dc486c815f13b64c8a39bc2ef13251c361e0862b05de096c0e5870d0fb6206442090cf10891c36386853b04b617244358961067e195439b8034907b4f0c8c7470d8e1a096c2e4886b12c20cfc31586250c5e18c4177844b107a14f40e681c52792503c2978c7304a60a3c365473781f23db2386c2ef0a662dca1e0c2f105de294212dc25b26510ad62c78c5c84b7005401282f105de18ac270825b056a24145a584a9094e2d9492b8b38856b18ac15a890122022d4c2588b3517462cfa15ac62b056a22b44cd84a722c6495c4c442b58c560ad41e088f30952129c57b8531a4ae2b921e0c44502be12fc39d86f5212e1dec1e08a550952430446b43c1a182235c2538a4707823d9452942b5888a2be452b815f0e6d096e00a82ef0c56096c6bd82b516aa2dfc2528b3d085a2d1a15ac2ef002a18ac6bd825b004a0ad45b28b4b094a2ce42168b40856b0ad409c86010a621104242453195320bc43158d7b09c20bbc54e8b531496262c2f2829f02be12fc39d873f0dea1c34377877b0a620bac76382270b0615ec5a84a9d8c5635ec12d801505de2a7455384a516e92a9e1778b3a953b0bbc2168b44953318ac6bd82ef002a096c57b8ae9094a2b942168ae6856b009427082f105de2a9c88082b4932f057c2228737a48e4302355c15f088a1cda15ac2f105de1aac4c98997153a0ad454c49978602265c5a98cb91695265e2f88301056a293481f863a8d570bc41778a811c521b54824812f21750ef64cb86aa856b11140af84bf0e761cfc84b86a50dde4a141759323053e05ec13383bd05692a9e553899b15f2295c5b38b55088a057c25f91130e751cde39b8ef89c532a048568a329c4b16a47d44d6f8abe0eda65cc15f27d51d660af87589367028c1ab8e0e931f4b4c2424985a77a09fc72e46998b5a167c7cf4015802a096e31586310a5d093e4af8698825f0bbc4ed4015804a4f240b780151dd1027e5db8fda802b18ac31880150a5101160ed81e3006900564c28e85025e263c78584fb09fa143c01282f105de023c99e8249049e093463980eb1972018c02280cf272a096c0bf814908de00c407a813301fa26cc1869243013e3abc02e8014813f0384146809f036532e60ab8133272900560448f731e463e747cc8eaf037600543604997a2a61b024afce2512be266a4c2c98f025e143c0a4846f132e26124d9c601225632e24cbc2f1029204cc785817502fe2bb401b8120931f04bc0a4862b281e25848498c73131e05547748f0b1d0a05d4961498f8c56503c8498ee912c231cc74281490a1e11bc4c2ceb90d82454c3558dd11e15257e180896c825f11bc17886310c5625ec32a8961023203d407c80fb025e3a7c297822d18e638a4739895f1dad04be4bd812f0c6218ac4b0852f18e635ba4bdc2f1023925862258cd692bf1cac343866f0cad1d660bb86a10d3a425c84f90c6896f18046af412f85e20bbc09789690c56257c4b084b71af6259a25bc6310c564b92097c02505e218ac4d9932909c204bc17984b70ee635ec4c244b7a6520bc401289b309c212dca17862b1af6270225bc6310c564ca427e82ef004a04bc29783110506324c4c7844b19ae141c2be8996825f009499484fd02de1384315863105de0bc44d992e70a1e14bc08e844b19ae19541168521023200a407c80fd025e430436a86df0dae41248cf876b0df2) (q (ReplayFast.packedGroup 6 0x23ce2388eb291c702544718b8888b7116c47948f5a2c23602479c4590069238e1a092a68c6b18d44dd418d831a452a470c2b512412376234845c91b707e410d47938a7608d42bd414f829e4e7a0c4c189030e06040c68ed483131e4c0bf81891d451e4e3c98e9891b319fc2bd41ed831a0b0c85b81ec91af024c87d477181121dc246ac4730d8122ee0ca8c4e915b034c00248ab95522b441b58abe915302dc065843c849f093c4af89869147476c617484589ce138c5ce48418a7214ec8f7483fa12248dc65248298bbe2c6240ad0452096456a3b6c4a5094227d23a7c063008e387239bc04b06c91cb616794008e532edc37ec5711fb51bae2e4857a8d9b02042b846b9861a3ea2350cc4f27a6030c26b83cb25911a4e83e86c08cfb022c12e917a8c7b03c421e461788de483c5d48497123116d67ee8f2b1fa23f0c35c8f4a8acb310c62345318e7a48c43ad44e9a41e24c45cd84ad1801139623884731d7d12fe2e685d70aa912be1fa901907e1118e20c8dbc878308d429d92f4864301ec10d426b879e3172133ccd71936096e2288118834b11441184025846a14ec0e840158e6e096c4e0801504b6009439b81a50aca099c58f8c1502be430436a86dd233e1a8c135426784ce069412d80250e6e15940d383210781099e39b825b164d06962b2825b002a009417786310c5606945778b6113222db40af81cb169a430422286d50dba427c35186f118fa05ec23183bb012e0d1c1fb8b42834b00941778b6305de096c5ba81a50c56072c1778b4e834b005417785650c56069424f82670bf21854298840f0ade334a207c15f260e430428992630da9099e12d8015004a0bc41778af71332057c25790bd24b21cea0d2c56504b60bbc0d2873715ee057c4cc41a58c5635ec2228af7133220fc207888326460bac392872d04ce427c35286df097e05dc8e884e509d206940dd91188b67068c2d945658e6e15922d9c4a321451596178825b14f512be95a8b7e881f1bac37687290d461bd444181770a2642f21e0ccfd184d0c8684c938c854342b430b8e6c84d74e748838c3484b70a8412d826b053e005401290c10daa427c8cf83c10642103c867918f0b66179c9e1815f05d6130c11383bb18662c2c618440f8ace0a82190d0c10dbe1dac19043c1802a26d412d826b21821b7c3b582a1064312ac2b3860e8543096c135802508de0bc4318862505420c8486086dd0e0a159420785b50c7a1bcc582844b12e21f141e088b5095e06ac99a8d6c87834cb4582835106b204341e08bca8c7b430436b86f912de18f485c8d63115d18f617b89a28b6b430436b86f90dba1a8c656938d183d103e12d826b0642430436e86a3054200942da938d081d16d612d82a1235e26aa2b2d0c10dbe1dac2b29044881f46bc86086d70df226a46568be086430a8412d82ef235e2cec5a78b0505de2d12150c25b04d6005401282ef16d226d4607815f21821b548cf939d185d09ae00a8b1d05420bbc5788025002a096c1358321095625f4582897e8643260419089731156103c3b086d705660a746b1896a8a3b2c145e5440fa18a261a190c3211b1a17944c343218b6a18343b487051982261a135c25b034e09ac207832122be1be42da8dec881f16ac0d393270c1d09ae25784ab081e096c13590b30df21b5c6b1918c881f23d458288f684d7358c13582c795062bfa135cb051605096e00a802505e20bbc207826b04b628f45198a3b058e28e428e84ab146a2c1451b451d834e18f418e8c8b0dfa289c382851d0d9918f66b18a2705fa291228ec4e123c90b1e0d384a1191e0b1a12dc01505e229cc01282f114da09ac2078015004a0bc4177815f04b6069c28e863d1496128444190a1217918f617782f1002a103c135802504b614740d3863d1ac628a41808a568c7b0bbc178840f1972295a28ec1a70c79096e86b86a10d4a1a8c394874f0dfa148412d8a4b0a3a18f62738a568a3b146c2558a4884b732b418e832105ea096c270851c84b7096c3668a308a3b16b428e426b881e005401282f105de09ac46a88db11ba235c0af91070d461bf465688e284d70bc41778015004a09ac51e8a33147625cc257863d0e920b1a31ec01505e209ac51e84af05de28cc4b9802514761d8c34987290c1a054c45185e7024a28e46c38a4084d7103c00a802505e20bbc1358a4f14d6068486b86a30dfa398c53a426b881e009417882ef0c7a29341358a708c7b068c25790d70d421a943b1874f191a183a290c4a11105103e178896484b7299c17b825b19710f0691380350a763372172c01911b10b1e6608a448543005430282f1221909a617a85eb0df21d8418d85ab0c15096e53184e714c104be20c83d6802b04bc12d852105ea0a843158631002a0f04880802508de0bc416382e505661b5436b90490dc2467c37c90411df243fc9bf85f119fa4adc33e8cb723f6103c134814d1f010b9653f8a6f12ce057c8e286ef0efa4bc433e42c7825e096c29080250c5618c400a910108de0bc42b282e50eda17ac17a82a108de14a42708e710c7a1fb40a68561058d1db617a896914e2057c77c86e90df244d2172c5eb05ea182c3b0875f0a521ba482484e11df239c44b4815f14e10b1e15087770ef21ba437182c505ca0b1a2b2c5eb05ea0a843b682b3231e1b5436b86e1233e1be490e831d029a) (ReplayFast.packedGroup 6 0x48b221fd08509ba2c149f6856116e226f460c8c05034e10fa0efc2f10546077c15f4879a35e29da3ccc9cb239d1d2622a89a88db316ac2ce92008cb3413c2d086588cbb0c0498284e702be436a004c177001205ea2c7c4db0a5d15465c984e709da2e521e3c4a91b1509a65d88afd15562ecc1808749134209a41e38ba1089a13542a88ba519022e5c5c08baf079e328a2a8c4d5089a190c9d190930a5e133c8ec83cf232d0f1e18085df1972139c5d289f7175e0a8626c861d1b3109a64d0858f14ba2aac5d98afd0e922cec36c891704d2113426a8cc9021a0a84a18816d02b2138419d91d9078e0f3c2a84269949a471437482688b1f1d2443c811515562bf43cc8bb30602268448b865d172e163c52484d90c864ba42948ba109c232e22c7c3010b1d21e63a48b3b10f2332408a8785170229142a5ccbf0a9521e608a8a4a8f332aac57e8749022a2ecc48b83010cba479c82e8b970ec213845c0844b175e1ba46528a548e932ec457e8749176617945558a5d229e1674867474997621d243cc8afd176617945d98aab0602293c3bb911a8f332e2c3a48a57091e1d243cc8879172d295e57e8bb31b261d84527c6e9155647141bb8159044e2e049fe8bae8e93293c57e8bb315562e2c1808ba1149a44dc5d286430e9227da52aca4d1df1294e26d930a949f2bf4163830d13ee33a49e98ee1149b461c5d0458f8b3a413217ac58d0b1e033a163c2c7152e0b1c9f18ae4858f0b1c17a8a83155910fe24a843e82f305e426146918346125c3484a4594922912525cafd1342245c5d08c89155529265d8917d174929164d08a45174a16ac2d48f1c948f0a2c4084785946a1e12521c5ab22bd1e1657e8bb1167626845cb8917208e0684521876b0dfe0c744fb82f50f0929165d88b3b13422e9430781a7225d290e5d88b9726662972520c0b9189528f61478295019d28ee71d87ff1cfd28e606f8c68946f100c2c04a359762245c24e8b968d371a6c1b04a338ae228c6110821d01da020a517c277282528ae10e921b0441235e2ea855c8d170a5c3454017802e235a4aec01712b9116e00b845a8e27005c38948e3802e238a47ac01711e9210600b88409453005c8614045802e0112513c01723dd27d600b8e609397005c8b049ad802e422a4d4c0172465268e00b93dc91f7005c89948ad802e343a44dc017237d225600b92b89117005c5af468b802e1a2a43fc01711f5216600b9238909f005c96a4849802e4b22423c017250120e600b92269027005c8b2480d802e49d2404c01723f1200600b8d3a8fdf005c68b47d7802e2af23d6c017162d056e00b815a8d97005c36541df802e077a067c017019d10ae00b842a806b005c01a47a7802e410a3d2c0a304ad10fe271843e821304242664799a2222e923c2d3bf15551d4629993028e930bb467546178bb6100e00b840289d3005c946435f8c2e13a21a5c353263904a606e8128818f00fc0dd809b23e2333a062c0f9028101669118140802f212400b90f100b1005e02c8017052603141af8784818709b445640b5866a0d2a033c3350ea1019617680238c860caa00bd32d002e008a031c2ed004f190c198402380ce157c01180c7016a21fc0138de1074e045421d8b050f31009e011889510fe019c2af8063083e01946f087a5004e030c28c851f09c219dc69881571025030e3d3887e804f1d243b187a70c11008e0618023002f009c00b46d189b64a42013c0590c86009c26c87ac8187008c44a884900c60ec41db83470f4a1b44061855f10fe1f5c25086090ec21c9c23247a58bc637943d247a789422162033c06700c6088a3d2c5eb0bce15b440640238fde2254424802300ce0194031880905ae088c179855f0ada226ca0d888a80472254011884885633f0c7a585471fb9008e2f580230ec21b5c14e82b103a6019c031821a8047018c6b7860a802f016401180170c8607c4090479b8bb250ca3ccc06500c64d4c66483b10f4a1e643cd841f0e231254388479789d63f62061c05900ce018c14980c28f2b03dc25c81668f130a744004781a01a3d742a28ff88da30d5442740c383c2086a02cc84900c60d7c062805901860ec4216879481870d7c0628849108e4cc43cb405986be211c06287971072009c032887f00b2112c9968d311eda2e3c3d384e10f121b443c0405981860d7c06287a510fe1e649fa87690e0a12542f488390f02069c02c91e4908f031422f8e0880b30d7c41c806700ca018c7508f071dfa38ac02c915e90074cec75c435f80ca018c9a940c580ca4882061c0c31bee0d7c63240c3909215bc41c80c50186019c03280630626186c9aa887f108e200c4d188130356501492282c31d41268e9aa80c300c644c22cfc65f0b3e42324cdc4771da1265e4808ec093231594806498b921e2f2a4c4c20b26b9243e2bc857f04fa243a4c3c27b1bd126065da8e5f1cc925fe13c825092fb276c6cb497ba3da30f24bcc9791d06039473e497981ae03647c54977a0aa3f6a4b9c01504b125c680d902506f640ca4b7d02320620e1481b496b966e2d742468b5292d33c3474381751dd5259e0af82e892cb057c92e4963817a0c424afc40d06e9257630084851eda17442ec871292731ac41a649278bd22b12389d2490e2524165ed89269203240423b84731fe524067fa8475200523de75883191d59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf42168bca967f002455c4b3d8c0a50b259cc35507f12cdea0e8a26911f220c4478bfa966b45bc4514b31867a4a8a4f4cb1509c62c324bfc67f04a1087e4bf821e93a7274c4f447d9a3661f62591cbf10952252252acadf14a92c7e0ca812296330d641a88848962f17f4585c44b280d12260ce848895ff176415392a295f306740cc848694d729ac1284af78c0a09a2577c4fd281d2ba660f84e318152b9e2f2863895cb134c0b6416b88b605ac63a4ae1893212945eb4acd8bd60a746ca4acb817207fc9494ac5a1a22b6a55fc0f9202d2af605d8298956f0a5403d8224955b4ac408d4aa781420fd2082c10505b52a7622b8a6e95331e9c2364a978ac22f4254ac0270f5b0cac29487ad0a5d2a4e07f91dc9507204c1d94a818172033421d4a7f9aae0cc23b7d35312563a5c7358ecd0ede3bea53ace971df605d478f4a71861204d416b4a6f8c024bf249ec8b70342069c49e4a6b809e0952533c4e3186126ae4d58e3317ad298e84a92c6863b0c746644a61994a30fa52bc95d095d295649d84a11249293e0e68250949b134c31948a39146303a524d09d082e133a521c53b0af528d60e7857c899f113426a816d01f6133a4d7c0c505b9257605b925291f3157c2ab4801897600d21dcc359008e0ee23ecd27717c51e1600a82568eff007c40042e1822e0b8238dc4dd0d5211b41a98a268d53113c51346958a6e1a52285c50b032e133a34ac535144d197e1f893e507e913e65cb848f17150f1e5fb815686870674067430f81f605c2004c0090c0a0c3c5db83c7149e15841a1811c887f06842548a42878f0c3c004860520ee2eda187c5670012180418787db0abe43641e38bb304021794937843f16761c6c57e8a5d1b163c0432a883925f6046221fc55f00120f1c100926f061e159c86c8917176610fc3ed81a109f2195432f8a5d021e2034518465f99fa2bf227cc567176617947808a42897f44b49f4849d8276257221fc561137a159c4d083c7801218043ed855f040249c48dc91050e5e14cc97f9151006a438403c8277076a015c10f42e1821e00d2004c561001230ec2b08009180a26f43028bb7061e0b841e38943093a10fc34a8c18887f15841e3861f09a610fc9488a76887f15846028943093a17a46c58b22878f1f6c2af808102ae04d41e3842b21550f1e183829105090b862b08b7105c23064276940b16450d0e9df8a1685c318145db8561194e2fac665908482a70a5c14240098bfe159c18787db02a610fc4d78b971816080493883430bca2c3438d892f14d20f1c8608bd70dba0b843518bf502be00240bd8bbf012e383a23cc4d30a5e14a427c842a887f17a40a985ff0ace0c3c30287db0abe080421f84bf17662bf451a8d8b14ba0a8c38d865f08f22e8232fc61f275a4a9a25fc2010bfe1f6c2af92710e361aa425f865f0f0a29b43bf8a3e8f0b1e1424e893711f21dfe0af877e8f0b1e14179933314c22c523c2c2010bd217fc16c829b1b19197e2f48a7d12922ca424e8d8a897f17fc4e188b51362127427684790cbe160c25f46a98fb617fc10092710e3617a417084f70d520bcc3c28a65111e1c942ce87d88f0b1e144d5c49d091e24923c2d14526662c1a354c4d30c3e08042ff941905b223fc1b9852d0b8a016427c84ca89ef29f45f88949078e2ca221fc56706862ecc57e843f174229343bf443f861e0d0c2ff82010abe4eb45c0855726e613dc14186a8868717fc10081310fb6157c938843f010217542e785c1145208820a9c567061e054c4d78b9716b6302c1a1892f034229ac5348cfd16190d0e531834282a7159c18781531766268459d878513562e84276940b15f926ae26989aa8f0b159c3028784935708042af93ad0c3e159c2ff8131194e2e2c2ef8cc9173e0154427816c8eff1674697447989da111c16c82dd05e6049423c431d86a2289a0a9c30f02a60d0c18e8b77120e2d8c24e869589da3b7218ec153061e0d0c18e849d129224dc52b88f8863b1dfc3b586ff063a0bcc52a431d94920c744e181a112910d0e93882010bfe1f6c2af80810262215c110804506860a649419376868717fc5334153840217fc1878a6314d6329c1708a6502a62d3a170c4d30c3e177c665881101f64ac4299834282a724944d58bf103421274823920714921da414d82f30d2a0b84092815294d708042ff82a305ba29540cc831105064412531d271040217fc3ed855f010208845318131101a3b4a533c27504ee4fda098c2ab0261298e30f85df089a04345144a6189da1dca52bc4ed0b5637ba52ac5ff26e9293e5829084949343143b586ff209a1a062d2831a861f1a041878e688d030c3c2b38baf14920c3c100855f2372441447f868112a129261878567175e08042ff830f0fb6157c938871b18562c945248a79128a0a7ca1d8c3e8e370a8c38d8a4b81f20b72524c08123c6215a522d0e725a121e62d4859d24050c3e302830f14962eda21fc55f23710c3e21f8a4b061d1c6e4069348887f21e4524843f277e158430287db0abe1c6c61d8a7716460a4c2f2829f2642250c040822503c6076c3d386e521091c6e2ef861d0fb6157c2ff8533040249c438d443f90f229243028a4b087d1c6e149871b21ce011243cc55f10f2291418748798abe29249df8561148a21e45f54a4b8abe2912524c55f0ac230a4522c2010a66) (ReplayFast.packedGroup 6 0x4d8c1518b9c9a6314d42ab92730689347e15185ff02aa0b7268bc5ff05b12ffe44d855c935f0a8c2ff82d906120a8c2ff89ae972702e405b80ed062a0a12422c2ed0bc22ffa2a8c551172621145d54d0f844650041944d0da8060ca2675c1b50651260610b9254928b1e8c840439f882614a21c8c94513020e7c1c88e3c99a7045c0414ccf8c864fca65cd3f3014924c665c84ad092624c265cc93f0936300265bc2ed16624c741a9810f195f2d742744cad995a39041c18e3e995b0e2c70a41ef83722f540f74ca98bae0d12651c5350a6e0b825ffcbdb0bfe4ac2412c8251f6d2b4e49f812715a51aae4e08b2715b21aac60e4be585da009c321929f27fe084c3034ba7819a466a5c6c19d276a033418a423b94f22dcc5c6823a973b0afc029906a965b17f457f8485057e115c5964b8da1e230f2278cfc91ea215147f1423b96e613c411d8b8d18792e669a4821326b52e3608a82ed0c8235ac86492550f7e181c4d5c9ab17322e342458ba6935726ac890848d17fd26ae87b8be4847730f411d8688904b390c1c08fc284770bb485385cd02224954320814927e633a410a820b042e07740528f8d06523d2c7218e85104a08ec7bc44f196e630f43208b9d039613c471b85fb05464d2432091df0612082c4d749459faa39041cc8fb489e319045ce81cb26c60bb456b89ab128a13c46034b9d8c82419c50c82ed052607845ce8b1299374a0c2934c8d991a2d3a258c4b1093224ba647c081085a0ec2646c48f16b5225668689ad11293226252914496ff2dfc56b4c81a3862ae263ac3011a8d2dfe2f5815d16fd31a620984868a97152c4b04c6588964c72570cbf1091e302a27ccae109f1315e8568a509897168494349eb834627aa5e8c33517a1311e2e68afe986b19fc10d4c3384e608124dac25104b219fc9b3423d936a46248858b6881a7034c11e4c278ada46e22fac5e90be9305626992e89603038c58041b181c606c2609c0db18ad2a4e2348a92863b1f1c18e4bfb8c3a1b4246ec4fd0a4d0cf619e88dc8797135c1e54be1859a50aa5eed3d90af52e1e26b8b8697b70a8c896423d808208f25ecc03f20fd2f461c38e4896ab00f468f4a0181c2420a4fcc185182527ce26b8dc2800b09b400241b1830a06c23b6c76d13f126d64c988b5035626d24c3cfbb1f8e0dec7ea476d93e61db42558a008a0301545894279943209e41edcce903c20a4c1ed8987050909e613c8a1905e22f2c40381e1176a33a42eb85cd0bb204549df8bd916aa2f445ed91550a012f6e2f285eb15b52f4623f848509fa13ec8548bd1019d2f6650c93bf124e09e408882f11796201c5a6811517b62f64280c15d0a012f6e2b68081069e0ed25e8c1ff051e086a5dac0a11c152ea600f80a300aa45fa3f1d2e106891e967fb8e5507023fb213cca1903c21e942b687e3052609e45cec04d008e50fc10d4b9b8526045c13c47e394322f2c3f18b8e972b17f42eb855c971f07841788ce9054a2c4c0518b8b84b2095c14782408a03140430447e394322f2c5c78b8a84f307841ed82790fc52e3e225880719d20d2c5ae4b8b94324efc0ae892716ff182c280c75f0ed6412437f85010b42276c31c8c3e8fc733a40f0821b1b8a020c3f180b91bd1292626783d90196048c52447a596fe28645e5880703c20bc43d24b8980aa0d923d2cce90f4a007c58947a585e217849fd87a510912dfe50c8bcb100e33a408b85d9069621225b3c5fd08964a8a5b2c43f19ad24a625284b11251258e05f896296c30a8c2ff820105ba178409d926710192d7e24c84a517b92d7615282e096ab15b42fe941121552d4e20a9214969b21245a94b3185da176422888f9889e13a221fc35105c10d9e149822484e307ec10e822103a209c403f829882bb05740048ad6846349e493d415d82ba08c48f6851d1cd20d9c2af85a9166223e21b3c55f23da2d34118c15d1cd20d9c21f823114a910fe1b38e6904620d9c5f68c2b137e25140d18c8f19190d9e73483670bd6157c5f689bf128a10fc5988b7296a7216401784e8843f0bb450c81e10526087a5a8c08107712d365e5842d06aa0eba5a1c5fd280d2cc650c82ed0bc207841498ce927f609424d5c82917950d9e1b391ec8c0f01941dcd1310332055a1b3cbcb085a0d9a118c15d23da08c41b3c0810fb6157c5e58a1919d20a94088914d10b108c68f6823102b9099e14981e127ad08c62f087db0abe2f2c50c82f103c233a42ec85d7054a0a9c9fd8111006a095c1a783670689057653c8b4323da05742af82310772099c1aa8bca82bb057473444f78c8614ba0aecb3100122d345a1823123da1f6c2af860713560ebc1db85fd02ba0d3c025807f0e5e00d422b915709c213ec27e80cf03fe155c2c1918d09ee48d436a4b4d8abe47b411890aa96972fb42478c06966345145f647378c862e8a0aec15d076e17f45988736968747b459e8bcb160a30ac2d4859d168508c61188a18968f0bbc1498026968730fc9018c06952f068c28f41338bfa04ca47cc5ab18562dcc4df8c07092a3c72099c7db0abe4994397834f06ae00d409988f4846323e48f6842d167a0d542af83b5010208c247cc8f9152d2d0607c815691f32d048f68bcb11f208c61aa84dd0dca332c2278451046245fa47cc4270fb61b94086844f008a1f6c51381fb1bb2494447c4b41a3da)) (q (ReplayFast.packedGroup 6 0xa941348291052e0b841028be907a20f3421c8390864f223c1af861d00ca17840f281dd1726088c35a8d0d05462094087809508062cc42ed82d1064e11b2686c223109750041424825904a023c05980c1013e10e41c8884a904b043c59882e108060d1235ac88f172607741af836700ca0bb442b87e516620b845f483d1079a209435a4be98a660d125c9c35f172601940ee81e5012a0b841e8888f079a0a5c21c8391022a1a241488be90062262a5f4c98104d12e4e148820703ba07941af8065135e1f9459882e10a720d124d7c115135e043c4c5c2431b850d9e0f083668d131a24447c35f0c3a01942f08b9300aa2fa49dd888f021e4d2484487e50bb217341528cb7109e15c4686898a9a3f140c48e892b206134361498c5d19c7153410d488f972601941af8be9022a223c3f281dd05c20cec59885710c3a178415d854918b92fa61768b9300ca0d7c30e846b19c52f9e1ce83871d252e6e6568de8923b108c48e4b9380ca2e4c5cd934921121f942ec8269196e335c21a8e5a97372e4c032811503c2223c3f28b31196e335c21a8df69727382492a4981840226ba498ce5b04d1092e1258330911f15c410589ae908b08ec394435f908a286211dc23b06bd2116032811517351d3e235835310660b8211dd20f1261027e26e83f680cb0bb42f080650c3a027c11d934921121f942ec85cd0bae0a9c15280470e9e2e4c4c08845111e243c19d83cd07a210e41348bb70ae225c482a802705224b6c6e1488f813e2114176823b0bc242242eb80650c3a17344c0934917261f94152874f0a7e223c19d83cd07a20f5421c826912de0a1401382f30d2e4ed482a857b17ce160c2af82111fa237b4303864d1f0525be10c820d21d5223e422823b0bc242242eb80650c3a17342ec890e908b0bb411d809f0bc242242eb804700ca18742e68aad13024d245c987e5054a1d3c85482a70bb20a4c5a39123050a41546a48c5305e64d944719029171a09a42c1884512de223c30384230ace42fa447d0331d96407c2b38477181121162af8fd11fb2181e21190bf24161824874876117d21c9c447423b813e019417680490426082410b81e1236a181c69a868914ea02e405b80bb01de0a1419889110c520fe411d861d0a66211418a423b976e16647b59025047640e25f3c96f12e2159c544cbe71881181e04f81e1236a019430389f68f7f02541e68b4c8c0f0bb410980271302415410b8607176e1efc21a835d12e11efe10b89810c0e2edc1768213004e415403d804911c625c41b1833b07ea18a43df48e3887a030420a90291699181e1768213004e260482a81e103ba08240248d1f0fca2d34303843506ba37ba303c533079a0b4e15a82390afd027e04f82d305da181c544934927d20894471857095130b4c0f281e114ea1d444fb4825886a333c21c475195122092303c09f05a6019417686072112089410d85cd1626153402691230ea1181e16981e503c229d430389f694eb0d8c018811a8c0f396c16980650a66187442291f51222181c5fd835d104a2e12303c1e103ca0b4c8fa891100ca14cc30e82ed013e34ec2f0843506624d4c45a8aad0236172c01880fb06c64d949d8933d0a0629d204fc2d300ca0bb4148809f26924fa428090890b9a175c3038205044249542b846078fca0a4414b91f5122209a41bf8e5b041e34345ff8bfb210d027e16986071222027c3944d0f85ea155a04fc215040e01941698607013e0a4414b8d3b26a624646878bfb1c52148a687d35312323434687491995ee2462687c2150a4529d64958a749a1b22a481588fb18b92f965f285430a8a3f225f2cf450a823d4235ac39113ed181e10a8688813f085410382d31c6e26bc488809e85a70b4c9a486070d69238e32091f51a19181e032811105a642242eb82a7054a0a4c96d832526921f9442488e304d2181c70a8e5a91c70b4c92a4325909e15fa169c1dd05da238c1698027064a415435a82ed03ba0c9442b809e864b190471b91f51a1d0b4e5f2820711c60aec1698643064a4154719913111523652719cd17013d0b4e5a0815705220a5c0f081dd02220194176832b03321a5c1698bfb146e13dc29384d31b26370c2c6850c946f10e420a88fb018228da169c2bb0bc2019430e815705da0cac1dc82d327ce2f9447181e120aa0dfc4fb4e29887210542ab4be583c22f944fb4e1d81be48ea5f2c06517ca0bb408888e31c6e1f945a685231c2b10d4815902891c707840ee8065042a38249dd85710c3a0a1435a88e31c171a5c2bf4e09842a362a6fbce5b13ed37be7e88fc306f63eda6f6cf631ebe0dec7b34de99f863b247214de5a3c20f349b74b8595ee2e126f0d1090af5376613e82389b87364c82f91090a7241e26cac52304d1364e2bd857d012a100a6c5c2ed0c820cc26c3c055155935be02a83629adb42241528d0c87d30fa41ae497b81aa445211dc5471791087e7d68ebb05863d32032c21f05da260411d802704322d1c0328a22847708ec10f89ab12f626064c08688843f087c11dc317055e08ea4bdc97b1fb5351e1dc832a847735b411d49778062007c08d406585da25dc60b8b9302ba18141488fdb20aa190c0328d47062925de0ae860505da084c01389768d6b0ee414241d98d6a07626b6c60504f215c235fc6bf0a51351e5d3819d0a4e4eac2944d3b85da) (q (ReplayFast.packedGroup 6 0x3246a189fd0eda08b43d6476d895e1db494447cf823618a43e787e38a12121a3e7c031019202dc8798d4313fa1eb41d38f6d090e12bc6f092608f5b45fc3b6cf6d1bc11d6600f82e106a21bca0a5ce471e1e052c75e474f88760eda368cb8713f9092e50c8759049516260f887e50b1220340f080f903ba07941708291042a084c00f83b5076e0d941f0881302d608a69a982288cf7228c8b78ae88b1307c410a821303ca007c018811b0aa70d441da435f806226b42ab8d310fc610541e6843a83e3007c844835f05da4d243f281f100f217641988b130c522c6423643f3847237821cac33b07a210ec1d7435fa11207c414985d7054a25bc148823900c907c600f908926920a940f88225043615b442542059b2628620f8c1f1003e0bb41028501076908169a48291040a422415285d70bb21f9400f82e116320ecc9c283450eea10541e68d56864b0eec125ca11142628745018c95143508a645e88a7117e232c464865d11a507c61499089054a0a4411c801f0ada175c032cde11431018e90c860a803f07c4031801f00ca0bb4667930d022a009c109820d04320a445cc908921521f949a893e109fa28aa0f8c5d30c42007c844821303e1018e00f806508de0bb42f0806305824d249e682a30c02084c10482851b164f1416e8083042e2c2409d81dd016602ec27488ad0e262d844cf8dbb0a722edc114824b205a169c7cd424b84960dec5d7424b9ec240546cf901c845340d47b4902f1b3e4082031c06300ca0bb40f082931ad60a1411491a526d62e9c5da8af90fdd018e032801f064a085c03181dd0426012417683310c52092c2fe8bb704d20d7c08a807b02aa007c0248065090e41941ca835d272212ba1cac76d12e10d7e2fe91b5161209a45db898706be0fd43a7939086bf09a45db8fd5123a4f045e3424b803e0c94024844900ca07744e5824b003e0c94024844900ca07744e58213050a25d4242432580ca35ac84485cd0bb201941148325043a0a1418ac27f0e2a122418a4325a112007c02385cd0bb201940768083049705542424229a112007c0328211043215c45ca828505062be418a41b5806217f495140638bf21ff200fc2ed0452190c00f85d3057e092c67581b5003e0bb42e982bf00ca08a4880861d0b9e171c148821524e616242a98bb6803f08a4031801f0452190c03282ed0bc2337c9ad860105464d241768b9d040e0b7200fc01f03c208a4031844904520e5419286d106b90c9600f8449042a0bb4114864300ca44043d684db06fe2e1200fc22900c60a4c0328291064a007c0ab813706bd007e1148325003e28621cac643196e0e5200fc065163e4bac84485d70b9a176432185e117f60e54556801f174e0f5c487439589b20e52192c2ed004608a60558324836b026433d81b5040e08a2192c0651ad60c949df83f2897f222441243f391260c94032860105464f349a4889905da17840ee89ff15ba0fcc5318bdb027212fc319c08f012a1f3a25fc601139612121f9c0650c020a8c17685e1279a2b749a481dd097e18cc12583f3140e1c4a1f9c095016603049d583f2940f17545378402897f18a49d888330f7e12fa4ffc32500ca0a8c9e6889909ba33740878a19135320cc2014893864a4d24032889316c10e461768d6c864b27fc3f2832511320bb41c882bf03ba15c468682ed07220afc5db8571140e33a414b805305da26a2503cb491fb50e4615285711a1a019415385cd0bb24a8c08882ed0722078414b89a99352238c50c49a98ae236521c8ca07052215c4102432580ca226419281dd03ca17f42f082bb139626a40859406864b019413485fd05da42242ec85d7054e0a949518111169a11fc1e5905915fe0a4414992db15960e449c2832521c12b2e56583251cb52bfe10d828503fe067418a4acb8522083c870888e93ff22643f28cb687230e44134489980ca35ac4ff88990ae227fc9df84350a4627da44cc2ed26920a8c032820116c24f148dd8b9d0d6a09e444c42c39d6e3ea41618f4893ff27fc6b5806493ff27fc21a85710a462e12102d08904420a9410249ff93fe1f940328ca310ca17f408a8afe940f422410d82a5109527fe21a835d126125165d38284897f0a8c2f084be911f17f44d6855c8f472f9c74a414f81ee053a1cac52f0a5203c463c40c782ea031a1bfc37f0f460e544a242e5911e0b941c083931fe1223e7f38e4b070e3f92412c61d0a661e623bfcdbd12411ad630e853310c91a264ff8a07094e23421b3c03106c50d7e9a48314809f0f7404c912521da013a193c1d1002e1572172ce4d06f6393a032c065022a0bb41728cd30166043c1938033054a13a2193c065022a0b9466980b7052e02cc14280b905c20c541768065022a0b9466982970662333c6c5823b0c421784151877f0e510b961af8065111e1a241b3832700aa0b940879349211208943f282a5109209a496d8291052e0d4c41242e5864e0d7c03281dd0d6a0b945fd874e8d6b223c032832703ba26bc35a822306ce0d7c08a82e10a722e4c6868acb17d3350c2bf4b93806218742f082a3115a0b4414249af812a0cec17046b58d1201941af888f064e0a4414b86b50fca077402a82e106a600c41348243104b148c8438a368d6b0a4410381dd064e01541af89af00c90c9e447868906be019419393492112089411087e50bb2) (ReplayFast.packedGroup 6 0x7c4186910112c209a43fd8b17103a4d4c472881f976e15c472a8ff70716401240ec95517a6421c29347fb86a632ba3d4c24304451e7e1c08f068f17421c21c80cd047228da2abc50d0a5506d60f881b50166258c986938b06830bfc06080bd0a120d049228e050ff6207c40e882c86831e2c3cf87a90f1a1e0c32e879c836b155c1a081b5171e2f2a1a0c55719d207842ec8341054a06d408b82e106961bac42991f3136a0a3c9b6824104ad214e2ec834b086a311c46446eba3b2133a328cb9d0c27311c9b145bf96fe2532127c30d0b1616fc328861302ea093a2abca19036b07c40da8ce903c217642e682a70682155c28086eb26a6245c9a988e5061a17342ec92a31cb6248c4298b8708691baea0393628aaf06d467485d9054a0b8445681e10b9a0d040f8830d054e501c0a1850311464d4c8f9861911ca24ac4da88531c2a083c78a821f11d50d069868dc5045303b412c41b58aae07944fe83410452046c07f80fb26ca2e740da81e5023603fc0f8830d08aa248c3758b09113111562fc9406836b08a45a481f10aae07740f289fd06822e7408d80ff01f64d9439481b508aa228a1a0c849047e0d02375c92303ca29d40f8830d0dd60b1c7d546eba3e6077472d930d042e02e405d861904721664375445583e24c341098209253222f20dac5e1036a212441241b5969211540da87288b133ebc7d283851f5108a62ab81dd05c2162411448c98062050c11d935312320d2c68f42298062050c29c81dd03e20c34114930d0426085c10480b9117a22fc2fb8558917f14e41f948bd8476490c4018a9e915b00c426a83d502d908a6018814308ae08a2451c30d047622669a9889391ca214a2c4c1f10aae07740f2858890db032405b82988b130b8429c80310f4e18742f082bb104a176c2fc8269176e15c4436889302964c3407780b9017608e42cc8589135e261a449c30d11ca08f478d4885927a2422436c13f016e22a466985228fcb39441c08ff28aaf155c589804703e20c343f2936312464d4c472823d1e2d214e281892b20051f962ab8b13008e07c415f82a50bae17342ec80fd0fca02dc429485f85324afa3f2c7e510a704fc24247e58192032c11c82990af6089410d854d0b311d262bd86ab8d0a086a2abc2bf054a045c2ab80b904720d044fe455783e20afc15282e108ae0c3435588e50aae1c4e281892b1f591aae2ab8cd30b674d8c9a94557988e0afa245ca7f0b2d0f6e27083da88af0f5426743db8d562fba1afc8cd13ca280c5088a130b6625621a0c5d70f9a21220f8c1f1003e1cdc5a389fc865f0f2c26b832f00690ca62b28fe083e307c41ed81f114310c962eb85cd0ada0bb45a983b685db15b49c242678ac230ea0f8c1f105da099c0858c1703ba007c406811502220c941a08035012602fc3ed835f1fb615b4194435f90a6217c442848b10d90d061768267182e07749df801f03e202041a0835f0d0a1a5c389822286bf099c29c93bf0f9a27f21a0c53924e20a441218de08653092c9bc432583e20bb4133810b182e077415193bf0c3a044400f85e127964b1434b84570aad099e0f8811105da1f945a685390066007c040826703c20c941a083290d2e2e9c3e68a7f1c160cec1d8434181020d02192c2670e920aec0f081f102220bb43f28b4d0c3a007c04085e10c820c9419d8db70eae180a1a0c53905220a5c1038215048622642bf833b06820d7c1d94749857607c408882ed0fca2d34018861d0bc21d240f081f102220bb43f28b4d0a7200cc00f8081064a1efc19d88930761226601880330522262a133c01f03e2020417688990526099c4bf821a91331f9484485cd0bb207c408882ed169a14e4019861d003e02042f0890f0f7e0cec1da83b10ada224e54083f287230f5457241f18722078450c81f1072207845fd89fc831f063c775487188560eda1c8c1f10c860bb400f85e12112305c2ec85d30b9a175c1528cb316ca2ab403c8391052621c21c8c2ed182e007c9ea839090e30bb460b81f11966007c2f090890bae17641528b650b9a174c556807905224b6c6c3806503e2007c2b683b3109710b44fe47fd8bae173498b47cf8a061ff2389c2150509165e1d782170761155e1258535a6f21c4a22bcc27040215b42ab85350a6641e42cb424b8a72364c83c859883e307c40f0824b0f9e077417682bb173a115c4388697060e007c40689051302212c44982dd0b920192449c1f104163f6a438c1f105ae081c142480d8ade38da3e7c24b08ae07c415d801f0bc21f3c1aa86e50b9617442ea8a45041648ba3e6c3cd0afd115e12581f105760bb44068b9d05da2f6c22b87cc9097002450d480d83e2078400f876d960a27f23acc4a91281162629c8580864b14e42bc857f04fa2fa2145d1390995092e2c481f103ca0bb43ac876d02360a2c3b683250b12362c4a281f103ba07841428697133e092a192c1f103ca1db408d87590b120bb4192828b928a0cc4314828b276a0a12192c76d0eb2007c43889050a060c943feca891fb10c9613c876d03e2007c43881e1064a1f8e29982b517d11db62c487e503e2077400f82ed16620b841a8846d0c520cc23acc1f103ca07743f282ed0b120cc43148759003e078415d8b9d165a1db43e78b8714311f3e0f887ad83c227f23b6c11b00620cc431489450f9e343403f87e3236a)))) (q (q (ReplayFast.packedGroup 6 0x4445a682a50722276c1878081061a052429f856d27ae0bb49b68de500d60fbe73f8e3b1e4a3e947d3803f266d01ae77b8f1b1caa01ac748434f83e20d3c5bf8bcc869f07c4005807503c2045413489db06ba058c2878ce9054a0c340888807169a0e4418784df07de0c3c1a7826913b60d7418682950c0e31741e8896f08720b92303c29513b6163421c83db0a4d137e0a48571176e2adc2338f391dee3fb4053815500863a4478d8189271d0d3e13489db06ba0c341a783ef84b2314c33c82e4869f175c2e6834f0aba083c9c2434fa6da0a544ed835d0a1e0c340a4858d05ea10e40be88dd09f23fa47478f351b123c5c0218aec83ab4dbc12841638016044403a84df100e2d3467482a50bae174c2ec81e103e20c340a482af0c8a4c2c0b1837901020d3c1f38b7f0c0e4b3c17685651e763fbc72b804303a90f9e1a785d70bb21efc1a2416380ea33a42e984df03e21914985800b0222201c5a682a50b7e078408a830d13b6058c5bf865107ce0fbc5c543e7854a175c2ec81e10c0e0f9c329c571176e26421f3c5d70bb207849668b95068a0f9ca1f4651a0aa140c54490028c0f229412b83e70689058e0f8800b00ea078408a811109be09a44ed8ce90ba619149858807169a0a942df8bb50bae17342ec830d0f7e40a44718583068a0fbc12c816319f215c45db847f2012400482a860682c709a44ed85cd0bb20c3417a896f049e058c82a46338aca1644309cf3b1cae00ec0eac0710cc6194c0ea8cdb03763d7433f8f7e89bf2f2c005811100ea201c5a681e1022a33a42eb85d30bb207c4322930b09be0f542bc86130c662484065841b02461342319c0810af216342b68ab70e9d184e67485d70ba607c4322930b09be0f542ec835d068901d6005807513fa28640dac11502221efc38b81b5169a077429c850087232d3422d80310721165e55d92bb05ee0bf454240a58ada02049eb80a5044101d603a8a1888cf0894619822080eb01d4005846713fa0afe2cb81b58c3a0afc08885d90b9a175c0da446788ce002c0f884e9810215bca04935509d244c2233c1f1072a27f4005846703ca07743df85010a7214cc42c810b0497024c05f824a8ba307c44e845bf865e0f2c01488588b2f18740f281dd0bc21efc28085d70b9214e49f3863310b114062bf8dd90af1119e15f85d70b9a174c2ec800b0222119c4fe81b51445119e0f88b7f13fa06d62f087bf121d01d608a800b80ea06d4005859703c21404589804d1c1e247c03a800b0b2e0784589807908ce33a22cbc8cd0016165c0f8830d036a01d432889d1248a085c18685be84cf099c62045bf93fa10b47128fae8b2f002c03a8501162601340da8e0f13f916064828faa8287050c477890b129e22e44c1893e8903068c0d08b6c836b12040f081f113a206d2274c0c910da164a240c00b162601d403c81f1090223940da4481857e119e3099352836b0c340da43df918a3eaa153c0c9016e217a005c075054e07740f2800b07be1f1c06080bd03c21db4286884b0a4d0f7e3d38b64868317549bc87a6836b08f478141438ee624344dd8c8b11e1002e0f880750bc2002c2e585d108ce38641ef400b83e20c3403a82a703c206d41048481042e01fc0ee86e50016050c3ed89d11f5d050e0878143061a0b841a88cc908da140c314906709d22dfc2df92cf15120d0478c9003092e22c2274c30f033e13a2005c1f1061a01d415381b5021e085c0f281dd162e4d5400582e120f2024c04a80bd017e1f6c17f87c70a1216647d790710b02214a005c07f06a2165c0058c69087506d615381e503c207740f881b505c21e9c389c34b13f913a62f082e10c3a14e468792bc872b2dfc51142a780ea0afc08785d90b9a0a94274839509b22d9405e80c10f8e4e1c1538528872b01d415f84e9072a201c58c439580ea0afc2ec84e903e2175c62393630e261b94629875d00fe0a9440391a504ae0b841478241072a0d123aec21904b11c4e18681b526a62c644728cc90e25162e49f81a7121513a603a82bf0903176437289fc8683140c6008a8915a63b0a139d2431e6a3a3c7ab8f971b121d720dac30d0f8e0d02052c273053101d60da80a5261a371403a80ef09022c4c0f08a7520d227f2240c1b5014a4c340778527017601d405b80b30902077417087a706961eb2240c2bf021e17642e6884906961bac153d2a30a1902a63998fb0814b02940f8830d27160bfc048935311ca1e343c188750f3902960f8830d036a02a40528ce903c217642e682a70ff6276c7d592a3122102960548977036a35bc052863f214a171c41640a583e20c34054865126a623942c5893104d225dc0da85e113fa029400d84e90bb212043f28fe8814b10c408d80a501fe03ec45a8d890903244482d848090a72dfc967482d93fa207e26d8d18903b187c526429b8b222dfc96785651f6102a60da80a903c20a6c3fdc63f27fd0a6e0f881b5015233a42ec85cd022e1364236940726c64d4c0f082a505c20d2c37582a7109e175c14d85bf04d223941868bdd0af2089c2c1881d0a4e13843fd890b11fa47dc4a7481d98e6421c44d82588ff712c412742d3995a093e7fe8e51070e3fca054c1b509b2043c416846d022e1fec1b0833b067e277c0f8881d26c64d4c054824f1a3223941868269103e0b4c2df482d8bb223e240ec10f036a) (ReplayFast.packedGroup 6 0x84410c909304e615cc1be8fa48ae73f947f78f331d1a3bc47a98f1300c21d0a172c095008e07842b981f70106042c3ae8035047e1e2a0e7c9d1061a0b943ba85d30afa1a1494d81ce8ba7174c20a853b12411dd618689d105ca174420887750b9242923bac57b0e9e1a1421c80f104351d3e2bd86850f06086a2e8c57303ee174a2dfc1fb03e20c342df85d1053507de8f0910903ee07422e8c5d100160bc41edc35d07b635ba2e8c1fb0ae2174233cc5db0d42180c60a877e8ba307ec176800b05e207c408b8115081228c4233819f0cfe290a2dfc1fb03e215c45db830d13b63fb47fb837d200907ee0f881fb16fe0bb42c4800b05e2288a2b5cb7f114115260778c790a511026318862b022a16fa0fdc00b057a15240f8800b05da1624134853311120c34178863113b619e411f8d6f0ad6042c0888035081207ec3b9821b236a42a4673830f1f5606247d2837d1e663a347a98bd91f2915ae299876d0ba207fc34287730ad517463b6874f0f19155e06485568a93002c31586250c620bc417682b9057a07c42f08115022e1dd420481fb0a920c343cf85d10f49152608b811503e217843c684690a9231741f0852e8f4b277c7d1479f8016045415e81170bc2189417882b90eea07ec20481f10c620d1c4fe878d8ee61db410d47758a6622243d385490af61a1411c92db01724a5a2a4c54f0a9228c2176c00b057a0bb238bd2e314ad0c961b08e59109e14e419246ab8ba60fcc2bd92dd0d5515ae1a7857a85db0bb400582f114310bb63c682ed001618c433c883303e20bc43cf810b0222100c3ba800b0cf215ac0f8863105e20bb43c6879f0222042c38b821b10da051c0ab479fa6c6248c4bb8b870f3a4d4c6b7876c8f3b0c34449478d85da15ac005867903e20bc408a8117021e28649b1863110660c342018717146227443c68b09010608640f08ab48f1b086c9a992dd05322574078819305a624523c1d2dd0ee50bb6005862b1af60bb23b6d1b516120fe2176c1f100160bc41ca876d05d91c5e33f871685db15ac00586310cf220cc0f8830d05e209a42b88bb713b61e0c085811108061dd40cf82ed044a1e942bc80f11dc91e0e5a490048edb15ac33c81f100160c3431581150396045c0878571146219fc38b8b7f0b224b3c32947178c6226a46c982811bc115ae0f8800b0c56505c38b876d061a41542b54775a36a01ec3ba823f1add1dd6318934d07f11db60f8800b061a0bc408a823b13a23eaa38bc1f1001618aca0b82b90c6219e418682f10c4a1c5c4ed83950bfa17849f381f10eda044425f840903f61dcc10d91b500f60fe41fb88a911f51dce608829901e20fe23b6cb491f551c5e15c86b50e2d1d768ce875d1fce0e0c7f2475d86fa0e3c7f8424b8496100a3a7d2dd04351c5e5bf82b90c4a219408b810f114226b2350c0cd0176378414c81c7043519e600582f113f9174600582f10ba119467ed8f0f029a3af2319ce2b0f3e3c12303cbc31f9a08722e9c1e11786217c140821a8b7f2c242974593861a15aa2c4c63f282d15ae4ed8faa8a9b03348bc44e58a8615047aa44df8bb232a21f7c56b22750f9e077843a87b714e411fc23f0f990e4601d8a38864b248406683f2849f1dd41d941e1817202ec2cc40a9875e1054054419f945e166455e859280d701ac58840a988762a0403f87570b3101d62f88639284e1de2035ca9b06022a1c57540679eea3dc47e7400b801601d40f0811519d20a942e681f1061a04440358e190ff6019c2df819f064a164430c89db015207c467489db0b9a1764186824f0722055424289aa872326ac2e685d90721093e0f8824f02aa0864108880324862a8a127c3db226222a412743db8b9a176423f848513ce093a1c8c47f090a279c6564325a3e601aa176ce5520020e1c7fb419f8016044403a8067100e2d3467481e100d61fec5da81f10b9a38642eb85d9061a1efc471902923e62484065841b08fe2bd44ed81931f562ff40b1c4e51f59019e03a81e119d2173403587fb1c322f2c005811100ea07840ea8ce90b9a175c08a806b100e2d348f9867f03e20c341ae843513b618640b1857907aa0f440338c530eb9019e10d82951cb620240cf85030aa23cdc7fa8feb2016019c7ac419f826e263a0b1c5d70bb215d41a2406b80d607c45bf8c3c80d7002c088807503c2058c67485d300d6294c9c38b4d0bae1efc814819f1242106c2148526833f07c4005807503c204540b18ce90ba601ac5298111270e2d341f389db2052175c3e687bf07961a845da830d05ea0c94176834f02aa0f6c0cf434f99c60892176c1e10ba6294c9c38b4d205207c42f083e704d2276c2c185d70f9a089c3df83cb0d4217342ec830d02920914839905b12de11fc176896b164e27046208c1d24b6259a192c1f1061a33a42e98a5302fa160c134811103c24e1c5a685e1022a175c2ec832502aa067c27084fd20b641cc12285890a7e160c186855f0a9a0d3c88b8b5e869f3cd47fe8ffb1e2e3d5c7cb83fd011a39ea192c53f0292055c09b819b0a4e450418682ed16be0fbc82742ed9d1e36245958e5080d701d40f081f1061a002c0a482af069e0de4040806b16fe4b3c3198081064a33a2035c00b069e02040f8807503c204440ea89db00d619fc10d936d06f205241868a3a80d707c4005807519d207841a78163100e)) (q (ReplayFast.packedGroup 6 0x30b211fcbef094630b208dc11b277e002a10ed353123d07ee01d8f6e83ef278c16c41f1a39602620f2c5030edd06d615182dd243e06d20eec403047e00d20d5d16925de132a0cfc321019d046e00582a3023609e450c800b0236067c0878117054618742be8cdc833f28640cf81e503ba07c4125800b0236043c0d580bd12c64de40a092f683570d0438982e0833f0ae40f8824b0016046c30282a3182e045c087862b0c6206ac0fb819f03f602f4060850d0a5208c20cfc1f9033e4b44519821b043a172c11bc3ab08d907ee302800b0572046c1258117021e305c31881ab03ee18ac0f881fb087e15c49078a33081207f41128299250614a20fbc44d199205b419d884f149207e41aa8a328357002c60b86310c4a046c087811704960a8c30281f10afa4de40d581f7046e07e470981d10b9611b43bf80cb19260b7a11bc117021e15f49bc81fb087e0c920fbc6050016046c08b810f182e15f49bc81ab0c6218ac15c824b054611340b6835f0dd607dc6c9823708f208c21afc7c708ae0b82125c1150237002c15181f107b6046a0dac2a305b207c48fe84be833f21b496f91fd11fe074208dca190bc2002c15c819f118e0a8c30e811b03ba079429a8a9d0af9046e0f8800b0572067c4638605182e18c40da835f153a046c4fe8055008e07fc2b8848103fa08820dac6d1033f187400582a303e21784088819f03ba042c0da93cb0a6a258c20141b5833e0af415c81b50fb1067e0058111057218140f88c170216092c2be84e907e607e43ec819f0ae2088410e807b05d913a60fe92dd04361b3410e419f8102067c94e41b5836a27f225fc2dd2152086a13cc5ff040209e430e8533022a384a240c76d0ee608920d5cc170c4a045408b82a3047e0b840fc8e131466172c37241a18356068222ec44d07bf0f3c4f943db8bfe08048dd827905b20664299896313c6324c17a857a872b17a4605437f88362482178d18507e10ae600582a303e2178415c85ff0402345c8dd82790332187429985db12c6278c17a88d68497187408882a30bc24f140fc85350216092a15cc00b001207c4307875f209227b44f28a1d255a285a14dce6d053641020d0c1a112ad0a9e29991a08537089c0ac93fc84e7120413981ab137109ce4858481133109c61aa934e83ff01540268e0e839f14cc2bd86850aa9062632293d0828b15c41bf40a98b1622e2052c7a31c35002e00581cf031205140cf9421010202940f8814901520de418682f1055e0ae415e8055021607fc5bf85910aca4b3c30941ff8b7e15f4350892105da07dc139414580160af40f8800b05e202940e7818901020454274839501520ae402a810b13a20c342df857d00661a840a2892106ca0e9c0fb83cf0af61a1410d886d0a12064c509419f8c6218ac71640a583e2002c315941705e20e5400580a503ca073c0c481150ada02a417887e306760d941f090aa814b073c0f8818900160bc405293d701e250a20c4c1cf033e002c31586310152062402a89770fbe0d920cfc19f03e2073c0c49421061a0a6c00582bd0152073c1ac8355033e07c4005862b0c6206244db942105e218942f082b9021e11a42be86790b7d067e0f8800b0c5618c40e780a9031226dc178819f057a50842b5856d044208940ff886d10e1067e00582bd001606240cf81cf015214cc444856d05e218c4312862b03e2178415c805512ee4fa408d84bf06ca03fc2168b870a020f242ab82390af6153c10e886d1455067e0e794210152002c17881f106a209c42b58b19087e14dc0cf427186a222242998b19087e067e0ee819e8313073c005862b031209c40f8800b061a0bc44e883de84e302a40e7800b05e20d544fe419f8ada07c413882e0815302a40e7800b0c5606262b79066828b067c2bd86850f520882054c00b0152073c17886310c56212c2974143828a14a2054c1f1061a0f6c14d81f1039e002c18682f1015227440a18189010216020c4c3db0286180c054800b057a0ae40e782f10c6218940f885e10312042c08885bf006614ec35085db124211741d885d11d6a355c3a44189a7d24d8c48286ab054e4d4c3ce85d5029f048c14541438152050c8548f6d0016073c0a180a901024fa403f81f105e20f6c15e86310312181c2c9414383e2002c17880a913a20c340a1811107bd050e054800b057a0ae41ed81cf05e218c40f88143021616fc29d86a1124217446c9874f0d0a086c6ab83b0828727449f4811b0d5603e4838935309c223140a140a980160af415c83db039e0de40f882f10c621bcc08b811508da33249b185d506820c3c0a791b500fe06242c981f7013e02a20c4d1b513fa0eb41fc414f861a0624281935311ca1e744958f191d863bd472980db1202053a2dfc24b0d55164e176857b0d0a08722bec53b04950f6e00582f107b628622b9c95d02110f6e00582bd0572073c2b682f10c6218940f885e1111214cc13881fb076a020403c8799120a164a176d2dd053107ee08b8a98839f002c0e782f113ed073e0e782bd0015073e17685bf03f6073c00582f114320bc41ed862b214a1724318862b0a5e14a420989210a0e0f848ec454986d6126c7e141cf80160bc40e78a1885cb493c898427391b2086a0e7c2ed0b7e07ec0f8800b061a0bc4318862b057227440e791b504e60fdc2a48b6e84e746d417290670a52) (q (ReplayFast.packedGroup 6 0x86a02ec15b035243240bf805d052e4c3202ec17f00ba06320fac56b179906362b88bb725263e440f080ef1fc6169c7ea417f80ba0c24160818d0d1615c45db83fb1e9e08847238f0f00be090c06d8f7d01161acc13291ab22f606040bf8ebd02023bb20c6c571044501763218d77060e0c5c38a8685031a37141068211176e3a247878f7d03ea3e4475e825d00ba0604058418d8c8635dc38a8571176e052c466415b8352190c86482c1190e0a1419582910c6214bc29486cb02b6066ca0c82d724564d4c2b88bb70d0a3c3c7238eed03ea3ebc75e8f7d01b603dc0c642399e8a102c7a641f587f616647e3840d1fc507ce16a87a48353432411d831705820c146e28e8503520c1c78580d5108a14fc2ff82010ea63d2c0fa82931f1a097c0f941f5862e0b0411c8f7903ea46ac36787f71f1a08647ed80090f3d06a611d81a90e510c16864823b060a1ca2425c009209d0c160d483090582180c06281230232204402681e4835308047a585ff0ea614fc18b82c11f56506414281a902020a4c96d86bd1dd20c147bc41bd80be06f2399c5030b221ccc2a88fe081cb3e3c0728f8f1ef61d3479645e98bd24652392cc2d187231041258c0919ee1c923fdc7fb188106f60de8265223120b627390b511052076830849523991e0e665831d089a00740e28782901f187c26b916c8eb326143ac4105820a176a403c4170a551fee6168c091382251c61c832119da49023f2c4d9022d1f7e26b83cf02d91aae64b86aa8f9b13ac28cc51919da3d923b7c49f2205077634281fd0bf6429431489950ea637843b792f70ba612ec07c81dc8f7f161461f47ad966a270c5948c2f183e252460581a319991d762ff875c85eb14cc17a43e781760f241f38a348f53378413c8d4304351e9602c909502811e8e2ff8753040213741a585550c0600d23cfca1511a2068c4ad43d787ae0a4c9a543d7819603242cc8a3507ae00cc45f43c185520f021e8c29314350d161e8835106890bd617a855c8f3b002c435479981760f2421484ae8edf18742ea82790bf61774397c5d50bb2291225fc101097e1dd2303c44d002e32949b285d70202433416d4603855603e43b74555803612ec2ec92d0851b002c301424f8102002c2ff8201051a1dfc303856d14e20a5c14885550e5e44149ab824e8f1b108c2c9478b83c22f0a3bac4d50ee9155629985548f0707340ea43c183b60f02178c4dd05e2027a00bcca51d6a4ecc9b2895d032e005a3bfc56d10ad1dd6226828a8ee732941e7837e8edf08048dd476d80a6079a2aac5ff040215b417a85548ebb46ec07c92d08e070f3c8488427124217549b28ca5032e4b8a217c42f0761137e38180b4851b17fc100813124e2011430341f383e60a321e6c019005a0d8c98042e18f4e177c01a82e106a60f3426f475986224ef23a9c02f055207e4968425b84b61b923a7c7a7166d069600583550dca383c64781a48e934d847d742dd8a760b721bfc37f0af10f6e2048e84831f391c2048e8883170f6c9124187830e063c74d4187830e062c75d40e581ca037472047439b8a0fda389c3a708d91bae3218a948d57057c42a46a99fee151c7ad468389ba1aa459b429b85363ad437785830d050f2e29984d70d560f3c1e582b518ba4ecc11a803502d60bd44098aa68da305649b246cd81020a4c177825127ae30d2355c0a306ae339a2a7c7530a9e2762350c053139204622a9c5df0896154c08685fd038a044c01a456b8016297c5e78645168a1a8455980090ad51a8636c906c8d071df48ad4679a0da2b3a120c241171519d611389348caf195c53946458c8a157c30b4657a15a2b3a322cbcf001615ac52f461793fa0bbc14991a48c0f080430346138016297a303c08116b1180e9ad8a9d00ee048221fc643010210fa2fac08101de10e22e9c4bb08da396408c416b803605aa2e8c46f0be914e629c87cc8697113c1a5416b817a05aa2dfc3171279164e2f78dfa8b1713545234581894a125a2b5d1e70ec21b5c8608b028543177c15045578d060dba079c43300fa03ca1cfc39f0a5d153e2c193248483013412045359ac621aa0a7c44d09aa053a280c44b097629bc08c44e9a55e405c16b44bf83364272251c2932315125e4078da30c1112061d58b412725115e3218529050a0674286443f9a8e0b9486a4109879e3ad426b89210836032c08441d7807e390c0eb86750cad10269028b20858f01ac163836b13a50fce318825887cf1054257416182c23e321edc4a10eb109060ea80a7017209021d7c929172212a448d435f8c8620721a0c4d309950c8624b90dc85c3187430b42df816e493216ec23517b90afe40983f8857b286c50984a1140506d62ed81d10f4d046e05b8ffe822f10ac2974111a3462fba087cc2d1382069c5ba410b875e0ed420883e68017002c8f9811a8017042c00593bf1431042e08d800b0bf63864087834105c2002c9df811b0bf6045c08882bf021618c415e89a904f206d208bc5fb05ba4df4680820b0641043e005811b132a0b8426e83410236002c2fd82a30bc220cc0878117022a0b7a1a0c00b253e046e00593bf0236286a0fbc20903ee020a192c0b301050c863158c1685bb002c15181b505ba0af45ce42e180164efc4fe42df8806187470985db03f20d0215cca8f188109e60fc81fd07e5092e6048bef19ea) (ReplayFast.packedGroup 6 0x403645bf8aa23d247a583831e8916de2d38f508aef131c7a3455181de38d42a885771e9516c66a48ed88aef0e2c7a245518aa203bc71a80eb0ffe39da263c1751db203ec26345558fa63b622a8c0ef1c6a3bf42a7c1511e9514f64aa94048a57002c53244bf83364b8a165c2cb110911e61ce89c48817078482f8a6a87f70f8477289df1cb236ca1f3c59105020f5e33f8de082c7058c4cb42e388e20b8a1dbc2f7147d0ed66258814869f13ac43c881c868713ac3b291ac860f002c53c42e386fa375c38786b709690b5e2098342833f002c53e4153803a23a20a0c68b033d008e01a88392529006600580230c3a00641da805c8033008c005801900520462011c023060e2d1c0a080c1012a024c5878a3482832d1c0118309060e190c0a0815302fe28d416b852b08361f5c03d8b0f0b32350c1a742d7946a1054067807b03c21f8c1a7415382822d1c0118309060e054c44d8a3482a7008c184868b02822d1c1838a350836149a0a0c643028205fc297802306122d1c183884713f905060118309060e0a5c34588fb082e149a011c64302a6321c1db814100460a14318829105c60b5c09a868b07ae28d447d880687af226c20d852a85c7024404980950fb615fc47f820f05c61f420a0c00b0c3a01740498029012a02f40a092f70afd0b5e16b92f7283209e21dbc3b7051b358c14643b780160ed63ce811c86cf05fc27b42c58be20b1495990ba867b4cac8e9432983464c1a192c47108ee3b3a191c01906490c3e36f90c0860b3d8c2398eaa85eb151c2068ddc85c30184046840522f50b5612f8e2285a303e440d8a288597052445b85bf03462daa061cf411c763e9473f80c31f61079e0e0800b03cd0a2e2db86750b6109968d687770e4e33d2129c30d013108ee00a863d04b108de3b0875f0e7241242a74221a27a447423b840b11ce3bca0fec03d00da482406d8efe83e72f3c55982fd16890796458892c83bb144c496418780360d9a032c1870bfe063490780651b52090c3019013023a28a43d1856a8353246c4a5836b126506360c391f304761f3c3018810830f2114032811d0bf64294314855502b7404c08c8839149504a626e89fc818f1544132406580ca0804422937d018e083c10884352026475472d89170252404c8ea8cc9023904a621a8e5b0a0615447228f0d1f723f4c7e28e051f1e0c3c02d80db007a01bc1ff82cf1dd619847d680891401031e100884526fa080442285fb03fa07e402e8211041e082c08e901309ba031c09488a925c603140ad804d10720c4416d415b818a096412983f70dee048c8f093bd0516056c9228e050aa218cc31a887c82b724ac7228e8712d22caa094c05d03f20804108820f0416031c08e84dd07f2013454c40c7823a21142fd85dd06b62a4c08c80c70c0e04a2032c201108a4df408e806500ba27f40fc87a7089a177c1ad82010baa083c10881fd0f521ccc72d88a903e61d62094c50305820d6c17080f501f203ec9a98187125639147c78f2d02523aea072c4150b31019603289fc818f0aac84d406589ba07e410085710bf6177c02e901300ca14f42ed84bb1071019610084dd0ae217ec10881fd0582181c1f385030b32077498e8a3513c645a438a913f1dca4d4c0f2892b195a25a4457405d823a031c321805d0bbe136403282430976046407c82d7060e0392032c05d00ca01e4108820904b6185a032c0c700ba07f4321806501cb0c243f24065840207f40fc8643190e1db4032820f076a0d5432283b7085611e440683d7187901963218c87040207f49a580c50d0a0192063c11d00ba031c03c80e524e2080441c875c81cb177c02e80c7101a03940ad820d0e8a0c8c16b415b831a0174063880d01ca177c1218237050a0c2409187750a061fec004815b1fbd063602e80c70bbe01e40fc81fd042208243d3828505960b442ed807f0612033c40680e527de06a41778251234a15dc0c641a987ce07d2072c4dd02fe084c0fa40c780ba031c2ff82010efe15b43a982930442079c00d87fd25a1031e08e80c701ca0a4414b829300ba20342ef824303520c2489f86a103ea13741aa82be83530b5c07c81a884cb39147868f4d1fc23f1406d8004835320343fd811900a61b9432240c781ca0174406820f018e24147ed80090e49031e0728207041e0a4c02e868505220a4c40680c7061206a450d40c7852e0a4c89f880d0522031c25f8064818f1fec18780091f5e3c3c7238f7d1e5e3a2477680db018d019697b8064835319141aa8a8281cb047402e880d01ca0a1418480c50582048c3ba85030352056c39142438b961cba0adc2310f59039608e817f050a017438a82d1059607e41848307101a0c5c091877501ca08943b682ef02b6091c0d480091e1e391c776814b08423a220d4c503151238144a3415b9c620952072c1230eea177c18b820b02b60394177912304a201343d385db0aee07d40c6c8131849039634280e482b7177c9f7815b0bb6191419e8813076103966f085d501ca1b945ab417f8c5235ca072c7130a062ce4072415b8b22140c0ad40e581ca15ac544415b8cf60ca202ec15b06120174100817f031a0a5c10c808300360504877418d82fe056c0d48643060e0cc431886bf0a5d05fe02e81a90c8635dc100815b061217fc0bf829705ea28620bfc6431aee17fc3a982010eda))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac5584001816602dc00085cd013639dc0738007029214f4151804d02b5001e04d8e7701ce38d402d80e91e7e001c7a68efd030a15447a48515001a100400085bf01a202dc91f86610cce1ab468881b31db20a243b8400d8972003402c8ed900fa39dc0ba8efc80fb001c00085d900b2132c26b8631213a134405980fd009a2d5c9ca82bb10920a941ea824080b3000405b8c4e801b3bf42a88f49000e3d34200800101a202dc28a818500b23d040068ea900fa13bc36386af035e05347a5407d800e4c6a02cc0071e9a15447a4805903620c6479f80ed1c6a10dc7a54059800e3d342a88f490a2a10042df80d127421aba006c103030a2f84166846f027e13bc0a486c70d5e06ba003c0010b7e15447a480d1000e3bf417c81fb1e86016471a812d03fa00f433086630cce08bc33786ad01e63b640068cd1263e06bc73b850f01d2046c79f84b90632059c7a080f705a1003603e8e7703f63d0c02c812d001903ce0fd8f430b7e154402c812d1c6a07f4330870100023d2405b810721c61f4c079407d83f63d0c2df855100b204b471a81fd0cc21c0477e80011e9202dc0ba84c71db23d1c08390e30972271a02ccefd000202dc0738e77066607ec7a185511e92039c73b8001000e3bf417c8cd10cda08bc02c8be111764a0c75487951db101662a88f4901ce39dc0fd8f4319a219cc35680ed1e7e00040038efd05f2175c2e685bf01a202dc69b8d391e820a14131831900fa26340d6805909d23aa4093896c83f707ec7a542639e7e3bf47a082851a7d07ee0fd8e3501ce39dc0008efd016e098c199c175189e3b62131c2630002001c77e82f90aa23d2448186af0d8a2c047a242f9830606047a082d197c23aa2131cefd000e00042eb85cd016e34dc69c8149029a016475441fb9dfa15447a481fb1d523d2c7a2825d88ea304a0fdc001000e02dc081814705460aa46d99393099e4a0a096c0070002175c2e680b71a6e34e40a48059280903ce25c89c71e8d001e07980071e8901467a5814d1d51001e0038f4301ce39dc02085511e9211bc98a870b242619bc02840f388de001c7a185511e9238d47a2803d17a1001e2a88f49000e3d2c07981fb1c6a04b40a88efc83f700042e685d9090a00042e685d9059a040c0aa92a2825b03cc23780010b7e15447a48e351dfa145c0968ea902063d1402a8d590d6e12cc22f81e780160482096cefd0b7e04b483d8667247d04b677e818108de16fc2a88f4901a204b439582c100060c3418b81e681e73bf47a0825d1c6a03b402582851e96097471a80ed1e7e0c64130818303f639dc043846f000216fc2a88f49016e02cc28b80f30292053475489551e8a20e403083330aad03ce043897b106a20bc079878e84bb060c0fd8e77010e11bc2df85511e92034402d80391e96145c0a881e7274a1984333913d0e0e1ab417c8dd11a963b642968ea883f715447a480e701d238d479f8efd0632060c20e8f4a83cf145c0a8926b274900062a88f490002001e1ff8f4480033d2c0038e351dfa15447a485170b7e03440008a91274900060fd846f03ce3d0c77e80071c6a00042a88f49016634dc69c803b1e423d146098ea908fa11ec16841fb813639dc2a88f4901d23cfc2db8f4b000e38d477e81510b7e48fc2a88f49013639dc7a580071c6a3bf40a8851701d23cfc00080d10cce1ab40fd93a91e8107ee05d80b725064ed4269852f0c8625420f3cf4b000e38d404d8e771dfa0544006800081373bf40038e3500723d2c00085bf0aa23d2428b93a50cc619ac33786c50b7e15447a480d1016e026c21283fd0aed001e7a285511e920ffc77e8f4b000216fc05b8b010e421c7c8ba92130cde0144003836f08de11d47548155018901460738e771dfa034405b809b00a207060ba84b9020305bc76c405181a202dc04d873d0aed003677e80e91e7e039c71a85511e923d141ff80610b7e034405d80b9007a316c036853f0cc2469c38085a71ea22b242ca8f410306415c1df8f3d0aea3d1a000c5511e923d3400085111e9500067a68f45000239dc77e808700c215447a484010b7e034400689f924f9003600685511e9210042df80511c6a03b479f825d1e7a176c390871f22ea484c33781011e8e0ce43ad8407078611dc76c84b921fa3aa2080c09d1e4207049d340518aa23d2420085bf01a24ebc01c85bf234e181a006cf51001a3cfc076806100a2003479f80ed1c6a15447a484010b7e03442c393af0b7e02dc8ba91a712be4e648d4846f1d52052406240519c6a00e477e80870aa23d242df89f90cc2181a006c5510b4e3d22000cf451e9a15447a480e91e7e00042db80e71c6a15447a48f4d0b7e01440068f4280a3100401e89c4801b3d1c19c8efd030a03a479f80610aa23d2420085bf01a2003479e867d22ea0dbc2388f4a801b01447a380e71c6a15447a4800d0202091c0f341019c6a07ec790400d8aa23d24330911d001a374a000c5511e9210042df80d1152215447a484010b7e03440008424801b14fc0f040019dfa039c71a80610aa23d2420085bf01a21c8438e917504c627e40008771001a0524a028ed906de11bc080426381d23cfc05d826304ba3d4479e85750c060f6401993a68c07039c71a85511e920f943014607a74a3d2a301ce671e85176e2df85511e920344212400180b61c8438e91a713f2) (ReplayFast.packedGroup 6 0x258422f8f43066a3d2c1be80511dfa4b5c7a6901702aa38d401e80db013601b2000c0111cee00040958ea88003010400184db1e96003c7a1837d00a211d40008b97085a3d241f8815b1db203ec3e9852680033d2c23a81250002004473b913f001e3d0c00180511a6e34e424384f509fa00540b7905b1db2056c7a4401180823d2c0078f4306fa000c287805100223d2421680971d5211d45cb848709ea13f40b78efd01b23b6204bc0410006003c04b84db01a20fda020cf4b001e3d0c1be80510002029c73b80d51e8e010475490a91c6a034c8d481070cc211c43808f4d0e7a3bf40cd81c0808303547a384050002029c73b800f1e86010419a8f4b06fa11d457d89390e15035600080a71cee3d2c001850f00a20344754847501aa08e477e80d91c423b6206cc3bd1ba103467a5800f1e860df402890a91c6a46a4330911d1bae3d340cd8efd098e034206acf4b001e3d0c1be80030a1e014423a8afb0e1e41ec35b86c1096a3b642b580fb01cd00467a5800f1e860df4001850f07fe036409684251c6a1c84854917526823aa2007cf4b0006143c0288f45001e3d246398e7700223d1c06f80d51c6a46a4083866708e211d43568f4d1d52066c77e8dd102463b6206ac0df1e8a00447a38405001e3d246398e771e96000c28780510752046c7548efd08ea03540798b9702ea313424384fd0201037e7a280111e8e10140078f4918e639dc043806100aa3d2c001850f00a20e2c1c48e351e9e046c11682171d52002c77e8f2108ea060401f8aed02ea3b6407e90e48023003c7a48f451e9600040088e35071600040078f49002238d419d83e118e639dc7a2805500a246a433386ad0d6e037c22f836481bf3d2c001850f00a21e442598ea908e203e47a687d3029d00461d48ee4801f3d147a5805100020ffc1c180df027e1c8438e91a7001e3d1c0b38e77235238d48548ea91dfa11d40c0801082cf0f94053414f9db2374477e413f9e8a065c7a5400f9e960e0c001850f00a245d48d3875b08de003c71a91a91dfa06bc73b40df9e8a3d2c1c1814f02ce38d406f813f01be3d2c1c183ff19b2000a0b3c45f1e8a3d2c1c183ff083e000c2878051001e2e5c25983ab06aa1cc47a7911d0b5e1d6c1ba8f3f1e8e2f9477192a908c5053e22f8f451e960e0c1ff841f0006143c028846f09661cc4384911d0e421d6c7a3852709ea105c6df8e7701b2109209fc1670e4104b6001850f00a206b2079c18127e211d400886a681a3010402883970e69000e0018169000203441f180a681a304fc06880f31c6a020400640f39cee03cc09f40e780163b4a001c00301ce39da095c0f900164e52001c0d1000642a409f8e3501e70de402887fe81cf0134068800301f2079a001cf4b1d5206c47548f4700a204fc1bc8f450eb61c3c83d8efd030204ac001813f06f21d6c38586b101ce3d0c19b834c81cf05a409f837900a20ea47a58e351e8a04b4754847501e63d1c0738c731ced03ce71a8f451e963aa423a814f01e506c623a8f448023447489e836f002204aa0d7c0e300a2000405383e51e8e0ff45574169827e03440b487dd001905a60b48f43025b034407c812c835b1d049044169868e04fc06881691d5242a41d84169827e05a471a808101a200320b4c12501a201a40ab800c82cf38d4028882682b71a4c98a413f81a23d2c0338f4b027e3d0c0ad800120ca3d241c78efd0a2e2e920adcf4d0c0a3d2c77e813f1e86014428982e31e89053e02883eb07c239dc0838f46827f04fc02a80d103cd04fe0688186825b002c9c940d19e8a3d2c0688f49029e04fc2258f4b01a23d241c1812d00023aa4243848509c218040ad8e35008e020c77e81150a2e327c52d8bab15520c0c14e82c482b7097477e414f82ce04fc2378f4b01a23d241c1812d08be014448a84b302aa1adc6ac8e34827f3d2c0688f49070604b45cb847108ea3d34754819b029e140a096cf4b01a2056c09f8f45076205a4007c475001e04b20b4cf45027e3d0c1bc8f4b01a23d2422f8051262a05a4387413f827e0de47a580d11e9200041aa83ab1c6a3d140d680a71ced06b602891a90cd61b140cbcb011df9056e068813f1e8a2c1423783791e963d2422f80510002029c73b815b1e860eac71a8d5902d31adc25981678a2e3bf20add3150082137a09fcf4f01a216a47a4412d88e211d47a68abf1d5103de2b0894681e7000407b40d181a2000407980f7882210ea079c0f306f203440008f451e96117c7a380f71e9a104c21d40f78672014496b8efc81e710d4068cf451e96117c0288efd01e63d0c98e8cc906fa0cd422592d701a23d34213850502fa065c0cd8ed91d5203dc23a812b0d0e1ac41a440f39dfa3d2c22f805107d60f8473b8f47067203cc08d8e350716041c96b846f097e3d3208dc1550459041e1c580e681e70f847a3840507d639e473b8efd00c23d2c22f80011d5211d407983891e9e03f41c590111c6903f677e8ea900a204340ab821704323c8479f809d0ce219b48a98a010d8216c47a040f388ea0ce402892d70eb614c47a6870f0972104c284907b032e1b0476c40e782d246a2068cf4506fa2e5c23a84711d523d340cd925e8137198c35880b480a3014477e407d823a046407f846c800f1aec003405180a2153c71a8149008e03e402cc00b02310036005811c800f)) (q (ReplayFast.packedGroup 6 0xe7c1fd8219099e115a0e7c641214a172c0d08cd700aa069426c906723ea14bc5979353128506868fa8641214a073c5e481a123ea19048528d7b21924cfc50f8a0d13ae04243c488ce839f2eec99f8a048213065c3208d7b21920b9485285c923ea419c99f84db021208ac10c8456834b19046bd90c926c62bd40cd81968343002c8fa8a76832f19048338d7b219214a4318817f0432351a061c107018505c6603849902e22d2c5d7812b179505c66038495185504ae0d2812a820b430458e41019cde2fba07bc0f71285005e00b88a71182069c4654017834227ac4a940118022005c1a78c3c8023004400b8c1b02be197492e8ad705ee43245b94011802e0a241a78011187a2fb46788b73101e2862008c017069e30f400880170512332c04d84230926164c17b91f516e500460088c37002f004414484eb020a005c0808197039e05c43bb939b03ed073e237850f09ae0f3c381810906ae17540d78ca502d61c5c4078b70832f040400b80110512474c678877702e2332c5f54101832e041400b85690bee0a24444853302020f2c9d986850ab1040608280170ad217dc29984eb08de143c281826502be47fc69787390b061d1c2bd9191039e0c8430a85a10b3a19047d08907048a083408042658ad217dc30a864116c5005e082801704ca14cc04d842309260d0c135c58307dd099600884eb02e21ddc9cd91d303ef2dc48648ad482e3004439c91ff1831005e08285dd05121874237850f09ae0f3c00b81090baa175c2e48ca512ba419422e865e802f0f3c26b85dd0c3a14cc0fb85f7002e1764226865f087a22a42b9410585121874008834f08de143c61c853302e2041426b83cf04d6005c2c185c30b961764226865f20aa107c1a14105869e13ac2f7846f0a1e04120b8c28900220d3c61c85330c3a13ac2f7846f0a1e0994082c50305361ddc31d939b05e6307456c815f0bfe3bac6d6817127a6041214dc34f0e7247fc60e426591120f2c50d401185120d3c237853f0b0a490411b87770ef6026c36b87390e0a47fc1908265053600445f7845d183900460088bdf126e04548608a6c8023143c26b83cf199604242ea85c9194a0044853841b219a27c44028b4e853708dc92087770b0a099439c91ff01360a245f68ccb18350a26152829b05120aec8fa8bc885370a6c15dc19716890a6e14d91f5054b0d3c5e64289a4821de43b18289179a49043bd87050efa1bfc27590f1168a0bdc18f429b8bde0a6c1528b830b0a49045fc877716661b5c00f90c114b10a9611b8bc88537269c11b899c851317bc24a88790c1108de249823684c700bc014871b030d09769068570831b17ec3028995031a188485242418012182a11fc40f0d5508e631481ca846f108c3e6406d803601b2117c44f068908ae26d879880070e5c00141fd8ace17a20b5c02f02d507de2c68664809301240fb41fb8b22194a0f3c537064d077e0268cb8809f187c02741c1a6020afa0d8cadf047d06be299857c835b0de43444197834e0cf20b7c00923cd026e09f8aab01362cec00f8a5d176605bc5d88009219e2bf20b7c13f1556026c8648b3a827f0b0457b8bb101362cec00f8a5d027e2bf44d0816513ee2e040af880f174104fe5d9830115f9026e5d98afd05ee04fc0b7809b176105be09f929f02dd04fe57e8aab04d22ecc4fb8b81175e18744d08197175a14cc14d8ba102be197409f8ba5172e005440f416f801605ba0cbcbb3255a1df4005830f14b905be52e8bb3174a2bf44ee89a082d32b4461882fd16d5056e2f390f4829f269458e413f86024972096d0ad14f904ae1aa8b05085a335c5d193cf089a326c89f411b8ace464a06fcce7089a037c9b241079f563e941c58e3a820305240c740fd8696200207dc5fd268e2d9a079c445046d037e026916a81b303ec07e80ff01be036400591451459036606f800901b230fc8948c0681b3036407e80ff0012037c5a38101185e03cc24b8a728203035406c80fd00122d1c07f860f0ec21ba40808c0b161a046c4348106823717942cf410789c219ec65284d7079e175422c857f099a077c113815905d629a2080c0fd001203fc22180df81b203f407d8bd7167e2fc45a380df17c503f607d80fd1572329c56040fd81ce2d3c5f889f10135039e004800b01ce2b8424791e714d21f9c58640e7a28a039a07dc00b01f617ac080860d0ec21dac36b86ff18ae0ed407e410189f21f6421680fb191a149c2708ae105fa0b9a07fc4f90e6e1f6207dc0fb01b2002c5a387d901fb434453e40fb81b2002c5a387d901f6434453940fb869e2f5c8d78a6881e7007c39b8be322522ff2073c44314d1037e275881c81b3002c4e78a0301aa46bc8a28ca71426129450589f7143a10b42f29429142e1584831907713a9035606886130016034446f8a7914ca29f425485e5218a1d843b487270e0a47ac428846108ca29b45348441068e32fc41f8a7281a7110465240d1855e047204dc009013502e606e822a814f0bdc425409b9096479c3b586ff2305025e26d856a80db00a4017849c80a300049a284f0808302e413b92d88023142c281400f89b20d72000c0011e89000e01e93a48003003c7a18f4b0006143c028837d0002117c26c846d01fe004475484750f221cc488e913d04421d6c3608f4d0aaa3d1a008c00300021364007846d01fe) (q (ReplayFast.packedGroup 6 0xa4018844b0bbe03f418692cf03f617f40e281cc80b306bc17f857f046a03f202ac0290062016404f80ab01360c344ed8fa5020e3eac1c180551f5102ae2358031002a177c087818916fd027e02c8961047a043c664811512c200c42b58ae303a60adc36a904903e62f145e08bcf260a2aca02cc02900b23c2404cc09b1e0e0e0c78540599e0e00a421a802900623c2c02a8e2b071609a202acb0902aa03bc9f0843880a72e6c04d404f8062005422585df0bfa219415681c3149d01260e282dc805300c42ef8b050092013c1ac805316ce03ec0178029020620945e5405380a6002c5828031179a297c842906d1565014e024803108961152027c049009e00c44b0830d047a276c781404f809e05fc379404f8092013c1098053160a002c08c80f90439013e379862924ae2c140fa40498a3a01546648b05009200cc027404980aa1bcc02c87b5144e015400a86f300b21ed4420822f0c522584582848b009101660188015009201643e4821325f1016602a8cc9160a01640278a2680b3020402a8961160a2104925822f0de60454018801507620fb416f8a811aae0954185857526e21ad433f89db0185012602a86f30c52072c086811512c2044c0248b05006200542ef87af03aa21041198235144e0ab4934924b0cfe042c12e808104360a5416f88fa809f14ec02740558a3a0d440898b05021a06bc02a831d006a024c09740558a3a0d440248b05002a177c11a87930afe04bc1e987830bfa102a027c235025d012658280310c3a187c31186f307ba026418680490d9a187430f83dd0132013c57c8cfa809300c430e8b050c3e188c37983dd01320c345d3844b1686166c251403180aa027c0cb8d630062015c0d240318de6188c0298cdd039e112c09d8d80805b00b46b18197013e01540188049039e3372024c601009202aa018c02d003e00c43108d768063358c04f805527de3372016c19703c6027c016803100520682018cd6300b100b60cb8d6300a6079c01680310156085c104887e83cf173c30081eb2516079c6af41eb817634d405541e7859e02ac10b8558832f358c0cb41cf80164fba0cbc197096d068622585df153a22520cbc197034107360e687848343073c02a8cc90276068426e8ba8827704ec02c41cf9ac608e422584bb034b002c54e8118834315ac61e409f854614d415482ab00aa2f2c2258b0509ba20cc07e405580160694155881900aa014c026865503422c1426e809f07f20f2411d41a180aa068402981f4825f15ec097857e835337141148082834b187466e8a9d035e112c02a8053263a07d40d0c6f30c5235ea054c2730151065e0058187823a11ac28041759f123e9418c8f06827f17f400e81e71a12223a093cac30ba23032023c04700f904262568423152d031e585811c815b002c05690c9145a43c43208d7b018e02b453440c7824e04fc0d080ad018e237c11b8a73039e042453c4127815a29f2063d0f1029202b40d086411af64324534809b024e0dac24d93631d8902b60c380c702ea0abc32090671af602b4270856f027e065c0d285290cf5069632090670ade42942e584c907f60cec5cd804b0b160d8a0cbc4e1032e19ec26d800e832f162c26b835c815b06840568f650eee1b5c8568187a1e219046bd80c70342432404d88ed0a922b02063c0c7015a05d415781a10c82419c6bd90c90ade05b40c381a52725061e04d8ac1046e2b3a063c64120ce031c10c8331034202b42c28641214a178c2e5817520ce15bc0b680c70432084414282f30c721ddc37490c9042e0abc2e485cd0c624e0c177939313fa03f40e8822706ee2792063c64120ce15bc0e780c6815b43c40d086411af602b40c3809b032e300c2a48940832f43243208d7b02ea061c04d81a10846065c49984ad1fa208b42d9419786d6124c7e140c78c8235ec8fa90a50b96419c86482e5077244c40ab87e9050a032c4548d0520be132c1078b9b018d061e0ba82af0c8242942e3816d272611ac8b68a1c82db098c72c40ad8c8235ec0ba90a50b96419c0c382190352065c0d2828506ce01ec0ce917302fe02b4361816c83530abc584930f0239061e0c386411af647d486481cf26c63f0c9a981a8839f19046bd90c905ca065a0c3c175055e19046bd90c9039e065c0d282e5030e012c09041cf8c8242942e582af1af64a9426c85d3267e2524507849b13f505d6864817515b643243208d7b214a06840ba90f101362b0411b8acf15664cfc4ea41758342073c2c2864121e242942e581750bc617248fa8d7b013608dc85686d5177e412460387730c6e31d44f441cfa1e2026c32090f102ea068485285cb1af6108c0f58493039e3f420f5c6411af6302a0e7c36b0926143c454843525c6408c2718a61183d05d687881750ea2026a0bac641214a172c83381a1055e08641088217000207ac0fb822b02ea16140e78c3e845747d48648285174e267a0fbc17f08d9073e14e82b30db61b2404d81a10c82419c10880010a8e16142c1821900d2157c6bd81cf254a30bc084c64120ce08640848367032e104c2fa41cf8d320e8a0bac3171f263cc40238d7702fe3c448da846d21ca3a2c77781750e9506868fa8c3b0c8235ec8fa9067034215bc6148a17180a026c64382f309261e320d0c1a1039e06960d284d90c8242942e58cd720ce35ec80381570ade) (ReplayFast.packedGroup 6 0x4c2de85c50b8608042448e2680e3004c2e285dd04023b6c936807126d2023a038c62d0bbe03c403180c1079a10e2031c5c10b7a2ffa009c013041e023403180710b8216f42e285dd04ea4b7413b82d9259e15946e540718bba004c03182190ae2071497685df0bc218b45a08481272a07042ee8bcc80c7177400982150432083c2b8862700c62e8c2b540638bba15c42e2806324da05046d440638bbe0de42af8d150002318c031803b03721d8436b8da915be320403890ad03b102362ef85e1011a04720a0c5df14a902360468013052e0a4c1488219041e085431685bd0b8a170c93692ed1966050423f86cb082e12bc2b5408d8526072a009c5dd00260f446d88013011a17740e18d13259e365a0e1c5dd1872170406480cb20be36d42a1856507ae0002046c1cd051e0a540e187b90b7a17142e1808d019e04f42418cbb20760b6a046c5dd176e070c2de85df0b8638e423f8b1b0426083467c8413011a16d20e6c5dd0026286a0e1c1c30389072e2ee8a1a838b177c2f0811c838717740098c391b62099c2f68bb70f720a1c2e0808121f241dc7178e391012417c51e857b18862a946f889ee835f18b431786ea81e702049768e390d15004e3dc81af01e636c42e092dd0bba2edc00981c30b52167487c90851026381a0e1c5e11d3a4c448d78c288027177c2e092dd001217741338e9d176e18b4313859919f2106406584ff0a4a30640098c2881e715846d8401381e6004a0d8c1b9184231120d7c15d0b22385c0d2c7bf186d068616c8b7e832f318c6d283871b39062e85892ac8313464c559417b94e62b3c614856120d9004e90c860d0c0a004a0bcc0d913f901b60e9806c82df2d0409041638ad6074c36b8a5f23a22c0a0adc1d30d9904fe2b68862827715ac0e98a5f23322aca09cc15d0ad6074c8c98ad680db01b44e6412f88e2266a092c163180a0416082878082170a743f64063804a018a083cf2b000206e40eb410589ca1aa2036d1d113c1009600491e7004a0e541204025804a00c400491e71439009612085e70012479c61d80090c1e479c01290d9075d009693880090c1e479c083810500da2c8c00a87af0482178c09c915d0f364d1c27e810b006a080c012813e821726cc2b5406d8012479c0828edb00da227c02241078012183c8f390d90315041612085e70012479c51081050012183c8f385331412129461389fa820b00248f38a248207177c0e2876c81f717049ae4085810a0bd207bc0851955031e0428646818702148bd40bf88364ed2055c1e10b22039420a8ee511c1028614180e4813f31044e08c2d0cba2c9a046c1b101ed022e13d8093078d02262f88dde810f129c04d4085811a021c3b0809f113a021c3b0808d0142479c044808b010a02342f282e9010e1be42d291fa8143021c3b0808d010a1fe48f3877722b61be42d29286810f002c04387f0810b023441d80a1017e0904055808501121834305855f02ba15842b3861d111a21cc57b80c301021f845a3888119061284433885b0aa61b32061c08d0f42411c2548867162e216a05fc08d0bca2272055c08d014202ac0ad888c815702fc05580a10186114c046880b113a17ac14e91e70abe05742998d8122ae0a9c431812509c2160c0f482c88187023441d80ab0142219c82381fd27ea1e8457b843f110102fe00587f081570234050809f82de2272043c6e90d3e022404390ff013d02863e187610d3e022405f409f82f61ec2046c7e1018602240468087014221ec3e5809f10c2031c63e409f912e027c05088870c7e1f2c061887b0112023404381cb10de111c06384c28143027c44080c310e622440558089010e031c044808d18fa1314050801510cd028644b863f0bba02849e8881f09b22132055c09f0f8202ac44b863f01861ef4044808d18fa13143db81cb0f75027e0618089011a027c3e587bd193a02ae39f86ef0155027e04f80c3112e0224046808701f621ec4218c85034e1a740bc909f088a111c260886110de13848a140fb8112023407d8c850d3a427c64e80c310e503ee061809f011202340438831193a031e39f86a502f5030e06380c31055031e06187cb0112021c06390ff0186002c3fa40c3813e20ec044808b01861f0c642869d233e32f441040c3912e028404f8089010e030c3d988370c7e134c98588170fd643fc063c6ed0d4605ea061c82111220224043808b197a1bb435180c302f61f02061c089011632f4377877d255a223429988972202030c3dd85ef04d60ba2061c089011632f437686a3017f021c0bd40ab813e022404587b1197a1eca050d2290c9d027e0568896811f177c5a48da880b30414539405587be4752027c093012a02fc0609380809301542a589610052013c38c83e100920f142934049809e025402a834b0a96258401880150896177c30e80590bfa14cc35a804925622d741564059805200c42b88bb7061a276c7d7404f80aa00c402c808f0142027c27d84fd019e013c47085c91082002c063404f806200a402a8059013e13f41a5808f061a09a427d80a112c20fac1298b7f259e07ec0278695261a0b4a027c5fd0caa112c2ef92b1134628f4027409f80aa25841f5852680b300c412980550caa005422584d90bbe0fd482d9309013e03e402c8b7e813f136402a86550062112c984852901f2188402c82ff00aa)))) (q (q (ReplayFast.packedGroup 6 0xcd446190df1bae0dc4690846f1a4e103404a80391a59016e88e805b06f2004c0dd806f1b0a360c19a90df018e11bc23a80f519620b3c965406f86f202e201dc3790026364469580dd007601bc330913d224e363c6a8807104fe004c31781c7011a03ac12c8696811b024c16b8bf713ea3844663814b11aa3392031c0130449015e2ee85df00ae03a402b8005000614fc04685c10b7a170c242809d015e1cb403181c70af502be009821a813b000c00285c302822c6c00985bd0b860c5410d4057800a000c01f808d0866015c0ce87ef0b8215ec009862f1dbd023629f899e807f000c00285dd013600fc2b8853f015e31dc83a8c5518ee004c62f862d0c5e177c1ae83eb079a0964624808d013a10a4218867120de46ac0678d8f04fe3162057c005015e36a201fcc7f015e383201ec0131b0a363c6a040038006001401f803d0ada34aa01ec03f000600f42b68dea807b00fc06b83a7007a371a06bc0030eae00fa059c37900264e94677408f8372372201fc0050136023c6d4809b000a004c2ef80af18be319c636826100c20df4635835d07c20fac6388c49080a00fc06b817303063142057c09b002618bc2ee85df072e0e2c6e7835d07d6096464c8409029206b2047cc551a3a0e2c692408d8136177c7b8905280e302e46ba40578c4e18b42944003802601c46c88c7f000a037402b8ddb0086342c00186690da60232001c06f000602ba046c0131b220db46e3407180ae001402185dd0ae20de4038808d18c6004c3178627065a33cc2ee857106f2037403786670d5a365c0a880dd0bba177c0c1831903662d3c28784a1021d023663b8dc11a0603743aa806e80e3004c6be4043811e31ac0218c5480af177402b83a70ae1015e0028d2b1b8e37ac01ecc7f0076004c6c882610bbe342c0c1803d080a37e419d83e1171100f663f80131b22037407680f6807318b43138283033a045c05f4005800a004c31785e118c6366c02b803d041606fc6d893571b3a0e34038853f0a823a746da841505024d642ca800900724b043248254807336a463180131afa03742e085dd0bbe17846d0857f048e324401c8c61092205bc4a340719b3636741c680131afa177c2f08071272e0cec6d088c3242e459c3358149278d01c60098d7d01ba366c1f081351ace368201ec0051b36318c0098223074e026c6ce838b1b51001601e80131afa36d400285a51b610016631803d041600040098d7d01ba36d42e085bd0bba26246ce8379000900f60098071044616f42e285df0bc235f463180011b3a00f412f8381066a026c99c856d0cc2198c6d4911d1bae36b456482d9011a19246ad864b01ea3b4a046cda918c60e0401e80131afa03746d0840516aa03dc237817d08ea2bd465a4071841601060098d7d0b5636c2009c04100e2157c00985c10b7a17740464041808202ca038c04100e102ce1068c6280833674009809b070e3694009809b070202cc02093131136421c0888409026b366c1f58c90822305240e240b38026026c0598deb01db0e2c70640b38026026c1d0838d1bc502be6ea83991c19023e01e803b1a3501c60388db0811b15645db40418026177c31683cd0faa030400985df0c5a0f343ed80b3013618bc3d78439042a084c70140138c5e004c3ed8041011e1eba020c0130126170404a87aa8027010410780af038a004c317862701e6351c0e280f30082085407680af06f229c404640f381020712076c56d008103a63ec8110815f010410a820f0ada0714040837902ae02340cc813512f902360099131011a0b04679800118c634546d480db036200ec057826d1b6a226c5648da519fe11e2046c5bd0b8a0b6489840718432318a020c0410389018e2ee8c3c8083004c02080cb017603342e085dd2156226c47d8579187a05c40ae8e0c808301042e085bd0b8a018c7178071011a21b461182ed1b720682046c063010218b43138a3d249e14a2038c0630c4e17745d18bcc80c717740318a3d1436004c2ef817880c70104009862d0b7a17142ee85c30192018c09a8db105b600240ce81ab151236b2031c04100262d444be40418102004c317862700c61a2c1958309087e0102031c2910c5a032c031842b09ed018e6d88293010205242e085dd00c6093c0048c391b3a15042a28db5000209e42c8406381960a5c1498291002618b42e1806300e223ec36584c90cf636b2038cc6306f2369470e8661019636c46ce83b300e200bc0a38cb50b4608846da841b1b5901c62f0935708cd018e06580130c5a17042de85c30a7e15648e082071136106c8d884c90cf631ec7088de71a4e37fc1c88df480830a4c18b8149002618b431786270b861a2c19593b5032a132c33d8d0718f6338421081df1941004e03880130082083c6d887db011a318c6ce838d013603cc0e24013811a004c2e0813f013603a406080cb00c6065a074c04101d232cc34540e98b82004c09f809b011a010405e81af1152065a046c0130b8216f410682190ab10106038808d008203c4611897c8083004c020856d013608640cb4041811a21b49bd80130a7e11bc2e0813d00820a6407680e910c6081c6d28c63192234546ce803f1a4501062e085bd019a010209ec86d26f617042de80f11136484414c408d811a01c409e819d0332403a09ec28f0625023e10a8db0811b25f4038c071027a) (q (ReplayFast.packedGroup 6 0x2365de887681170c5c6208b270572022c604808d185a043c19e408d8bde002c53d830f0efa18ec270808d068205640b2408d94f60c3c3be829f088216ec86086d5233e0a2c61e408b98820c5c59382b900de0c5c0b28cfd02b24bac087407f82be00f203ccb27053e251c6168c3d179a270419481a3007a0acc26b83cf0dba1a8c378870502ee04240ac809b18de001c1254071862e12e4593803d13822dd417b815f02ca01be0058a7a806f136c01b406388d235ba02ece5b0762026a007c63f0b1e003c5b7400380061a6a02bc0030485015600181b4809b000c56e404980062e7a01bc0031b31006e00181c8800f001c37285cb1c31001e0038b050256006c4938ccb009208c4005803d06aa137433d860d0ec21b5c39c80368037002c58280070256012400d894680930134003812b06aa044c02482f1077613742368441199600f4582867b097a1cec84b918c809b04544e7804989ba0d549808683022a04ac0038b05009230f40b8805521a229e2024c12b160a001c6658355022a137423685d5088208d43c9857f0b060eec33d803d0092049c25e86f50ef618dc6204049807a015425e873b0dea425c3bd8ec7025900de1188657211a107c1f883bb097a40f42dc8a69264224ba00dca7b15b230b460486911381001e1aa84dd2602001c00d808119920434236834b00921c6c8bf85cb0baa17640fc913f07620b6402284270116074200dc00b06aa137401b801b00f900de00584dd06aa001c08c804d04e2465c1fb4007800e00943b487050ec21b5c00484dd06aa4c040058b050c3a00dc20f842d00c6037c02e803d00ae002c02c40578e2222c4118851e806f00dc1aa84dd0016018c03e403786aa01e41d840078016015c0318b050c3a13741aa930100ba265422f837904b6011c01b804d03fe02a47828f071cea38ac00380b480c713741aa930101022104089871b08da01240fc83c106e6397489f82f104e20f24279808b0af5015e4ca8c3c80930d5403f842e803f015c4ea801f0c0a002c031809b002628b456d8a8d0fce4fe48628acf093201245604063803e026c0058013145a322455c4057803e004a02acadb159e0d3c560401f80aa007c046805680ab01bc038844d00c6015c04d84ab0696332402a815d02e2152c33c406f80de01c600f8057013602342528a0280df007c02b809b00de02340388499158101be031806f0c864c3c00f80570c0a258457785070892211c4ea906d02ba0ad45db408da1a22752037c03d003e015c04d8a13095643448878ada80c727f400fc057003e026c031806f0ad6074c09d84ab02362b3a037c01f00ae018c037809b167a3dc404690d115b62ae42f28567084642bc416865b09c2034c01e408da1a22b3a037c06300ae026c0378acf00e3159c836406f81360234037910f007901be04685e50136015c226806f00e242ba046c09b09562b1402b4071a6be2b5a037c09b09564144862406380c6057402b906d0006015c03189bf05de04e41af803d09b636649148a8d02be3352031c0570136000c2b3864305de4f4404b81d309b6062202bc003003e026c51685eb00ae45243b0872700c60bbc53c806f05420d7c5328883007901be51685eb14fa29e453990af09c213ac2738a69007a114c6528a5e80c7007c4e74057895629cc5a389ce80873f1c1928fde8083158c04d403f895a026a01ec03d16c600fc60e8043162a01042c48c188083002c536818b183d00fe01f804100ad016e3af876b20921bfc8c18ae680af00f40098ac6808700f45b1803f181e26c460f81a719fa2c5201ec03f015a307401e804180122c5414f883c807f002c536403d815a30745638a11001629b401e815d0ace026c01f8bdf235e2d1c607403f983e00a41508bf5069e303a01ec00b14da0a7441e4013807a004c5a2403d80160b040098993007a2d6c528911f169e2dfc5bb8af113b611744b28b62807b004c2f5803d169e002c528829d159a46bc6c6890716d2463c252856101362dc42169428807b2c1404d856720da002c5284013858200f401f800b002500fe836819f007b17ac17e86d90cb100ee2f282f7053e0acc01cc6d50dae412437c86810c71004e4ed8a7d16ee2b6c59485610b561b9c18d864d0df61b8c90e4003802603cc0014013813636a46ce83891b62004c00185bd0bba084407d40138072004c00185bd0bba177c2f085c31b5200ec482848501f2047a01dc0810005004e04d80131b4a36741c18da880734da4009c00300260eb40204013882a000c07780131afa177404d84390072085c2b88d151b3a084429f800103de04d41be8da88073026c6d88d9d071236a2002c38f0135000e0018da5002616b46be4003800a000c2af80628007000c2e08411007e10542bc84271795000e6d48c63007e000c002805700760e9c021805b06f201c4330911d224e01bc1bc8013007236146998d83066a023a01cc3791b1e00f469e83351186437c6eb83711a8a11bc6a6840d012a00e46aa405b800a00fc0018c6300ae00ec1d3804306f2016c04980710cc2447467980db02a236746cd8c5b21be375c206846f1b5a00e46da407180264e9499c8cee80b7016c3308379267202ca02dc27f074e0de488e806f00b635846b290df1bae0cd4461846f1ae20dc46b4819d081a025421580bf1af101be1bc8d1d1a36) (ReplayFast.packedGroup 6 0x86a03acd7b0bf247cc22580ad021a044c9bd878b13fa00846ae8204805300a403c4013801601d43148d7b00ea137400940758de6358c0c340318a520e7c01840418abe00243478038804f009c0454039807202245db40398abe00e4020800726fa2aca020c0390abe01049be8ad4807301d4020800b14ee02b461d8b710be20bf401c90ac80eb01fc03a408f9f2e1b2c8014075815a001c3098b45000e2f24003855f1502039416082df015a0c4c14e8bcf0b0a0bf403a81e9020901fe03f94150113001c009407fa82a2eda03ec369013501c61bd809a80df0e1404d406d8706026a034c381013501961c3809a80c70e2c04d405b8726026a02cc3970135015e1cd809a80ab0e2404d40538846026a024c37d0135011e1ce809a807b0dac04d403b8926026a01bc49f013500c625c850c805b0f3c01e402789aa00f2012c4d30079008e229803c8043137407e40198ede026a008c0190042004469440218a820c9200cc12f1a5211cc8134011860a11cc2a19024801300240084013979a0026004802700620064012876b0dfe002450e89ed013a2792004c00b0012004c01281630ec1004e00c800900262aca004c027000e025c01680090042008c04d84b10c0a3f6c105868d0eba1ca2011c027012e001c016802103b6008c38d80910f8e1f14411807f1dd1008e013800701361264434871a8043009c04b8007005a026c01080470961008601384dd00464e2404b8009004200ec01b871b1fb63cac0db821902c100ee013800700a500de01384dd00464e2401d8037012e001c016800b035218942978064804300840248e8480430084013809700760d2c26e8023271220e401b800b0e3636ac7428e4303f220a412481d10e8a4c62010c02709ba008c9c48037012e001c034802110520154126804911b61c6a02ac0a50135012600580270076137403e8023006e025c00380190a5e1c64267806e8047009c003809b012e00b402484b10076008c1168c730c0a3a1408382010e51012601d8027012e001c0118c73068e107c01287670d92002404d8149008e0f6c1d24047804e0d2c04b8007005a026c24c817110d20f045134023804e0d2c003809b012e13740059301263a01f42e58451004605543a8403b804e001c04d84dd0016044c1ad80470ea100de0138097007608049c3803706b60d4c41c8007005a1d74013809700764e1c01b83530c42001c38d8063009100ee013803706b618ac0449387012e001c01686050076020c38d83c102e21ca201dc027000e181402a8571007501560138007012e00b4004809b0c0a12c437e403b804e025c0048007013605242918c73031d00de31593870112009c04b8037078200ec01380070136181438d930d028900ee0138097006e0f049c38621000e00b4100931d0e36015a01bc027012e00dc10085ff270e188426e8019263a33242ea85d9175201542ae91e904fa471a01bc027000e18142b88027012e001c016817100123f6a00fc44d0079006600f8019007a286400f8037004a1d8436b803b08ba009a00cc01f003200dc01287610dae009c01d80070136284c8878a1c8077002c036856a8033007c01b8019143100de00f80270063025c4fe401f8062009c04b800b0ad6074c04a80270062025c0058037003e00a41508231027500de0188027003e32cc04b82930ad6076c0f1817f0e9d00c60188b47004a1d8436b90c1006e2c72018cb47004e00c40058a69033e0d3c5394037804e00c4586834f1651009e01380d100e200ec02c801f006e1b340e9800b168e009c8d7855b159e05ec5e280ff0266464a02cc00b006e2d1c01380250ec21b5c8d78058807701c40478013004e027c54f805b00762a3202dd1e713b6016a04fc0710012009c07390770b02026a047c013004e2b6c6538c89181641dc04d407180e2027c00f407180e241dc0474071814600dc5a3829317e2179442e8081004e181455c829d00e215b49eb822303a6076c0f181e9236e466436a80e90dc249fc47a40a3813e004c55c409f80122fc401390cf160d023e06c8bb8806f280c01b89fd0c0a0af406a84a50136020400581ff02dd00de8a28027804e002c4e74027801614ac3f9819f006e076c0f18307014e0a4c177802714e6023c04f803d08b6297c06c8a9d0fbd023e0058a2d003e1fcc539809f094200f404783cb14bd00de005852b033e29e430e856b0016029c14982ef224600dc1288bb5014629cc11a8233013e0d3c01e8a69079e135c19787871b5e05ac44540a78016004c5288a2d004a0edc02d409f894243143b087270a4102768fd85a1014d01be01287690e0a08f404e8031046219ec28d806e813b08f401e8a5515e633040374097800e007a04ac15d14be2f3c6bf8b2481271e1c01e408f94ee451c51f4045851e08cc12885390089022e264803c81132ed42b54079800e27f2038c605003e04048c9815b140501be5b4814f185d019e246809a802300440388b75168e286a008c06f00f2019c6048c2d164e310400889c080cf0224616806f164e3104033803d1ac62fbc11f89c080cf022c6168b2700de114c6b18bef00ce43049db86dd068e2f34382883f1879022e83b808995b2027c01e8453011630e45938c41179a161461e86d10111022e5938c4115b20c04037829f08a6455c4598d8080e3310404580710079))) (q (ReplayFast.packedGroup 6 0x1400b801305ca44c405b80cb11524eac014c0cf0a51004e0089363248605d40319353125e11d447b8e1e8023001400b808701e2004421a8a41210e033c07288fb014617248b84011800a005c0788287010e00a410c820d01a2029406980dd0c52172c2e488a920564ee406080cd082203642bc802b00220fac23680e9020a26ac009808e8023034431480d3000a005c06e84111152021c1fb816d028e0042015c22d0e8500a60158005002e22a48988af5005100ae06784db0a520b940a18029a6a603dc0394009807a3f0a002c02b000a035c0048029185e2a2c0564029800a03d40294009801200ac0574009800a03d40354005800a024400480ad00560014044841f009200a40058091001224ec0198a73159e2ff414e85af011900ce3a48650801300ac20f8029001202bc0c9400980560014043809100122e34014808900f500a601580e8801300a466240058056107c0438005001200cc02b806d008e3f1c71f82191f12012c0ba85a7174e267c7e4404b80fa02d2019c087000a0264071802b083e3f0c030806f07fe01947ed82190096085c1088f8d1e5616d400081b903c2020c0a4816d0066267c4898fab24863de40c1826e8067032c20d8ba7028e3f647d58eb908ee07b2002c005009d00ae042802b00b60016002803280b700ac042804f9f6e01c47e1402b81be021c042802b0422000402f80c500b604c403b821704320b0420f809901c6039c1ff806d1f1a3cac2da825f05aa16448d58bd5009e100c0618e85030a1c641bf8fd881cf038c02f82c11f123c9c12f82d523562f5474087191f7e0ff4061818102aa3aca02dc05b01b6021400580fd064600aa02dc085153a000c005828d23ba047c02d8005008e38f202dcfb700b6390a032c06d00ca390a015c02b1c8601947e140d991524b8c21e8411011501ee7d785a31f6101ae7d2806d1f5500460578010806701b47d9402f80ce00ec5f14011824a039c03580111c01007600e800b00f6054a015c04700da38fa00ec02f003a00cc0158839018a07e406c82d8805f02dc01780032262002c0a9402f801600bc00e81208203138c2768c2e81ff01747d1400f8e1a35ba004c00f001101d603a82c681fb063400440fb80ea05a207cd355001103de03a88e481eb508c00440f380ea07c2076c075168901ae03a806a81d7507c00440e980ea276a073c07513a5038603a859681bf4df400440dda686002206dd29f0011036603a89e281af440400440d59a020022069c61b001103468338008819f18fc00440c78c220022062c5fb001102fe2fc8008817b01d45b540bb80ea2dca05cc07516f102d603a8b5a816701d45a740b180ea0c42057c075061902b603a8b68815301d448340a780ea2a82052c6190011028e8528008813f01d45bb409d80ea2df204dc07516f5025e60584e717f901260248008812b01d45b8407d80ea00ec5b440178012005c4ca807500fa025447286b8810b2654004407d8012005c024c56f2155005e00491f31fa23f040318055009239047ea8fb504323e2c03e8211042e1c640008f291f96026c00b82d5012e3ea4141827b1fae3ddc2a3864c802f00247e08fd100c6390400b80551faa084410b8f2900923ed438c8fcb0136032400081b902da08647c5804b1b4e002c1608f09010a051c00185f9009a4dc41b1408581c2000475b82c303020a0c0428fd6813701d404d82c1080a3f4402a8fd500c6390410c8f8b0002097c00b80951e1203840aa8eb7058611d46a98313032a3b9a04dcfd100aa3f540318e4104323e2c000801705aa1af483d8f09237a055475b409784be025c0708f08812f46ac17081831e1101f67e8805500c639047ea821912f23a0c7c58061042e3ca4108800104be06e40f78bd51c46373403e8fd7012e09f41418f771f5206f417d874c812f01d4160800104be1664662854d1fa63ea40c880b106323c22043d1f30011005e00491f31f8201d4784808705963f4404a806300aa00f47208fd503ca371410c821712e6005a043c00900162dbc26c811c807f021c01f8be2812b025c72080951e11025e004800b1e1205247e8814d1d6e03e408f8003005a03149b18b6f017a063204ac1511fa1007e06580bb019a104c00f409399860022048d421001102262b7800880ff014c28c401f91f6007a03cc07516d2062c58e4075815a0022034c001056237f423988f280b301d40348e4d00b23fca034c04900d2394203acfe91c96018c7f240739c763eac0318fa4805b00240948629214a172c235802c80bb05d40249242805b335c236931d005a0024314906700ba314c10b821907e500b6004862920ce15bc21a402780763f0a00fc01f004d00a606490ca804313842738092803700b449040158be6161449083bb005a46042769158802730142768a66800700242fc8013161644048f98075002a043422580290bf202b4009800309ba31942428833026e05540108d7b03b635743108bb504ae094400d816718e6344c09180290bf2112c23f8cf900e601e47e080471c7d01e603680631c81000e00985f91af618a4379811300521884005800280eb044c2258029001617e40098d7b23e6188431481030de601d403c836123ae121419f815504360f9c2bc8a1880f301d4225800b0bf235ec31081030c52440408680291066121401081550036) (q (ReplayFast.packedGroup 5 0x3c06d8011185e48f40048c0a802300040088005002e003c06d80870016161400a80371fba028481592428003003c06d80d50c52001400b84351066002c00180fd11524b8c00980190e3600740fc843d0002105400f8dfd0202025a00cc003001e036c5f180190026000c7e1803d17ad004e0028017001e036c454800325c6021c6028013005e2f8c3cb8bf28027000c00780db01aa18a40028017086a20cc00580fd1152031438d801d03f20aa421e82d9019a02c2008c00f01b6021c06a8629000a005c21a88330016000c07e88a925c602d400880b30e3600740fc843d0002105400f81011fb237f401d80bc8023000c05a808700ce3f0c01e80948007021c00880950022003c06d808718520044001808717d6004404380371e16069c4de4011801e036c0098c2f0022000c5f880371e16069c4e14013810e001400780db00060354314800b002e10d400a8013153a20cc3158a0317da0f04010804500fe039401f9029124a00d403b935a802b01e45394011801e036c0028014801f0014043800f0022035c04a8015813e000c05980ad002702fc01b851909c2139c011847e8023003c0028017010e02d400988a925c6004405e809b00761e5a008c005002e004c454800f016a00f400a858500360044077843d082a012c813401b800a005c009802a802b004c00780b5004e30ba009c00f016a001400b8087019e028c2e585c90026032405b80cb275600a40ce819b0036005404f401b801e001400b8087014e02e46f0837f0cfe0fec401846d00ce02ca009c0eb004a034c0088211000a005c07780cf0146172400780b5010e026c05380130172006c5d38413043d009606980110422001400b80ef019e028c2e4800f016a021c00a809d0036105420980688037033c9d584390062006a00ac0ed017610a400a401389c213b401280288023003c89893530151003e057800b0022000c007801101f203a402c821901fd0046002801700220174009802d045a011a016c005002e004c0778087002205d403b802d0066419404985cb0b92012423683fb06fe01d405581a51f610126008805d0016011c0b69392808f3e8c7c383191e0900b600280170022017401683e901d23e8a019c005002e004c0778087002205d4921805500ba002c01488a9087a104407980330092011c10892a0808f301400b8411082a011c0008051003e022c2a380c70bb201347de404988ea00ec238803d185e29cc45580fb021500ce0028017002603bc014843d082a021c00881752486028c06885cb04220364019804708ea11c447b8ea6808f301400080971bf900ce0028017005200ae4548af48027) (ReplayFast.packedGroup 3 0x10006117c00640018006117c000800b01022d049c9800101124992001c0010112021404880f5000a005c04380071fb600440018be30012003a008c03917ad001e0008089014a172c0688629010a024407a8005002e021c0088bd7000e11b401c82df1a9e2bd41d48f0f1fbe19dc89881dc802300040448085012203d40018be30012003c7ef8b8d01c23eba007cbf1016637cc55c400989d62fc2001c0010112021404880f5000a005c00382df1a9e2bd402080428003001400b800f01b622a400192e3010e000422f8009180a00bc7ec8c3b09d630a2004c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37530 : (runProg 6 (evenMask 217) (s37530,get4 s37530 0) p37530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h80 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s37530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4332,Z7789,(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5270 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z5800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z6680,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4651 u50 50) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1174 71),(R Z5418 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6024,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3388,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),Z4828,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,(R (R Z5534 u38 38) u93 93),Z1566,Z1566⟩,⟨Z2440,(R Z6332 u80 80),Z2440,Z2440⟩,⟨Z3620,(R (R (R Z7424 u28 28) u80 80) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4971 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R (R (R Z5657 u38 38) u50 50) u114 114),Z1822,Z1822⟩,⟨Z2771,Z6500,Z2771,Z2771⟩,⟨(R Z3974 u78 78),(R Z7672 u99 99),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4399 u50 50) u93 93) u114 114),(R Z7825 u99 99),(R u65 Z24 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5306 u22 22) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u56 Z2036 56),(R Z5828 u53 53),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3195 126),Z6753,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z289,(R Z4716 u53 53),Z289,Z289⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6090,Z2254,Z2254⟩,⟨Z3454,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),Z4859,(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5571 u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6378,Z2482,Z2482⟩,⟨Z3691,(R (R Z7491 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z770,(R (R (R Z4996 u50 50) u78 78) u114 114),Z770,Z770⟩,⟨Z1838,(R (R Z5681 u50 50) u114 114),Z1838,Z1838⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z6546 u28 28) u92 92),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R (R Z4027 u50 50) u114 114),Z7730,(R (R Z4027 u50 50) u114 114),(R (R Z4027 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u93 93),(R Z5335 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,(R (R (R Z5862 u50 50) u114 114) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R (R Z6843 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4771 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5475 u50 50) u114 114),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z6216,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,(R Z7261 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z541,(R Z4888 u127 127),Z541,Z541⟩,⟨(R u65 Z1703 65),(R Z5600 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6422 u99 99),Z2619,Z2619⟩,⟨Z3754,(R (R Z7588 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R (R Z5726 u38 38) u50 50) u114 114),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2951 121),(R Z6586 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4095 u78 78),(R (R (R Z7749 u28 28) u92 92) u99 99),(R Z4095 u78 78),(R Z4095 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5374,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z5988,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3351,(R Z6864 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),Z4797,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,(R (R Z5505 u53 53) u127 127),Z1393,Z1393⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨Z3572,(R (R Z7353 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z615,(R Z4939 u78 78),Z615,Z615⟩,⟨(R Z1761 u114 114),Z5625,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2671 56),Z6462,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3859,Z7610,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1951,(R Z5767 u127 127),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6636 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R (R Z4231 u22 22) u50 50) u114 114),(R (R Z7767 u28 28) u92 92),(R (R (R Z4231 u22 22) u50 50) u114 114),(R (R (R Z4231 u22 22) u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4346 u50 50) u114 114),Z7794,(R u1 Z12 1)⟩,⟨(R u84 Z999 84),(R (R Z5276 u22 22) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),(R (R Z5805 u50 50) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6688,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1191 56),(R Z5423 u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2241 u99 99),Z6048,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3425,(R (R Z6999 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),Z4833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,(R (R Z5550 u93 93) u127 127),Z1585,Z1585⟩,⟨(R Z2451 u127 127),(R Z6340 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3642,(R (R (R Z7448 u28 28) u80 80) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R Z4979 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,Z5665,Z1826,Z1826⟩,⟨(R u56 Z2833 56),Z6512,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3990,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4408 u53 53) u93 93),(R Z7830 u99 99),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z5314,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2058,(R (R Z5838 u50 50) u114 114),Z2058,Z2058⟩,⟨(R u126 Z3202 126),(R Z6775 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4735 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z6176 u80 80),Z2258,Z2258⟩,⟨Z3470,(R (R Z7217 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z514,(R Z4867 u127 127),Z514,Z514⟩,⟨(R Z1654 u92 92),(R (R (R (R Z5576 u50 50) u93 93) u114 114) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6392,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3710,(R (R Z7526 u28 28) u92 92),Z3710,Z3710⟩⟩,⟨⟨Z775,(R Z5013 u78 78),Z775,Z775⟩,⟨Z1857,Z5691,Z1857,Z1857⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R Z4048 u127 127),(R (R Z7736 u28 28) u92 92),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4490 u50 50) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5341 u38 38),Z1110,Z1110⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,(R (R Z6847 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z330 71),(R Z4776 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),Z5483,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨Z3524,(R Z7277 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z546,(R (R (R Z4893 u50 50) u114 114) u127 127),Z546,Z546⟩,⟨(R (R Z1733 u38 38) u50 50),Z5608,(R (R Z1733 u38 38) u50 50),(R (R Z1733 u38 38) u50 50)⟩,⟨Z2640,Z6432,Z2640,Z2640⟩,⟨Z3760,(R (R Z7592 u28 28) u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5053 u53 53) u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R (R (R Z5738 u38 38) u50 50) u114 114),Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z6596,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4116 u78 78),(R (R (R Z7753 u28 28) u92 92) u99 99),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4600 u50 50) u114 114),Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5384 u50 50) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2171 74),Z5996,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),Z4801,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2405,(R Z6296 u80 80),Z2405,Z2405⟩,⟨Z3591,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z625,(R (R Z4951 u78 78) u127 127),Z625,Z625⟩,⟨Z1771,(R (R Z5632 u50 50) u114 114),Z1771,Z1771⟩,⟨Z2700,Z6470,Z2700,Z2700⟩,⟨Z3863,Z7625,Z3863,Z3863⟩⟩,⟨⟨Z917,(R (R (R Z5234 u22 22) u93 93) u127 127),Z917,Z917⟩,⟨Z1961,(R Z5773 u127 127),Z1961,Z1961⟩,⟨(R u57 Z3021 57),(R Z6644 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4256,(R Z7772 u108 108),Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4364,(R (R Z7799 u99 99) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2007 71),Z5818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3102,Z6702,Z3102,Z3102⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4679 u50 50) u53 53) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1213 84),(R (R Z5427 u53 53) u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2246,(R (R Z6062 u28 28) u92 92),Z2246,Z2246⟩,⟨Z3433,Z7007,Z3433,Z3433⟩⟩,⟨⟨(R u74 Z480 74),Z4839,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5558 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2459,Z6356,Z2459,Z2459⟩,⟨Z3649,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),(R Z4984 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,(R Z5671 u127 127),Z1830,Z1830⟩,⟨(R (R Z2872 u120 120) u127 127),Z6526,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z4002,(R (R Z7695 u28 28) u92 92),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4439,(R Z7843 u108 108),(R u65 Z32 65)⟩,⟨Z1050,(R Z5326 u127 127),Z1050,Z1050⟩,⟨Z2071,(R Z5846 u127 127),Z2071,Z2071⟩,⟨(R u126 Z3209 126),Z6800,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4742 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5456 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2262,Z6190,Z2262,Z2262⟩,⟨Z3489,(R (R Z7248 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z522,Z4874,Z522,Z522⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5586 u93 93) u127 127),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2507,Z6404,Z2507,Z2507⟩,⟨Z3725,(R (R Z7530 u28 28) u92 92),Z3725,Z3725⟩⟩,⟨⟨Z782,(R (R (R Z5030 u50 50) u78 78) u114 114),Z782,Z782⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5696 u50 50) u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2939 57),(R (R Z6562 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4067 u78 78) u93 93),(R (R Z7740 u28 28) u92 92),(R (R Z4067 u78 78) u93 93),(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4548 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R (R Z5346 u50 50) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),(R Z5970 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z6852 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z334,(R Z4782 u22 22),Z334,Z334⟩,⟨Z1385,Z5489,Z1385,Z1385⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨Z3548,(R Z7289 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z564,(R (R (R Z4923 u22 22) u78 78) u93 93),Z564,Z564⟩,⟨Z1740,(R Z5613 u53 53),Z1740,Z1740⟩,⟨Z2657,Z6442,Z2657,Z2657⟩,⟨Z3823,(R (R Z7596 u28 28) u92 92),Z3823,Z3823⟩⟩,⟨⟨Z859,(R (R Z5208 u22 22) u93 93),Z859,Z859⟩,⟨Z1909,(R (R Z5743 u38 38) u53 53),Z1909,Z1909⟩,⟨(R u121 Z2959 121),(R Z6604 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4200 u22 22) u93 93),(R (R (R Z7759 u28 28) u92 92) u108 108),(R (R Z4200 u22 22) u93 93),(R (R Z4200 u22 22) u93 93)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4624,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5396 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨Z3375,(R (R Z6922 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z370 71),(R Z4812 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1544 126),(R (R (R Z5515 u50 50) u93 93) u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2425,(R Z6308 u80 80),Z2425,Z2425⟩,⟨Z3609,Z7362,Z3609,Z3609⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4955 u38 38) u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1788,(R (R Z5638 u50 50) u114 114),Z1788,Z1788⟩,⟨(R (R Z2713 u114 114) u120 120),Z6482,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3875,(R (R Z7633 u28 28) u92 92),Z3875,Z3875⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5246 u22 22) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1971 u118 118),(R (R (R Z5778 u50 50) u114 114) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3031 57),Z6656,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4291 u50 50) u114 114),(R Z7777 u99 99),(R (R Z4291 u50 50) u114 114),(R (R Z4291 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4372 u93 93),(R Z7812 u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1015 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2019 71),(R (R Z5823 u50 50) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6712,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4688 u50 50) u114 114),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1232 u120 120),Z5433,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,(R Z6074 u99 99),Z2250,Z2250⟩,⟨Z3443,(R Z7173 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),Z4847,(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨Z1614,(R (R Z5562 u53 53) u93 93),Z1614,Z1614⟩,⟨(R (R Z2475 u46 46) u64 64),Z6368,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3663,(R Z7458 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),(R Z4989 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z5676 u53 53),Z1834,Z1834⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6536 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4014,(R Z7708 u108 108),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4446 u50 50) u114 114),(R Z7851 u108 108),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),(R Z5330 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2079 u120 120),(R (R Z5855 u50 50) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6835 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4749 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u74 Z1320 74),(R (R Z5467 u50 50) u114 114),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3500,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z529,(R Z4882 u127 127),Z529,Z529⟩,⟨(R u1 Z1672 1),Z5590,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3735,Z7537,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R Z5040 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u108 108),(R (R (R Z5711 u38 38) u50 50) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4084 u78 78),(R (R Z7745 u28 28) u92 92),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4566 u50 50) u114 114),Z88,Z88⟩,⟨(R Z1128 u118 118),(R Z5352 u38 38),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),Z5978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z6856 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z338 7),Z4787,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u92 92),(R (R Z5497 u50 50) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2386 126),Z6264,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,(R (R Z7322 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z599,(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),Z599,Z599⟩,⟨Z1753,Z5618,Z1753,Z1753⟩,⟨(R Z2663 u99 99),Z6452,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3837,Z7602,Z3837,Z3837⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5218 u22 22) u53 53),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1920,(R Z5757 u53 53),Z1920,Z1920⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4216 u22 22),(R (R (R Z7763 u28 28) u92 92) u108 108),(R Z4216 u22 22),(R Z4216 u22 22)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4646 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5404 u50 50) u53 53) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z6016 u108 108),Z2212,Z2212⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4820 u50 50) u93 93) u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1558,(R (R Z5520 u93 93) u127 127),Z1558,Z1558⟩,⟨Z2431,(R Z6320 u80 80),Z2431,Z2431⟩,⟨Z3615,Z7387,Z3615,Z3615⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4965 u78 78) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1818,(R Z5643 u53 53),Z1818,Z1818⟩,⟨(R Z2766 u118 118),Z6490,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3883,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3883,Z3883⟩⟩,⟨⟨(R u84 Z945 84),(R Z5256 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1976 u118 118),Z5794,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3047 121),Z6666,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4315 u93 93),(R Z7781 u99 99),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4334,(R Z7791 u108 108),(R u1 Z5 1)⟩,⟨Z958,(R (R (R Z5271 u22 22) u50 50) u114 114),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z5801 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u127 127),Z6682,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z189,(R Z4660 u53 53),Z189,Z189⟩,⟨(R u71 Z1175 71),(R Z5419 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),Z6028,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3390,(R (R Z6996 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),Z4829,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R (R (R (R Z5536 u38 38) u50 50) u93 93) u114 114),Z1571,Z1571⟩,⟨(R Z2448 u127 127),(R (R Z6334 u80 80) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3632,(R (R (R Z7444 u28 28) u80 80) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4972 u78 78) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,(R Z5658 u38 38),Z1823,Z1823⟩,⟨Z2825,Z6502,Z2825,Z2825⟩,⟨(R Z3976 u78 78),(R Z7682 u108 108),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4400 u50 50) u93 93) u114 114),(R (R Z7827 u99 99) u108 108),(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5308 u22 22) u53 53),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u56 Z2047 56),(R Z5831 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3198 126),(R (R Z6754 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z292,(R (R Z4720 u53 53) u127 127),Z292,Z292⟩,⟨(R u121 Z1265 121),(R Z5439 u53 53),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2255,Z6092,Z2255,Z2255⟩,⟨Z3456,(R Z7193 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R u74 Z492 74) u78 78),Z4861,(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨Z1634,(R (R (R Z5572 u50 50) u93 93) u114 114),Z1634,Z1634⟩,⟨Z2488,Z6380,Z2488,Z2488⟩,⟨Z3696,(R Z7518 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z771,(R (R Z5001 u78 78) u127 127),Z771,Z771⟩,⟨Z1843,(R Z5686 u127 127),Z1843,Z1843⟩,⟨(R u56 Z2884 56),(R (R Z6548 u28 28) u92 92),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z4030,(R (R Z7733 u28 28) u92 92),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4467 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R Z5338 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z5864 u53 53),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4772 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6220 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,Z7262,Z3517,Z3517⟩⟩,⟨⟨Z543,(R (R Z4889 u50 50) u114 114),Z543,Z543⟩,⟨(R u65 Z1704 65),(R Z5601 u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6424 u99 99),Z2620,Z2620⟩,⟨Z3756,(R (R Z7589 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R (R Z5731 u38 38) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2952 121),(R Z6588 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z4099 u50 50) u78 78) u114 114),(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R (R (R Z4099 u50 50) u78 78) u114 114),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4590,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5375,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5990 u28 28) u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3352,(R (R Z6865 u99 99) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R Z4798 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1461,(R Z5508 u127 127),Z1461,Z1461⟩,⟨Z2402,Z6284,Z2402,Z2402⟩,⟨Z3575,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z618,(R Z4942 u78 78),Z618,Z618⟩,⟨(R Z1762 u114 114),(R (R Z5626 u50 50) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2672 56),Z6464,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3860,(R (R Z7614 u99 99) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5227 u22 22) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1954,(R (R Z5768 u50 50) u114 114),Z1954,Z1954⟩,⟨Z3018,(R (R Z6638 u99 99) u108 108),Z3018,Z3018⟩,⟨(R (R Z4240 u22 22) u53 53),(R (R Z7768 u28 28) u92 92),(R (R Z4240 u22 22) u53 53),(R (R Z4240 u22 22) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4347 u50 50) u114 114),Z7795,(R u1 Z13 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1995 7),(R (R (R Z5806 u50 50) u114 114) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6690 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4674 u50 50) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1202 56),(R Z5424 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2243,Z6052,Z2243,Z2243⟩,⟨Z3427,(R (R Z7000 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z469 74),Z4836,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1600 u93 93),(R Z5551 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2452 u127 127),(R Z6342 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3644,(R (R (R (R Z7449 u28 28) u80 80) u92 92) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R Z4981 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R (R Z5666 u50 50) u114 114),Z1827,Z1827⟩,⟨(R Z2851 u53 53),Z6516,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3992,(R (R Z7692 u28 28) u92 92),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4419 u93 93) u127 127),(R Z7831 u99 99),(R u65 Z29 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5319,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2061,(R (R (R Z5839 u50 50) u53 53) u114 114),Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R (R (R Z6783 u28 28) u80 80) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4737 u78 78) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R Z5448 u50 50) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6180,Z2259,Z2259⟩,⟨Z3471,(R Z7220 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z515,Z4868,Z515,Z515⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5577 u53 53) u93 93),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2504 u80 80),Z6394,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3713,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z777,(R (R (R Z5015 u50 50) u78 78) u114 114),Z777,Z777⟩,⟨Z1860,(R Z5692 u127 127),Z1860,Z1860⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨(R (R Z4056 u22 22) u78 78),(R (R (R Z7737 u28 28) u92 92) u108 108),(R (R Z4056 u22 22) u78 78),(R (R Z4056 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4492 u50 50) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5342,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z5956,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z331 71),(R Z4777 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z5486,Z1378,Z1378⟩,⟨Z2344,(R Z6236 u80 80),Z2344,Z2344⟩,⟨Z3545,(R Z7283 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z551,(R Z4897 u127 127),Z551,Z551⟩,⟨(R Z1734 u38 38),Z5609,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2644,(R Z6436 u108 108),Z2644,Z2644⟩,⟨Z3762,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5056 u78 78) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6598,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4119 u78 78) u127 127),(R (R Z7754 u28 28) u92 92),(R (R Z4119 u78 78) u127 127),(R (R Z4119 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4602,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),Z5390,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2180 74),Z5998,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3359,(R Z6878 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z364 71),Z4806,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,(R Z6300 u80 80),Z2407,Z2407⟩,⟨Z3593,(R (R Z7359 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨Z638,(R (R Z4952 u78 78) u93 93),Z638,Z638⟩,⟨Z1773,Z5633,Z1773,Z1773⟩,⟨(R u84 Z2701 84),Z6472,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3864,(R Z7628 u108 108),Z3864,Z3864⟩⟩,⟨⟨Z935,(R Z5240 u22 22),Z935,Z935⟩,⟨Z1963,(R (R Z5774 u50 50) u114 114),Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z6646 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4263,Z7773,Z4263,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4366 u127 127),(R Z7801 u99 99),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),(R Z5819 u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3118 u108 108),Z6704,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5429 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2247,(R (R Z6064 u28 28) u92 92),Z2247,Z2247⟩,⟨Z3434,(R (R Z7018 u99 99) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z481 74),Z4840,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1604 u127 127),(R Z5559 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,Z6360,Z2461,Z2461⟩,⟨Z3651,(R Z7453 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z5672,Z1831,Z1831⟩,⟨(R (R Z2873 u120 120) u127 127),Z6528,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z4004,(R (R Z7696 u28 28) u92 92),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4440,(R Z7844 u108 108),(R u65 Z33 65)⟩,⟨Z1053,(R Z5327 u93 93),Z1053,Z1053⟩,⟨Z2074,(R (R Z5849 u53 53) u127 127),Z2074,Z2074⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6805,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4744 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R Z5458 u38 38) u50 50) u114 114),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2264,Z6192,Z2264,Z2264⟩,⟨Z3491,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z523,(R Z4875 u127 127),Z523,Z523⟩,⟨Z1659,(R Z5587 u38 38),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6406,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3727,Z7531,Z3727,Z3727⟩⟩,⟨⟨Z783,(R (R Z5035 u78 78) u127 127),Z783,Z783⟩,⟨(R Z1867 u99 99),(R (R (R Z5697 u50 50) u114 114) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2940 57),(R (R Z6564 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4071 u78 78),(R (R (R Z7741 u28 28) u92 92) u99 99),(R Z4071 u78 78),(R Z4071 u78 78)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4556,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1125 u118 118),Z5347,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),(R Z5972 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3323,Z6853,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4783 u22 22) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5492,Z1386,Z1386⟩,⟨(R u126 Z2377 126),Z6252,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4924 u22 22) u78 78),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1743,Z5615,Z1743,Z1743⟩,⟨(R Z2660 u99 99),Z6444,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3824,Z7597,Z3824,Z3824⟩⟩,⟨⟨Z864,(R Z5209 u22 22),Z864,Z864⟩,⟨Z1911,(R (R Z5746 u38 38) u127 127),Z1911,Z1911⟩,⟨(R u121 Z2960 121),Z6612,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4208 u22 22),(R (R Z7760 u28 28) u92 92),(R Z4208 u22 22),(R Z4208 u22 22)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4627 u50 50) u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5397 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨Z3376,(R Z6928 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z386 u80 80),(R Z4813 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨Z2427,(R (R (R Z6310 u28 28) u80 80) u92 92),Z2427,Z2427⟩,⟨Z3610,(R Z7366 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4960 u50 50) u78 78) u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1789,(R (R (R Z5639 u50 50) u53 53) u114 114),Z1789,Z1789⟩,⟨Z2757,Z6484,Z2757,Z2757⟩,⟨Z3880,(R Z7639 u108 108),Z3880,Z3880⟩⟩,⟨⟨(R Z942 u20 20),(R Z5248 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5782 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3032 57),(R Z6660 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4292 u50 50) u114 114),(R (R Z7778 u99 99) u108 108),(R (R Z4292 u50 50) u114 114),(R (R Z4292 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4390 u93 93),(R Z7813 u108 108),(R u65 Z21 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5301 u22 22) u50 50) u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2023 71),(R (R (R Z5824 u50 50) u53 53) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6727 u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4690 u50 50) u114 114) u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1235,Z5434,Z1235,Z1235⟩,⟨Z2251,(R Z6076 u99 99),Z2251,Z2251⟩,⟨Z3445,(R (R Z7178 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R Z4848 u127 127),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5565 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6370,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3668,(R Z7459 u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4990 u78 78) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1835,Z5678,Z1835,Z1835⟩,⟨(R Z2877 u127 127),(R (R Z6538 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4018,(R Z7716 u99 99),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4447 u50 50) u114 114),Z7852,(R u1 Z38 1)⟩,⟨Z1072,(R Z5332 u93 93),Z1072,Z1072⟩,⟨(R Z2080 u120 120),(R (R (R Z5856 u50 50) u114 114) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6839 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4750 u78 78) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u74 Z1322 74),(R Z5472 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2310,Z6204,Z2310,Z2310⟩,⟨Z3501,(R (R Z7254 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z535,(R (R Z4883 u50 50) u114 114),Z535,Z535⟩,⟨(R u65 Z1692 65),(R (R Z5592 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6416,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3737,Z7538,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5041 u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5712 u38 38),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6576 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4087 u78 78),(R (R Z7746 u28 28) u92 92),(R Z4087 u78 78),(R Z4087 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4567 u50 50) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z5356,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5980,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z6858,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),Z4791,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1390 u92 92),(R (R (R Z5498 u50 50) u114 114) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2388 126),(R Z6268 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,(R Z7325 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z605,(R (R Z4935 u22 22) u78 78),Z605,Z605⟩,⟨Z1756,(R (R Z5619 u50 50) u114 114),Z1756,Z1756⟩,⟨(R Z2664 u99 99),(R (R Z6454 u28 28) u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3841,Z7603,Z3841,Z3841⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5221 u22 22) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1921,Z5759,Z1921,Z1921⟩,⟨(R u121 Z2964 121),Z6622,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4220 u22 22),(R (R (R Z7764 u28 28) u92 92) u108 108),(R Z4220 u22 22),(R Z4220 u22 22)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4647 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1169 71),(R (R Z5406 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,Z6018,Z2228,Z2228⟩,⟨Z3384,(R (R Z6972 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4821 u93 93),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1559,(R Z5524 u93 93),Z1559,Z1559⟩,⟨Z2432,(R (R Z6324 u80 80) u99 99),Z2432,Z2432⟩,⟨Z3616,(R Z7392 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z4966 u78 78) u93 93),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1819,(R Z5646 u127 127),Z1819,Z1819⟩,⟨(R Z2767 u118 118),Z6492,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3885,(R (R Z7649 u28 28) u92 92),Z3885,Z3885⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z5257 u22 22) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R Z5795 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6672,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4320,(R Z7783 u108 108),Z4320,Z4320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4340,(R Z7792 u108 108),(R u1 Z6 1)⟩,⟨Z969,(R Z5272 u22 22),Z969,Z969⟩,⟨(R u7 Z1990 7),(R (R Z5802 u50 50) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6684,Z3071,Z3071⟩⟩,⟨⟨Z194,Z4668,Z194,Z194⟩,⟨Z1177,(R Z5421 u93 93),Z1177,Z1177⟩,⟨(R (R Z2239 u99 99) u108 108),Z6036,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3422,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),Z4830,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,(R (R (R Z5538 u38 38) u53 53) u93 93),Z1574,Z1574⟩,⟨Z2449,(R (R Z6336 u80 80) u108 108),Z2449,Z2449⟩,⟨Z3633,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4977 u78 78) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1824,(R Z5661 u38 38),Z1824,Z1824⟩,⟨(R u56 Z2830 56),(R Z6506 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z3982 u22 22),(R (R Z7688 u28 28) u92 92),(R Z3982 u22 22),(R Z3982 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4402 u93 93),(R (R Z7828 u99 99) u108 108),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z5309 u22 22) u53 53) u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2052 u38 38),(R (R Z5834 u53 53) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3199 126),(R (R Z6769 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4732 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1270 121),Z5441,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨Z3458,(R (R Z7198 u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z493,(R (R Z4862 u50 50) u114 114),Z493,Z493⟩,⟨Z1641,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u114 114),Z1641,Z1641⟩,⟨(R Z2501 u108 108),(R Z6386 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3707,(R (R Z7522 u28 28) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z773,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),Z773,Z773⟩,⟨Z1844,(R (R Z5687 u50 50) u114 114),Z1844,Z1844⟩,⟨(R u56 Z2885 56),(R (R Z6550 u28 28) u92 92),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4042,(R (R (R Z7734 u28 28) u92 92) u99 99),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4468 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5339 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R (R Z5865 u53 53) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6845 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4774 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5480 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z6224,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3519,(R (R Z7274 u99 99) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z544,(R (R (R Z4890 u50 50) u53 53) u114 114),Z544,Z544⟩,⟨(R Z1706 u99 99),(R (R (R Z5602 u38 38) u50 50) u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2623,Z6426,Z2623,Z2623⟩,⟨Z3757,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5047 u53 53) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R (R (R Z5732 u38 38) u50 50) u114 114),Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z6592,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4100 u50 50) u78 78) u114 114),(R (R (R Z7751 u28 28) u92 92) u99 99),(R (R (R Z4100 u50 50) u78 78) u114 114),(R (R (R Z4100 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5376 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R Z5992 u28 28) u92 92),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3353,(R Z6867 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R Z4799 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5509 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,⟨Z3579,(R (R Z7356 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z620,(R (R (R Z4946 u50 50) u78 78) u114 114),Z620,Z620⟩,⟨(R Z1763 u114 114),Z5630,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2674,(R Z6466 u99 99),Z2674,Z2674⟩,⟨Z3861,(R Z7615 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R (R Z5229 u22 22) u50 50) u93 93) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,(R Z5770 u53 53),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R (R Z6640 u99 99) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4248 u22 22),(R Z7769 u99 99),(R Z4248 u22 22),(R Z4248 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4350,Z7796,(R u1 Z14 1)⟩,⟨(R u84 Z1002 84),(R Z5280 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),(R Z5816 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6694 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4675 u50 50) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5425 u50 50) u93 93) u114 114),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2244,Z6056,Z2244,Z2244⟩,⟨Z3428,Z7001,Z3428,Z3428⟩⟩,⟨⟨(R u74 Z470 74),(R Z4837 u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5553 u50 50) u93 93) u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z6348 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3645,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R Z4982 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,(R Z5668 u53 53),Z1828,Z1828⟩,⟨Z2863,(R Z6520 u108 108),Z2863,Z2863⟩,⟨(R Z3996 u93 93),(R (R (R Z7693 u28 28) u92 92) u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4420 u93 93) u127 127),(R Z7832 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5321 u50 50) u114 114),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2067,(R (R Z5841 u50 50) u114 114),Z2067,Z2067⟩,⟨(R u126 Z3205 126),Z6793,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4738 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u93 93),(R Z5453 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2260,Z6184,Z2260,Z2260⟩,⟨Z3472,(R (R Z7238 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨Z518,Z4869,Z518,Z518⟩,⟨(R Z1656 u80 80),(R (R Z5580 u93 93) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6398,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3715,(R (R Z7528 u28 28) u92 92),Z3715,Z3715⟩⟩,⟨⟨Z779,(R (R Z5020 u78 78) u127 127),Z779,Z779⟩,⟨Z1863,(R (R Z5693 u50 50) u114 114),Z1863,Z1863⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z6558 u28 28) u92 92),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R Z4060 u78 78),(R (R Z7738 u28 28) u92 92),(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4515 u38 38),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1116,Z5344,Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z5964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R Z6849 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4778 u22 22) u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,(R Z5487 u127 127),Z1379,Z1379⟩,⟨Z2345,Z6240,Z2345,Z2345⟩,⟨Z3546,(R Z7287 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z553,(R Z4899 u53 53),Z553,Z553⟩,⟨(R (R Z1735 u38 38) u50 50),Z5610,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2646,Z6438,Z2646,Z2646⟩,⟨Z3763,(R (R Z7594 u28 28) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5197 u22 22) u38 38),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,(R (R (R Z5741 u38 38) u50 50) u114 114),Z1903,Z1903⟩,⟨(R u121 Z2957 121),Z6600,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4120 u78 78) u127 127),(R (R (R Z7755 u28 28) u92 92) u108 108),(R (R Z4120 u78 78) u127 127),(R (R Z4120 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨Z163,Z4616,Z163,Z163⟩,⟨(R u7 Z1148 7),(R (R Z5391 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u108 108),(R Z6002 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3372,(R Z6879 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4807 u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1539 126),(R Z5513 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2413,(R Z6304 u80 80),Z2413,Z2413⟩,⟨Z3595,(R (R Z7360 u28 28) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4953 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1779,Z5636,Z1779,Z1779⟩,⟨(R u84 Z2702 84),Z6476,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3866,Z7630,Z3866,Z3866⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5241 u22 22) u50 50) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1965,(R (R (R Z5775 u50 50) u53 53) u114 114),Z1965,Z1965⟩,⟨(R u57 Z3029 57),(R Z6648 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4284,Z7774,Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4368 u127 127),Z7806,(R u1 Z18 1)⟩,⟨(R u84 Z1009 84),(R Z5296 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3119 u92 92),Z6708,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4686 u50 50) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨Z3437,(R Z7027 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z482 74),Z4842,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5560 u50 50) u93 93) u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2463,(R (R Z6362 u28 28) u92 92),Z2463,Z2463⟩,⟨Z3656,(R Z7456 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),(R Z4986 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,Z5673,Z1832,Z1832⟩,⟨(R Z2874 u120 120),Z6532,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4006 u38 38),Z7697,(R Z4006 u38 38),(R Z4006 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4441,Z7848,(R u65 Z34 65)⟩,⟨Z1056,(R Z5328 u93 93),Z1056,Z1056⟩,⟨(R Z2077 u120 120),(R Z5852 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3231,(R (R Z6808 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5460 u38 38) u53 53),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2267,(R (R Z6194 u28 28) u92 92),Z2267,Z2267⟩,⟨Z3495,(R (R Z7251 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z525,Z4876,Z525,Z525⟩,⟨(R u1 Z1663 1),Z5588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,(R Z7535 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z784,(R (R (R Z5036 u50 50) u78 78) u114 114),Z784,Z784⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5698 u53 53),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),(R (R Z6566 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4072 u78 78),(R (R Z7743 u28 28) u92 92),(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4560,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1126 u118 118),Z5350,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z6854,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R Z4785 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1387,(R (R Z5494 u50 50) u114 114),Z1387,Z1387⟩,⟨(R u126 Z2380 126),(R (R Z6256 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,(R Z7298 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u74 Z574 74),(R (R Z4925 u22 22) u78 78),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1749,(R Z5616 u127 127),Z1749,Z1749⟩,⟨Z2661,Z6446,Z2661,Z2661⟩,⟨Z3830,(R Z7598 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5216 u22 22) u50 50) u114 114),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1914,Z5754,Z1914,Z1914⟩,⟨(R u121 Z2961 121),(R Z6614 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4212 u22 22) u38 38),(R (R Z7761 u28 28) u92 92),(R (R Z4212 u22 22) u38 38),(R (R Z4212 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4636 u53 53),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1163 71),(R Z5402 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨Z3378,(R (R (R Z6936 u28 28) u80 80) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z387,(R Z4814 u93 93),Z387,Z387⟩,⟨Z1554,(R (R Z5517 u53 53) u93 93),Z1554,Z1554⟩,⟨Z2428,(R (R (R Z6312 u28 28) u80 80) u92 92),Z2428,Z2428⟩,⟨Z3613,Z7367,Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z4961 u78 78),Z654,Z654⟩,⟨Z1790,(R (R Z5641 u50 50) u114 114),Z1790,Z1790⟩,⟨Z2761,Z6486,Z2761,Z2761⟩,⟨Z3881,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3881,Z3881⟩⟩,⟨⟨Z943,(R Z5251 u22 22),Z943,Z943⟩,⟨(R Z1974 u118 118),(R (R Z5790 u50 50) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3034 57),Z6662,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4311 u127 127),(R Z7779 u99 99),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4392 u93 93),Z7817,(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z2024 u99 99),(R (R Z5826 u50 50) u114 114),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6748,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4691 u50 50) u114 114) u127 127),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u57 Z1239 57),Z5435,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,Z6080,Z2252,Z2252⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R Z4852 u38 38),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5566 u50 50) u93 93) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6374 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3689,(R Z7460 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4991 u38 38) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,(R Z5679 u127 127),Z1836,Z1836⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨Z4020,(R Z7719 u108 108),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4456 u53 53),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u93 93),(R Z5333 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2081 u120 120),(R (R (R Z5858 u50 50) u53 53) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6840 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4769 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u74 Z1331 74),Z5473,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6208 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7255 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z538,Z4884,Z538,Z538⟩,⟨(R u65 Z1694 65),(R Z5597 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u114 114),Z6418,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3739,(R (R Z7568 u28 28) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),(R Z5717 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4091 u78 78),(R (R Z7747 u28 28) u92 92),(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4568 u50 50) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5357 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z5984,Z2131,Z2131⟩,⟨Z3339,(R Z6859 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),Z4792,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u92 92),(R Z5499 u53 53),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2391 126),Z6272,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,(R Z7328 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z606,(R Z4937 u78 78),Z606,Z606⟩,⟨(R Z1759 u114 114),Z5623,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2665 u99 99),(R (R Z6456 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3854,Z7604,Z3854,Z3854⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5222 u22 22) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1922,(R Z5760 u127 127),Z1922,Z1922⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6628,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4224 u22 22),(R (R (R Z7765 u28 28) u92 92) u108 108),(R Z4224 u22 22),(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨Z185,(R Z4648 u127 127),Z185,Z185⟩,⟨(R u71 Z1171 71),(R (R (R Z5407 u50 50) u114 114) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,Z6020,Z2234,Z2234⟩,⟨Z3385,(R (R Z6982 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4824 u93 93),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1560,(R (R (R Z5526 u50 50) u93 93) u114 114),Z1560,Z1560⟩,⟨Z2434,(R Z6328 u80 80),Z2434,Z2434⟩,⟨Z3618,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z705,(R (R Z4967 u78 78) u93 93),Z705,Z705⟩,⟨Z1820,(R (R Z5649 u53 53) u127 127),Z1820,Z1820⟩,⟨(R Z2769 u118 118),(R (R Z6494 u28 28) u92 92),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3886,(R (R Z7650 u28 28) u92 92),Z3886,Z3886⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),(R (R Z5796 u50 50) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),(R Z6676 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4324,(R Z7787 u108 108),Z4324,Z4324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4344,(R Z7793 u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R Z5275 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),(R (R (R Z5803 u50 50) u53 53) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3079,Z6686,Z3079,Z3079⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5422 u93 93),Z1182,Z1182⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6044 u80 80),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3424,(R (R Z6998 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4832 u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,(R (R (R Z5545 u50 50) u93 93) u114 114),Z1584,Z1584⟩,⟨(R Z2450 u127 127),(R Z6338 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3641,(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z5663,Z1825,Z1825⟩,⟨(R u56 Z2832 56),(R Z6508 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z3984 u22 22),(R (R Z7689 u28 28) u92 92),(R Z3984 u22 22),(R Z3984 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4405 u53 53) u93 93),(R (R Z7829 u99 99) u108 108),(R u65 Z27 65)⟩,⟨Z1023,(R Z5313 u93 93),Z1023,Z1023⟩,⟨Z2057,(R Z5837 u127 127),Z2057,Z2057⟩,⟨(R u126 Z3200 126),(R Z6772 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4734 u22 22) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5442 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2257,Z6172,Z2257,Z2257⟩,⟨Z3469,(R Z7199 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z503,Z4866,Z503,Z503⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5575 u50 50) u93 93) u114 114),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6390,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3708,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z774,(R (R Z5007 u38 38) u78 78),Z774,Z774⟩,⟨Z1856,(R Z5689 u53 53),Z1856,Z1856⟩,⟨(R u56 Z2888 56),(R (R Z6552 u28 28) u92 92),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4046 u127 127),(R (R Z7735 u28 28) u92 92),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4478,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1108,Z5340,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5871 u53 53) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R (R Z6846 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),(R Z4775 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5482 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z6226,Z2336,Z2336⟩,⟨Z3521,(R Z7276 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z545,(R (R Z4892 u50 50) u114 114),Z545,Z545⟩,⟨Z1712,(R (R Z5607 u38 38) u127 127),Z1712,Z1712⟩,⟨Z2632,Z6428,Z2632,Z2632⟩,⟨Z3759,(R (R Z7591 u28 28) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5050 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R Z5736 u38 38),Z1899,Z1899⟩,⟨(R u121 Z2954 121),Z6594,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4108 u53 53) u78 78),(R (R (R Z7752 u28 28) u92 92) u99 99),(R (R Z4108 u53 53) u78 78),(R (R Z4108 u53 53) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4599 u50 50) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5381 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u74 Z2169 74),Z5994,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3355,(R Z6874 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),Z4800,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5510 u38 38) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z6292,Z2404,Z2404⟩,⟨Z3589,(R (R Z7357 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z621,(R Z4950 u78 78),Z621,Z621⟩,⟨(R Z1764 u114 114),(R Z5631 u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2683 56),(R Z6468 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3862,(R Z7623 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5231 u22 22) u53 53) u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1959,Z5772,Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R Z6642 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4252 u22 22) u127 127),Z7771,(R (R Z4252 u22 22) u127 127),(R (R Z4252 u22 22) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4356 u53 53),(R Z7798 u99 99),(R u1 Z15 1)⟩,⟨(R u84 Z1003 84),(R (R Z5284 u22 22) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),(R (R Z5817 u50 50) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6700 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4676 u50 50) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5426 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,Z6060,Z2245,Z2245⟩,⟨Z3430,(R Z7005 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u74 Z476 74),(R Z4838 u38 38),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5555 u53 53) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,⟨Z3647,(R (R (R Z7451 u28 28) u80 80) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R Z4983 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z5670,Z1829,Z1829⟩,⟨Z2864,Z6524,Z2864,Z2864⟩,⟨Z3997,(R (R Z7694 u28 28) u92 92),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4421,Z7835,(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),Z5325,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2069,(R (R (R Z5842 u50 50) u114 114) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3206 126),(R Z6799 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4739 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,(R Z5455 u38 38),Z1288,Z1288⟩,⟨Z2261,Z6188,Z2261,Z2261⟩,⟨Z3475,(R Z7244 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z519,(R (R Z4870 u50 50) u114 114),Z519,Z519⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R Z5583 u53 53) u93 93) u127 127),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6400,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3722,(R (R Z7529 u28 28) u92 92),Z3722,Z3722⟩⟩,⟨⟨Z780,(R (R (R Z5023 u50 50) u78 78) u114 114),Z780,Z780⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z5694 u50 50) u53 53) u114 114),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 Z2897 56),(R (R Z6560 u28 28) u92 92),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4064 u78 78),(R (R Z7739 u28 28) u92 92),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4530 u38 38) u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z5345,Z1119,Z1119⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6851,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z333 71),(R Z4779 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,(R (R Z5488 u50 50) u114 114),Z1384,Z1384⟩,⟨Z2346,Z6244,Z2346,Z2346⟩,⟨Z3547,(R Z7288 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z555,(R Z4903 u127 127),Z555,Z555⟩,⟨Z1739,(R (R Z5611 u50 50) u114 114),Z1739,Z1739⟩,⟨Z2652,Z6440,Z2652,Z2652⟩,⟨Z3764,(R (R Z7595 u28 28) u92 92),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),Z1905,Z1905⟩,⟨(R u121 Z2958 121),(R Z6602 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4196 u22 22),(R (R Z7756 u28 28) u92 92),(R Z4196 u22 22),(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4619 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),Z5395,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R Z6004 u99 99),Z2189,Z2189⟩,⟨Z3373,(R (R Z6907 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),Z4811,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R Z5514 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R Z6306 u80 80),Z2423,Z2423⟩,⟨Z3596,(R (R Z7361 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4954 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1787,(R Z5637 u127 127),Z1787,Z1787⟩,⟨(R u84 Z2712 84),(R Z6480 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3868,Z7631,Z3868,Z3868⟩⟩,⟨⟨(R Z940 u20 20),(R Z5245 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,(R (R Z5777 u50 50) u114 114),Z1968,Z1968⟩,⟨(R u57 Z3030 57),(R Z6652 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4290 u50 50) u114 114),Z7775,(R (R Z4290 u50 50) u114 114),(R (R Z4290 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4371 u93 93),(R Z7808 u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1012 84),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),(R Z5822 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6710,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z247,(R (R Z4687 u50 50) u114 114),Z247,Z247⟩,⟨(R u84 Z1225 84),Z5431,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2249,Z6072,Z2249,Z2249⟩,⟨Z3441,(R Z7031 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4843 u50 50) u114 114),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1606,(R Z5561 u93 93),Z1606,Z1606⟩,⟨Z2472,(R (R Z6364 u28 28) u92 92),Z2472,Z2472⟩,⟨Z3661,(R (R Z7457 u80 80) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4987 u53 53) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R (R Z5674 u50 50) u114 114),Z1833,Z1833⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6534 u28 28) u92 92),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z4010,(R Z7701 u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z35,Z4443,(R Z7849 u108 108),Z35⟩,⟨Z1062,(R (R Z5329 u38 38) u93 93),Z1062,Z1062⟩,⟨Z2078,(R (R (R Z5853 u50 50) u53 53) u114 114),Z2078,Z2078⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6819 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4746 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5463 u38 38) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2268,(R (R Z6196 u28 28) u92 92),Z2268,Z2268⟩,⟨Z3498,(R (R Z7252 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z526,(R (R Z4877 u50 50) u114 114),Z526,Z526⟩,⟨(R u1 Z1666 1),Z5589,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R (R Z6410 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z7536,Z3733,Z3733⟩⟩,⟨⟨Z811,(R Z5037 u78 78),Z811,Z811⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5704 u53 53) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z2946 57),(R (R Z6568 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4083 u78 78),(R (R (R Z7744 u28 28) u92 92) u108 108),(R Z4083 u78 78),(R Z4083 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u118 118),(R Z5351 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2125 121),Z5976,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z6855,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),Z4786,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1388 u92 92),(R (R (R Z5495 u50 50) u53 53) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2382 126),Z6260,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3564,(R (R Z7303 u80 80) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),(R (R Z4930 u22 22) u78 78),(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1751,Z5617,Z1751,Z1751⟩,⟨(R Z2662 u99 99),Z6448,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3835,(R Z7601 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5217 u22 22),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1919,(R (R Z5755 u50 50) u114 114),Z1919,Z1919⟩,⟨(R u121 Z2962 121),(R Z6616 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4214 u22 22),(R (R Z7762 u28 28) u92 92),(R Z4214 u22 22),(R Z4214 u22 22)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4644,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1165 71),(R (R Z5403 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z6014 u108 108),Z2207,Z2207⟩,⟨Z3380,(R (R Z6961 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4815 u38 38) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z5519 u93 93),Z1557,Z1557⟩,⟨Z2429,(R Z6316 u80 80),Z2429,Z2429⟩,⟨Z3614,Z7368,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4964 u78 78),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1791,(R (R (R Z5642 u50 50) u114 114) u127 127),Z1791,Z1791⟩,⟨Z2764,Z6488,Z2764,Z2764⟩,⟨Z3882,(R (R Z7647 u28 28) u92 92),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z944 84),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1975 u118 118),(R Z5792 u53 53),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4312 u127 127),(R Z7780 u99 99),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4396 u93 93),(R (R Z7823 u99 99) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),(R (R Z5303 u22 22) u53 53),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2030,(R (R (R Z5827 u50 50) u114 114) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6749 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4692 u50 50) u114 114) u127 127),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u57 Z1242 57),(R (R Z5437 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,Z6084,Z2253,Z2253⟩,⟨Z3452,(R Z7184 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u74 Z490 74),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5570 u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6376 u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3690,(R (R Z7483 u80 80) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R Z754 u80 80),(R Z4994 u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1837,Z5680,Z1837,Z1837⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨Z4024,(R Z7729 u108 108),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4461,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u93 93),(R (R (R Z5334 u50 50) u93 93) u114 114),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4770 u22 22) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1336 u92 92),Z5474,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6212,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,(R Z7258 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z540,Z4887,Z540,Z540⟩,⟨(R u65 Z1695 65),(R Z5598 u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6420,Z2613,Z2613⟩,⟨Z3741,(R (R Z7578 u28 28) u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5719 u38 38) u50 50) u114 114),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2950 121),Z6584,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4092 u78 78),(R (R (R Z7748 u28 28) u92 92) u99 99),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4584,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5986,Z2136,Z2136⟩,⟨Z3341,Z6861,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4793 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1392 u92 92),(R Z5502 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2396 u78 78),Z6276,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3570,(R (R Z7343 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z609,(R (R Z4938 u78 78) u93 93),Z609,Z609⟩,⟨Z1760,(R Z5624 u127 127),Z1760,Z1760⟩,⟨Z2666,Z6460,Z2666,Z2666⟩,⟨Z3858,(R Z7608 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z895,(R (R Z5223 u22 22) u93 93),Z895,Z895⟩,⟨Z1923,(R (R Z5762 u50 50) u114 114),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6632 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4228 u22 22),(R (R Z7766 u28 28) u92 92),(R Z4228 u22 22),(R Z4228 u22 22)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4650 u50 50) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1172 71),(R Z5417 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6022,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3386,(R (R Z6992 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4825 u93 93) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1565,(R (R Z5531 u93 93) u127 127),Z1565,Z1565⟩,⟨Z2438,(R Z6330 u80 80),Z2438,Z2438⟩,⟨Z3619,(R Z7418 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4968 u38 38) u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,(R Z5652 u127 127),Z1821,Z1821⟩,⟨(R Z2770 u118 118),(R (R Z6496 u28 28) u92 92),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3939,Z7659,Z3939,Z3939⟩⟩,⟨⟨(R u84 Z950 84),(R Z5268 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),(R Z5798 u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z6678,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4328 u38 38),Z7788,(R Z4328 u38 38),(R Z4328 u38 38)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37530 ok37530)
