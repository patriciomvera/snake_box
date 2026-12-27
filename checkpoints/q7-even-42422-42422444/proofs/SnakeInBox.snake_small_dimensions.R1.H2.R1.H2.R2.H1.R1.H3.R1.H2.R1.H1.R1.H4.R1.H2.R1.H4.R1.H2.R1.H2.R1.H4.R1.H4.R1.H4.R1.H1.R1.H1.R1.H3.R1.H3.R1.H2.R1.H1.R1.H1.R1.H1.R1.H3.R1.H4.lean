import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94561892663307) (lf 999887084515426336) (lf 155653)) (node (lf 1008911880453062800) (lf 8264952078723155656732) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55530505183301) (lf 9150548930943806783542) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507191877809) (lf 1130525561656688652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000833945388945089052676) (lf 105562445267008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 85769021243420) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 126459138834490) (lf 6375989323) (lf 6375989323)) (node (lf 17248952513) (lf 1130514568285077542) (lf 17248952513) (lf 17248952513))) (node (node (lf 29139004497941) (lf 136354878021752) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 1035945573582815276) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882121) (lf 963880278534307912) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244331) (lf 738665111585325064) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 8412580072309605793816) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581209) (lf 1080962874132234292) (lf 1581209) (lf 1581209)) (node (lf 15504007363) (lf 1026938369899003990) (lf 15504007363) (lf 15504007363)) (node (lf 3441009) (lf 6493947549655459119124) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 819754097556504628) (lf 7453250308979743342630) (lf 1597603)) (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 15503909071) (lf 1080990366620844086) (lf 15503909071) (lf 15503909071)) (node (lf 2023651) (lf 1130491477466808342) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 1080973869248479243) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 9150666010240467468316) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 9150485886046581620800) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 1130514568956166192) (lf 3547567) (lf 3547567))) (node (node (lf 12147925125) (lf 8855139800492854706200) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607889) (lf 1117019162968784940) (lf 132504104607889) (lf 132504104607889)) (node (lf 794715) (lf 8855464086054305038408) (lf 794715) (lf 794715)) (node (lf 3408183) (lf 936823496263729160) (lf 3408183) (lf 3408183))) (node (node (lf 1946378261) (lf 126454038364184) (lf 1946378261) (lf 1946378261)) (node (lf 864795044384964764) (lf 1035953270701195316) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 129757741613220) (lf 136354877866074) (lf 129757741613220) (lf 129757741613220)) (node (lf 3187075) (lf 693636811892932630) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 1116991672963498036) (lf 8191291221909447508030) (lf 10000375941)) (node (lf 12148056197) (lf 8265006121918684200988) (lf 12148056197) (lf 12148056197)) (node (lf 14027399365) (lf 963880277192015930) (lf 14027399365) (lf 14027399365)) (node (lf 7986667575) (lf 1130500273828397082) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 136347495530507) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 8412535047308448284716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080978823360086160) (lf 1008911876090445888) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3244303) (lf 138002265997386) (lf 3244303) (lf 3244303))) (node (node (lf 117657945956498) (lf 8264952076524132401176) (lf 117657945956498) (lf 117657945956498)) (node (lf 169328347856916) (lf 900818886352912436) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376054863) (lf 125351037190220) (lf 6376054863) (lf 6376054863)) (node (lf 3227973) (lf 6272613637970259607564) (lf 3227973) (lf 3227973))) (node (node (lf 4228128799) (lf 1116976278525394968) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 7379562420672666271798) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630361895557480490) (lf 1117018059967381604) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 819738704393715736) (lf 82470352125974) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 13490135177) (lf 9328754746) (lf 114356189331536) (lf 13490135177)) (node (lf 12282355879) (lf 85767947386908) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 117653784674362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105595) (lf 137999447425056) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 9329000538) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 900814488574951468) (lf 16040468655) (lf 16040468655)) (node (lf 1720468) (lf 1080990367291932736) (lf 1720468) (lf 1720468)) (node (lf 3244315) (lf 666607517547266056) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421454868) (lf 864774695634288664) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12282388647) (lf 864790091615698996) (lf 12282388647) (lf 12282388647)) (node (lf 53332287299617) (lf 136354877866060) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293535) (lf 792710507210866700) (lf 3293535) (lf 3293535))) (node (node (lf 87045020344130017658339344) (lf 7084324429206577840156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595480224) (lf 900819988146356278) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131957436235982) (lf 1130517864806744072) (lf 131957436235982) (lf 131957436235982)) (node (lf 85771235573788) (lf 8191210137324945391642) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 548883) (lf 94563100622855) (lf 6494019616045590200356) (lf 548883)) (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 100062672404534) (lf 15369543875) (lf 15369543875)) (node (lf 1153054011731837104) (lf 1130488178797658132) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6346382602072256233604) (lf 109956263641095) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1035951070067294236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 131956831289402) (lf 1712335) (lf 1712335)) (node (lf 3219847) (lf 137999850209318) (lf 3219847) (lf 3219847))) (node (node (lf 10268876947) (lf 1117024658312331376) (lf 10268876947) (lf 10268876947)) (node (lf 12953460911) (lf 94565114265644) (lf 12953460911) (lf 12953460911)) (node (lf 53332287234073) (lf 1026930672914874440) (lf 53332287234073) (lf 53332287234073)) (node (lf 3457325) (lf 792708307113869320) (lf 3457325) (lf 3457325))) (node (node (lf 85232590831888008332066826) (lf 900803493458673688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 8412679166894570913844) (lf 34638576115755) (lf 34638576115755)) (node (lf 57731139264549) (lf 1080981565830152278) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359091) (lf 6272613642368306118676) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 900818886352863239) (lf 792726999885283370) (lf 1409359877)) (node (lf 55528894341157) (lf 963856087936090140) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178882) (lf 9150666024534118629430) (lf 126458200178882) (lf 126458200178882)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 9328869452) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 7379508371979579588652) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1026926274868248640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 138000521297968) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 774702703892070424) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 7084369478396991160372) (lf 3959857203) (lf 3959857203)) (node (lf 794653) (lf 1117019164847833160) (lf 794653) (lf 794653)) (node (lf 3391803) (lf 6272559594774731063308) (lf 3391803) (lf 3391803))) (node (node (lf 88521223397525) (lf 963853889181499416) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 9150666023434607001652) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040911015) (lf 1035953273653985376) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 6272631657866327261206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 864791193341919286) (lf 999903577860980798) (lf 13221666949)) (node (lf 125906229502117) (lf 8855301932278463594524) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699776136) (lf 126457259556922) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577781975) (lf 137999044771866) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1026938372113596502) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 900814488306401324) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1080969471202115648) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 1130525566220091472) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 9150395792063801491480) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 1026919677798334516) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034212566) (lf 136347495645260) (lf 15034212566) (lf 15034212566)) (node (lf 3244363) (lf 7010501415318493364236) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 8855446045267516456984) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 8265006136212335362102) (lf 175926223028272) (lf 175926223028272)) (node (lf 131957302001836) (lf 1117024657037197418) (lf 131957302001836) (lf 131957302001836)) (node (lf 83568923705351) (lf 7010483408616565243930) (lf 83568923705351) (lf 83568923705351)))) (node (node (node (lf 221195) (lf 125351036928011) (lf 130849266532440) (lf 221195)) (node (lf 1035927981531652258) (lf 85769021128732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113263322349706) (lf 1080981565829988410) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105533) (lf 1130494776941264932) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 136348770959450) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 963880277192048712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 6272568599774962565128) (lf 3211553) (lf 3211553))) (node (node (lf 84122774184073) (lf 83568923983896) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 900818887560986676) (lf 105015642742935) (lf 105015642742935)) (node (lf 140752589668560) (lf 1008923970718351446) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391845) (lf 8781559983183671934988) (lf 3391845) (lf 3391845))) (node (node (lf 87046201075363972785569808) (lf 774704903854850076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11880144581317376901187) (lf 100061598548022) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 131407076245678) (lf 1130534357481406472) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235835932) (lf 7453223284083444187168) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1204357) (lf 94564040146951) (lf 8781415881189735350308) (lf 1204357)) (node (lf 12013838499) (lf 819740899189112860) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1035951071812124726) (lf 15369543813) (lf 15369543813)) (node (lf 1153054011597390000) (lf 1130496974890811412) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 774704907278172292) (lf 963880280748900424) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 783720904639398026) (lf 1035953269090582556) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 900825483691229248) (lf 14966972619) (lf 14966972619)) (node (lf 3285391) (lf 1130514568553513002) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 7084252369413516525592) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 1035951071141036076) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987498008) (lf 1117002666804461640) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260721) (lf 8781505937789120135176) (lf 3260721) (lf 3260721))) (node (node (lf 10470252682) (lf 8412616101106624823320) (lf 10470252682) (lf 10470252682)) (node (lf 1414164371814563866) (lf 1026919677798596660) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 1080987063388209242) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3252619) (lf 6272640663966070390804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 98965375254580) (lf 909820590197129258) (lf 2483134469)) (node (lf 12148056227) (lf 126454306652188) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 105559156588602) (lf 44535120437257) (lf 44535120437257)) (node (lf 1728691) (lf 137998776336406) (lf 1728691) (lf 1728691))) (node (node (lf 113261375783050) (lf 125351037075467) (lf 113261375783050) (lf 113261375783050)) (node (lf 97318390243469) (lf 1035926881884864556) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595529) (lf 1116998268757835840) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178765) (lf 1130517868430622782) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 1035922482496110616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 819754094268170292) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034775) (lf 117653784674380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211583) (lf 675616915825278988) (lf 3211583) (lf 3211583))) (node (node (lf 103914654638229) (lf 963853890255241240) (lf 103914654638229) (lf 103914654638229)) (node (lf 34638576148511) (lf 963870381587251254) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454227529) (lf 1080990369439416416) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539327) (lf 765694405930991638) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 1026920779927552054) (lf 936856481612562500) (lf 319495)) (node (lf 1368103) (lf 900805693421453340) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 117653516156986) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 1130493677161185312) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 123151745499147) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 1080958476085575724) (lf 4228243499) (lf 4228243499)) (node (lf 12470404365078690807826) (lf 1008911876761583680) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3162391) (lf 16845176920) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 819738700165857304) (lf 18143619768329) (lf 18143619768329)) (node (lf 846776247694688404) (lf 1116991671687921716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1843297) (lf 1080987063388209228) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 6494019602851450667020) (lf 3359063) (lf 3359063))) (node (node (lf 1318945) (lf 8855464059666025971736) (lf 1318945) (lf 1318945)) (node (lf 12953575601) (lf 8855301946572114755638) (lf 12953575601) (lf 12953575601)) (node (lf 62129856929839) (lf 1130488177992351752) (lf 62129856929839) (lf 62129856929839)) (node (lf 83572212711448) (lf 738675007189975066) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 1269899) (lf 9329000506) (lf 1269899) (lf 1269899)) (node (lf 1450151) (lf 8265105201110486532124) (lf 1450151) (lf 1450151)) (node (lf 5167996997) (lf 7114276922) (lf 5167996997) (lf 5167996997)) (node (lf 210014640652382) (lf 1130514568150859812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 94564040409132) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822102) (lf 126457259589704) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3260709) (lf 675614716802023432) (lf 3260709) (lf 3260709))) (node (node (lf 10268893321) (lf 83569997725720) (lf 10268893321) (lf 10268893321)) (node (lf 16711606453) (lf 8855337974269622157364) (lf 16711606453) (lf 16711606453)) (node (lf 140752589553824) (lf 1080981565830021206) (lf 140752589553824) (lf 140752589553824)) (node (lf 3359083) (lf 5682272796012252938260) (lf 3359083) (lf 3359083))) (node (node (lf 123705863938193) (lf 9150359765465805717532) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 100062672289846) (lf 15235326147) (lf 15235326147)) (node (lf 62129856716849) (lf 1130493675819008012) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080949681804935196) (lf 792721502327144480) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 1335435) (lf 1026915282369413164) (lf 855774096133701668) (lf 1335435)) (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 14430101705) (lf 1035953270835413046) (lf 14430101705) (lf 14430101705)) (node (lf 811059) (lf 1130517865612050452) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1008916277022687304) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 1080990364876013596) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8412616123096857378880) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 138000118644778) (lf 3350935) (lf 3350935))) (node (node (lf 12147957909) (lf 702645110793535512) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833297) (lf 1026915280154820652) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087579) (lf 8855446071655795523656) (lf 6376087579) (lf 6376087579)) (node (lf 3424565) (lf 882780300735184904) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 963853888912982040) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1116991671688183860) (lf 12953559197) (lf 12953559197)) (node (lf 129757741859012) (lf 1080989262411497562) (lf 129757741859012) (lf 129757741859012)) (node (lf 3449251) (lf 7010555462912068419604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 1026919677798285323) (lf 936845485422542896) (lf 9463472261)) (node (lf 125906229436579) (lf 7379562406379015110684) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333810761) (lf 105560230330426) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147479) (lf 1130491477735243802) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 7114162183) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 7379517379178834346028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178546321) (lf 1035945574924992576) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 118207768879251) (lf 7379508360984463310872) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 819754095341912116) (lf 12282388627) (lf 12282388627)) (node (lf 6510338079) (lf 117654858416204) (lf 6510338079) (lf 6510338079)) (node (lf 3440961) (lf 6272586616372495335436) (lf 3440961) (lf 3440961))) (node (node (lf 846763051944411276) (lf 1026904284635807768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96111964126363120197550110) (lf 126456051482678) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 126459138883684) (lf 61030076604459) (lf 61030076604459)) (node (lf 774702708119928856) (lf 8191210135125922136086) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772475125814) (lf 999910174259609674) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 900805694495195164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 15435661370) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307161176) (lf 1130507970812559392) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027071633) (lf 15435776011) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 864785692495446060) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 1026926275271098432) (lf 14430134467) (lf 14430134467)) (node (lf 3424537) (lf 138004682096744) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 1035927980054331416) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578662) (lf 864790090541957172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018385) (lf 1080989262411497548) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178845) (lf 765688909446594572) (lf 3178845) (lf 3178845))) (node (node (lf 53328528777241) (lf 1117019161626607640) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559201) (lf 900819987072614454) (lf 12953559201) (lf 12953559201)) (node (lf 7449960495) (lf 1130496974085505032) (lf 7449960495) (lf 7449960495)) (node (lf 1116976279800709144) (lf 7010528444612839030810) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 24740152582149) (lf 900825487919087680) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879620745) (lf 8855401011470265925660) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 126458870366266) (lf 1695823) (lf 1695823)) (node (lf 17249018097) (lf 1130534359360454692) (lf 17249018097) (lf 17249018097))) (node (node (lf 7748434236364146507923) (lf 1080989262411497479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 1080958476085723180) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951382) (lf 963880277460566088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260711) (lf 6272586614173472079880) (lf 3260711) (lf 3260711))) (node (node (lf 10805780617) (lf 864774696439644184) (lf 10805780617) (lf 10805780617)) (node (lf 1581237) (lf 1008905279020564532) (lf 1581237) (lf 1581237)) (node (lf 7181459523) (lf 1008923971389489238) (lf 7181459523) (lf 7181459523)) (node (lf 3244399) (lf 7453160227091591118868) (lf 3244399) (lf 3244399))) (node (node (lf 123708011454609) (lf 7379508363183486566428) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 8412679167994082541622) (lf 15235375299) (lf 15235375299)) (node (lf 1657386792661942320) (lf 1130507969470382092) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 810742500255236140) (lf 855771897110446112) (lf 810742500255236140) (lf 810742500255236140)))))) (node (node (node (node (node (lf 286725) (lf 94567328596012) (lf 87967910264864) (lf 286725)) (node (lf 1008911880453030032) (lf 8412526031313100505116) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11953832472922519257092) (lf 1008906378532306998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132507057660081) (lf 137998105378828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81000834017446539126980612) (lf 1080969471201902603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 1080949679992815644) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 125351439925306) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 1130517866820010022) (lf 17248821441) (lf 17248821441))) (node (node (lf 29138736029701) (lf 131948912394247) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124835161333678096) (lf 8855401020266358947884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106505241) (lf 8855401035659521736776) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260715) (lf 6272640657369000624136) (lf 3260715) (lf 3260715))) (node (node (lf 50031738740763) (lf 1035933477612552216) (lf 50031738740763) (lf 50031738740763)) (node (lf 2040001) (lf 1116991671688069172) (lf 2040001) (lf 2040001)) (node (lf 15504007331) (lf 8855464093750886432854) (lf 15504007331) (lf 15504007331)) (node (lf 3457393) (lf 7010456383720266088468) (lf 3457393) (lf 3457393)))) (node (node (node (lf 873787397950750852) (lf 98965375107124) (lf 855775195645329446) (lf 873787397950750852)) (node (lf 29140078338083) (lf 864776894657544220) (lf 29140078338083) (lf 29140078338083)) (node (lf 117661570236610) (lf 1117019163639873590) (lf 117661570236610) (lf 117661570236610)) (node (lf 2023635) (lf 1130493676490096662) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 117657073008716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 6715425585324827770924) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192781) (lf 963875879145537600) (lf 62128917192781) (lf 62128917192781)) (node (lf 3383707) (lf 1130517867491098672) (lf 3383707) (lf 3383707))) (node (node (lf 6641530511650192507012) (lf 9150287705672744402968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 1080958476085968940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745549) (lf 9150611991234194735176) (lf 745549) (lf 745549)) (node (lf 3424567) (lf 74773770731528) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 83569997873176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 16040911075) (lf 131948912394330) (lf 16040911075) (lf 16040911075)) (node (lf 3219847) (lf 6272613643467817746454) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 100059450884103) (lf 936853183077679166) (lf 11074117765)) (node (lf 15369412773) (lf 8412580074508629049372) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 109957203165242) (lf 13490495625) (lf 13490495625)) (node (lf 16712130791) (lf 1130507970409906202) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 136348770959436) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 819749697295401004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898670224) (lf 1026926274868363328) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260687) (lf 1130525565817438282) (lf 3260687) (lf 3260687))) (node (node (lf 963870386017198226) (lf 8412526029114077249560) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1387137825643986964) (lf 98961147248692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376054815) (lf 15435776076) (lf 6376054815) (lf 6376054815)) (node (lf 3342661) (lf 7010483400919983849484) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 8412724187497681911832) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 864791189114060854) (lf 12819284142) (lf 12819284142)) (node (lf 16175177957) (lf 131956831289450) (lf 16175177957) (lf 16175177957)) (node (lf 83572212318232) (lf 6051252716781923729434) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 900803498022609028) (lf 117657073008698) (lf 1071971067906162768) (lf 900803498022609028)) (node (lf 15503646887) (lf 1008892084881031196) (lf 15503646887) (lf 15503646887)) (node (lf 113263322349706) (lf 1008923970718318650) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056429) (lf 1130525562998865952) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 131948912263175) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 7896107278036934131756) (lf 11745452199) (lf 11745452199)) (node (lf 14094467220) (lf 1117019164310962240) (lf 14094467220) (lf 14094467220)) (node (lf 3277083) (lf 5682272789415183171592) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454856) (lf 900803493190123544) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388631) (lf 8855301945472603127860) (lf 12282388631) (lf 12282388631)) (node (lf 123710025113761) (lf 131948912394316) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 855760900920426508) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 7379472334386467536924) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 8855337975369133785142) (lf 5033730115) (lf 5033730115)) (node (lf 131957436235950) (lf 137997836812296) (lf 131957436235950) (lf 131957436235950)) (node (lf 864776899690758172) (lf 909811793030365210) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548899) (lf 94563100622859) (lf 7010528450110397169700) (lf 548899)) (node (lf 2886000675) (lf 819740897981153308) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 1080963973643976758) (lf 15369576645) (lf 15369576645)) (node (lf 1085498367919390896) (lf 1130491477332590612) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 702640716170477700) (lf 109960491532360) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 1008892085552283676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 136354877866042) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 1130534359494672422) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626131) (lf 6346382606463792283672) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 1080958476085837868) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 126457259704392) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178801) (lf 8781442887394336833544) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897477251082) (lf 7896107267041817853976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 1035945574119686196) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 1026943867054456922) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391859) (lf 7010483405318030360596) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 900818890849321012) (lf 7453340383171314171946) (lf 2483101701)) (node (lf 55528894275589) (lf 85767947239452) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 900825483422728250) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 1130507970141470742) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 123151745384455) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 810742496027377708) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461298487312) (lf 126456722718784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260681) (lf 1130534360165761072) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 7895981166252251250712) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 7379517383576880857140) (lf 3557187603) (lf 3557187603)) (node (lf 630813) (lf 1080973869248757832) (lf 630813) (lf 630813)) (node (lf 3440955) (lf 7010429357724455305228) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397517) (lf 8265105198911463276568) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 864791188308705334) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577781927) (lf 8855464099248444571744) (lf 16577781927) (lf 16577781927)) (node (lf 3408255) (lf 738672808166719510) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 100064886882358) (lf 1071961172301643838) (lf 13221798021)) (node (lf 125905692565637) (lf 9150449837458353291292) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 109958276907066) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 1130525562596212762) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 126458199195655) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 94563100737580) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1116998268757950528) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 138002668781648) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 819738698957897752) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685058213) (lf 126455917264948) (lf 12685058213) (lf 12685058213)) (node (lf 15034212558) (lf 1026943867054456908) (lf 15034212558) (lf 15034212558)) (node (lf 3178833) (lf 7453223273088327909388) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 9150593950447406153752) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8412580088802280210486) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 1130480481410842632) (lf 1957999) (lf 1957999)) (node (lf 83572212580376) (lf 720660608680460314) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 352267) (lf 125353654517818) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 1080949679992700956) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 123151745499194) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941693) (lf 1130496975964553252) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 126458870718560) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1035937877001306156) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315822162) (lf 109957203198024) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3244321) (lf 6493929528659879837704) (lf 3244321) (lf 3244321))) (node (node (lf 10268893333) (lf 1008889885857628184) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 8265042163909842763828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709957996704) (lf 1026938369496268886) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424613) (lf 936825694213242892) (lf 3424613) (lf 3424613))) (node (node (lf 106113677893785) (lf 8264916049926136627228) (lf 106113677893785) (lf 106113677893785)) (node (lf 1614019) (lf 1008906378532192310) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 1130485979237498892) (lf 1974385) (lf 1974385)) (node (lf 85771235967004) (lf 8191093047033168429088) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1335429) (lf 94567328858156) (lf 7010555471708161441828) (lf 1335429)) (node (lf 15235063971) (lf 7896026204447548293148) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 1008906379203444790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 1130500273425743892) (lf 974947) (lf 974947))) (node (node (lf 139271) (lf 109960491647048) (lf 139271) (lf 139271)) (node (lf 95669055742090) (lf 8855464061865049227292) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 7896107289032050409536) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 1130517867088445482) (lf 3293443) (lf 3293443))) (node (node (lf 99516339658901) (lf 7379400274593406222360) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 8855446056262632734764) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495359512) (lf 8412724213885960978504) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3309873) (lf 7674728314962298044424) (lf 3309873) (lf 3309873))) (node (node (lf 85772310036618) (lf 1035937875659128856) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414162721943142426) (lf 126455917527092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727093284) (lf 1117015860944044122) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375481) (lf 6494019607249497178132) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 98965375369268) (lf 93465468403754) (lf 2483200005)) (node (lf 15369281699) (lf 85769020981276) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745221) (lf 1008911876090232890) (lf 57730333745221) (lf 57730333745221)) (node (lf 1126035161941164210) (lf 1130525562327777302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187857) (lf 125353654517836) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 8855247897879028072492) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 963875879414054976) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195149) (lf 138001460691006) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 9150359763266782461976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 6510338139) (lf 1008923970718318668) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 5903651734897633214476) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 8855401009271242670104) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341815) (lf 100061598400566) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738633) (lf 1080987063388291168) (lf 66527500738633) (lf 66527500738633)) (node (lf 9329000455) (lf 792716003695263766) (lf 9329000455) (lf 9329000455)))) (node (node (node (lf 1122313) (lf 100062672109579) (lf 999906875724726340) (lf 1122313)) (node (lf 10846928735012479320070) (lf 8265042150715703230492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829040083011) (lf 6040420410) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528440295513) (lf 1130494776672829472) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879456905) (lf 123154631229530) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 1761491) (lf 8855446067257749012544) (lf 1761491) (lf 1761491)) (node (lf 3227927) (lf 138004682096728) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 7896026202248525037592) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 7379562419573154644020) (lf 1499191) (lf 1499191)) (node (lf 6510338137) (lf 1117015860944044108) (lf 6510338137) (lf 6510338137)) (node (lf 3178841) (lf 7010528436916257636364) (lf 3178841) (lf 3178841))) (node (node (lf 35736342749213) (lf 9150611964845915668504) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575585) (lf 9150449851752004452406) (lf 12953575585) (lf 12953575585)) (node (lf 7584211023) (lf 1130491476527284232) (lf 7584211023) (lf 7584211023)) (node (lf 1080947482781679640) (lf 6272640667264605274138) (lf 1080947482781679640) (lf 1080947482781679640)))) (node (node (node (lf 1400971) (lf 131948912001035) (lf 1400971) (lf 1400971)) (node (lf 11879637129) (lf 8412679153700431380508) (lf 11879637129) (lf 11879637129)) (node (lf 5167996941) (lf 131948912263226) (lf 5167996941) (lf 5167996941)) (node (lf 210014640652350) (lf 1130517866685792292) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161207443) (lf 1117015862219309152) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 1008900880974053420) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 109958276939848) (lf 14967038163) (lf 14967038163)) (node (lf 3162407) (lf 675614717875765256) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 1080947480969297944) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581239) (lf 9150485879449511854132) (lf 1581239) (lf 1581239)) (node (lf 1859683) (lf 1117010363385856086) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 5903633724897170210836) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454621) (lf 6715425576528734748700) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663171) (lf 1080963973643862070) (lf 1663171) (lf 1663171)) (node (lf 62129454063665) (lf 1130494775330652172) (lf 62129454063665) (lf 62129454063665)) (node (lf 1116978477548142599) (lf 7674701306558673305632) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 1597579) (lf 94567328989228) (lf 8191291207615796346916) (lf 1597579)) (node (lf 12013887651) (lf 1035927980322766876) (lf 12013887651) (lf 12013887651)) (node (lf 15503843529) (lf 1026920777712959542) (lf 15503843529) (lf 15503843529)) (node (lf 679987) (lf 1130525562193559572) (lf 679987) (lf 679987))) (node (node (lf 253959) (lf 1026930675532202056) (lf 253959) (lf 253959)) (node (lf 26941055131685) (lf 1117019161895043100) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1035937878343483456) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 1130534359763107882) (lf 3449251) (lf 3449251))) (node (node (lf 99516339626117) (lf 8264843990133075312664) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 8855464070661142249516) (lf 12953460881) (lf 12953460881)) (node (lf 6107521051) (lf 9150593976835685220424) (lf 6107521051) (lf 6107521051)) (node (lf 3473717) (lf 909801897425715208) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 83568924131352) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 8412724202890844700724) (lf 12685058221) (lf 12685058221)) (node (lf 129757741858980) (lf 1117018059967332442) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473785) (lf 855765300040679444) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000343173) (lf 1026919680415924276) (lf 96764003287088) (lf 10000343173)) (node (lf 12148121765) (lf 864776895462899740) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 1080969471201902650) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 1130493676758532122) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 7114162187) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 819749695282135084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353681) (lf 963875880487796800) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326221) (lf 1130514570298343492) (lf 3326221) (lf 3326221))) (node (node (lf 118209782161559) (lf 810731500911099928) (lf 118209782161559) (lf 118209782161559)) (node (lf 819754100241744018) (lf 8855256909476329340980) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376087639) (lf 1080981565829988428) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 6493947545257412608012) (lf 3522881) (lf 3522881))) (node (node (lf 846764701413179532) (lf 126454038478872) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691372719) (lf 100062672142390) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545429098570) (lf 1080990369707851876) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 810731499300257799) (lf 855766399552307222) (lf 810731499300257799) (lf 810731499300257799)))) (node (node (node (lf 9740205143287027277830) (lf 105557411708939) (lf 111057654448202) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 8855337961075482624028) (lf 11745419427) (lf 11745419427)) (node (lf 58829979607107) (lf 7114162234) (lf 58829979607107) (lf 58829979607107)) (node (lf 206716307046488) (lf 1130511269347491872) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14027202705) (lf 15436177498) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 8412580083304722071596) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 8855464081656258527296) (lf 14430134419) (lf 14430134419)) (node (lf 3490073) (lf 630578720528236552) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 819738702179123224) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578646) (lf 8265006135112823734324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 1117018059967332428) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211615) (lf 7010555458514021908492) (lf 3211615) (lf 3211615))) (node (node (lf 35736342732817) (lf 1116976278525526040) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953460897) (lf 8265042165009354391606) (lf 12953460897) (lf 12953460897)) (node (lf 13503521126143666798638) (lf 1130500272620437512) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 774704907143184412) (lf 792718202718519322) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 42333143965709) (lf 105562445021248) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351817) (lf 1008892084881145884) (lf 1351817) (lf 1351817)) (node (lf 5436465227) (lf 123152416636986) (lf 5436465227) (lf 5436465227)) (node (lf 17249018081) (lf 1130496976098770982) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 1080989262411497483) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 1116987273641558060) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 693629115311538184) (lf 3309863) (lf 3309863))) (node (node (lf 720660063086346376) (lf 7896071238244798824472) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953493657) (lf 1026919677798481972) (lf 12953493657) (lf 12953493657)) (node (lf 15504023779) (lf 8855446079352376918102) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 675621313871790100) (lf 3285391) (lf 3285391))) (node (node (lf 864779649611399312) (lf 810733699934355484) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1613893) (lf 1035945574253903926) (lf 1613893) (lf 1613893)) (node (lf 1657386792259289136) (lf 1130511268005314572) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 819749693805658123) (lf 909815091565248544) (lf 819749693805658123) (lf 819749693805658123)))))) (node (node (node (node (node (lf 548869) (lf 864785695783780396) (lf 999887085186564128) (lf 548869)) (node (lf 1335331) (lf 1035926880811122716) (lf 1335331) (lf 1335331)) (node (lf 13490495683) (lf 1026920777310224438) (lf 13490495683) (lf 13490495683)) (node (lf 141303419117745) (lf 1130534357749841932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81000834017453136196747268) (lf 1080969473014235200) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 1116978477548650524) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1080989262411497530) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 137999850078246) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 131950724382826) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 1008900880974168108) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 9150548940839411433544) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 6494019600652427411464) (lf 3309867) (lf 3309867))) (node (node (lf 50031738707987) (lf 864774698452910104) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039961) (lf 963869282344288308) (lf 2039961) (lf 2039961)) (node (lf 1035953273856082082) (lf 126458199359574) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3482023) (lf 7453178241490100633620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 864790088797028363) (lf 91266445148198) (lf 1089541)) (node (lf 55528894275619) (lf 900805692213379100) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663258818) (lf 1080963973644107830) (lf 126457663258818) (lf 126457663258818)) (node (lf 2023603) (lf 1130494776001740822) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 6040420359) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 810742494819418156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192777) (lf 105559156686912) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 138000521166896) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1116987273641803820) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 126457259835464) (lf 745501) (lf 745501)) (node (lf 3522871) (lf 5534689831825006821388) (lf 3522871) (lf 3522871))) (node (node (lf 2214830101) (lf 1080947480969445400) (lf 2214830101) (lf 2214830101)) (node (lf 35738356244535) (lf 1080990366486626356) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007335) (lf 136347495776346) (lf 15504007335) (lf 15504007335)) (node (lf 3416479) (lf 720658409657204758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 100064886734902) (lf 999903577189843006) (lf 13221601413)) (node (lf 15369281669) (lf 1035933477880987676) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 1008916274136809530) (lf 14027399305) (lf 14027399305)) (node (lf 16712130775) (lf 1130514567479771162) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 117653784674311) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906933904) (lf 126456722833472) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293455) (lf 138002266128458) (lf 3293455) (lf 3293455))) (node (node (lf 117659959230615) (lf 1035926880542687256) (lf 117659959230615) (lf 117659959230615)) (node (lf 169328347742228) (lf 98962086772788) (lf 169328347742228) (lf 169328347742228)) (node (lf 105784551419033653416149022) (lf 7114276940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 720652912099065868) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 1035951069798858776) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 136354877866090) (lf 16175177901) (lf 16175177901)) (node (lf 900803497686532120) (lf 6272613645666841002010) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1138699) (lf 9328869434) (lf 999913473465630800) (lf 1138699)) (node (lf 127005875298467) (lf 1026906483658948636) (lf 127005875298467) (lf 127005875298467)) (node (lf 13826089098) (lf 1026938369496236090) (lf 13826089098) (lf 13826089098)) (node (lf 2056381) (lf 137999447556128) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 131950724382810) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 900814489514475564) (lf 12819226795) (lf 12819226795)) (node (lf 1605780) (lf 1080969471202246720) (lf 1605780) (lf 1605780)) (node (lf 3293467) (lf 5903633718300100444168) (lf 3293467) (lf 3293467))) (node (node (lf 10330573015638421438472) (lf 83567984459800) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292327) (lf 900818886621462580) (lf 12819292327) (lf 12819292327)) (node (lf 141302345490593) (lf 136347495776332) (lf 141302345490593) (lf 141302345490593)) (node (lf 3514795) (lf 855760901994168332) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 774704902915325980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570601027) (lf 9150485880549023481910) (lf 5570601027) (lf 5570601027)) (node (lf 131957436039342) (lf 1130525561388253192) (lf 131957436039342) (lf 131957436039342)) (node (lf 85771235721244) (lf 936833390794637338) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328743468) (lf 7453250307880231714852) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 7084369465202851627036) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 1116992771199811638) (lf 13490495621) (lf 13490495621)) (node (lf 9445818464107209818288) (lf 1130493676355878932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 774698310208405636) (lf 963880277192015879) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884532267570048622602) (lf 8855446047466539712540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 131948912394298) (lf 16040730831) (lf 16040730831)) (node (lf 3252619) (lf 1130500274902138922) (lf 3252619) (lf 3252619))) (node (node (lf 10537312403) (lf 6641530511643681980440) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607919) (lf 1116987273641672748) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426767385) (lf 109958277054536) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211569) (lf 855758701897170952) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 900803494398197784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 8855401024664405458996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339076) (lf 126458870366298) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424627) (lf 720657310145576980) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 98961147199495) (lf 855777394668585002) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 1008892084880883740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 105558217064506) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859795) (lf 1130514567211335702) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 123151745384459) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 810742496966901804) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 105560230428736) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 1130511271360757822) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 774702704831594520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 819754093328646196) (lf 3959873587) (lf 3959873587)) (node (lf 1567305452923486236) (lf 1117002666804592712) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3473723) (lf 666609716570521612) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 8412679151501408124952) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 900819985864540214) (lf 4362592311) (lf 4362592311)) (node (lf 1108016365720846502) (lf 9150612004428334268512) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441023) (lf 747680008495218710) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 100064886997046) (lf 936856480538820676) (lf 73735)) (node (lf 125906229436549) (lf 900805692481929244) (lf 125906229436549) (lf 125906229436549)) (node (lf 50033081294923) (lf 1080973869248479290) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577650871) (lf 137999044902938) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 126458199629910) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 94564040261676) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 8412724209487914467392) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 1130534362313244752) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058197) (lf 98963160514612) (lf 12685058197) (lf 12685058197)) (node (lf 123160269340878) (lf 126458870366284) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342673) (lf 738667311682322444) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 1035953268822147096) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 1035933479625818166) (lf 175926222913568) (lf 175926222913568)) (node (lf 7584211051) (lf 1130484879457419272) (lf 7584211051) (lf 7584211051)) (node (lf 1008889888743620632) (lf 6272631660065350516762) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 614411) (lf 7114014727) (lf 614411) (lf 614411)) (node (lf 1368229) (lf 1116978477548535836) (lf 1368229) (lf 1368229)) (node (lf 5436448843) (lf 125351037190202) (lf 5436448843) (lf 5436448843)) (node (lf 140754267504828) (lf 1130500274499485732) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14161191059) (lf 123154631311456) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 900814490588217388) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 1008916274136842312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 7010438362724686807048) (lf 3277089) (lf 3277089))) (node (node (lf 88520954929289) (lf 1026904284635545624) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953510069) (lf 8412616116499787612212) (lf 12953510069) (lf 12953510069)) (node (lf 140752589668512) (lf 126458199228502) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457381) (lf 8781587004781436207116) (lf 3457381) (lf 3457381))) (node (node (lf 123705863938201) (lf 1035922482764546076) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 1026920777310109750) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913489) (lf 1130488178260787212) (lf 62129856913489) (lf 62129856913489)) (node (lf 1080949679992307719) (lf 747685504979615776) (lf 1080949679992307719) (lf 1080949679992307719))))) (node (node (node (node (lf 1597573) (lf 1008900880973791239) (lf 7453277329477995986980) (lf 1597573)) (node (lf 11476983971) (lf 819740900128636956) (lf 11476983971) (lf 11476983971)) (node (lf 14430052547) (lf 8855446061760190873654) (lf 14430052547) (lf 14430052547)) (node (lf 974899) (lf 1130507970007253012) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1008916274136809479) (lf 253969) (lf 253969)) (node (lf 94569476931722) (lf 9150611967044938924060) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827023) (lf 900825484630753344) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 138000118513706) (lf 3318163) (lf 3318163))) (node (node (lf 10537345173) (lf 702645109854011416) (lf 10537345173) (lf 10537345173)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087635) (lf 1035951073020084296) (lf 6376087635) (lf 6376087635)) (node (lf 3375413) (lf 882780299661443080) (lf 3375413) (lf 3375413))) (node (node (lf 10403070090) (lf 8855337958876459368472) (lf 10403070090) (lf 10403070090)) (node (lf 12953559221) (lf 98963160776756) (lf 12953559221) (lf 12953559221)) (node (lf 125909316706469) (lf 126459138834522) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 7010528441314304147476) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 1008905279020367879) (lf 855780693203468336) (lf 4630683653)) (node (lf 99517413499043) (lf 1080949679992553500) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 1026926274868150330) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 137998776467478) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 15435661323) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 819749694074175532) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 8265105220901695832128) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244301) (lf 1130525565012131902) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 810731499703140376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8412535051706494795828) (lf 12148170899) (lf 12148170899)) (node (lf 6510338135) (lf 1026938369496236108) (lf 6510338135) (lf 6510338135)) (node (lf 3375425) (lf 6051225687487578062860) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413228692) (lf 9150548914451132366872) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4228341791) (lf 1008906378532044854) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642313) (lf 1117015860944126048) (lf 66528037642313) (lf 66528037642313)) (node (lf 136348770959367) (lf 792716004769005590) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 9739988966106397196292) (lf 100064887128118) (lf 107759119564868) (lf 9739988966106397196292)) (node (lf 1324083581831888902) (lf 8412616103305648078876) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979623499) (lf 123151745384506) (lf 58829979623499) (lf 58829979623499)) (node (lf 1693419988264484952) (lf 1130496975696117792) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14026940553) (lf 125351037190155) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 864785691555921964) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 138003608305758) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 819738701105381400) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 864790089602433076) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338129) (lf 126459138834508) (lf 6510338129) (lf 6510338129)) (node (lf 3227993) (lf 7453250294686092181516) (lf 3227993) (lf 3227993))) (node (node (lf 35736342749209) (lf 126454038609944) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 900819986133090358) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584210991) (lf 1130493675550572552) (lf 7584210991) (lf 7584210991)) (node (lf 1116976278524854279) (lf 747682206444732442) (lf 1116976278524854279) (lf 1116976278524854279)))) (node (node (node (lf 1663115) (lf 131950724382778) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 1035945572509073436) (lf 1368201) (lf 1368201)) (node (lf 44535388872717) (lf 136347495645242) (lf 44535388872717) (lf 44535388872717)) (node (lf 210014640521278) (lf 1130525563267301412) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013756563) (lf 126459139154020) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 1026915279751970860) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716439) (lf 1080973869248512072) (lf 16577716439) (lf 16577716439)) (node (lf 3211559) (lf 8781325793804024987656) (lf 3211559) (lf 3211559))) (node (node (lf 10805780629) (lf 1116976278525132824) (lf 10805780629) (lf 10805780629)) (node (lf 1499289) (lf 963869282075770932) (lf 1499289) (lf 1499289)) (node (lf 7181475939) (lf 8412724221582542372950) (lf 7181475939) (lf 7181475939)) (node (lf 3441003) (lf 6272568606372032331796) (lf 3441003) (lf 3441003))) (node (node (lf 123705863905425) (lf 810733698726395932) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 963870381855916086) (lf 1728707) (lf 1728707)) (node (lf 1657386792662138960) (lf 1130496974353940492) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 1116978477548142603) (lf 855771896036704288) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1335443) (lf 1080958477897957420) (lf 999889283538681892) (lf 1335443)) (node (lf 15235113123) (lf 819740901202378780) (lf 15235113123) (lf 15235113123)) (node (lf 15503909065) (lf 8855464076158700388406) (lf 15503909065) (lf 15503909065)) (node (lf 1666396739890462770) (lf 1130534358286712852) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 126457259556871) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 1080949679992946716) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 900825485704495168) (lf 44535523156041) (lf 44535523156041)) (node (lf 3482023) (lf 1130507971886301232) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 8412417942723020161048) (lf 10537312389) (lf 10537312389)) (node (lf 16174817457) (lf 126455380787244) (lf 16174817457) (lf 16174817457)) (node (lf 52232909905947) (lf 1035953272043372616) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522869) (lf 936823495189987336) (lf 3522869) (lf 3522869))) (node (node (lf 2214830107) (lf 1008889885857775640) (lf 2214830107) (lf 2214830107)) (node (lf 12685058205) (lf 1035951071677906996) (lf 12685058205) (lf 12685058205)) (node (lf 125909249589412) (lf 15435907162) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506553) (lf 81370840498196) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074084997) (lf 98965375500340) (lf 909831585313407038) (lf 11074084997)) (node (lf 11611185285) (lf 7896071240443822080028) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 1116998268757737530) (lf 57729796874249) (lf 57729796874249)) (node (lf 974935) (lf 1130494776270176282) (lf 974935) (lf 974935))) (node (node (lf 2214731785) (lf 9329000524) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 7896026213243641315372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898670280) (lf 8855401031261475225664) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3162383) (lf 1130534361507938372) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145171) (lf 7896017195049270280216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 9150404814656219037748) (lf 1482805) (lf 1482805)) (node (lf 6376087631) (lf 1117010363385823308) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 7010456379322219577356) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 83569997987864) (lf 2214846491) (lf 2214846491)) (node (lf 12886466742) (lf 1080963973643714614) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098538) (lf 1117019166726881380) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810731499300257803) (lf 936831191771381782) (lf 810731499300257803) (lf 810731499300257803)))) (node (node (node (lf 13490004101) (lf 105562444922938) (lf 1071967769371279434) (lf 13490004101)) (node (lf 12282290339) (lf 9150485866255372320796) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 131948912148538) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018103) (lf 1130514567882424352) (lf 17249018103) (lf 17249018103))) (node (node (lf 1204243) (lf 7114276871) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 864785693569187884) (lf 11879702695) (lf 11879702695)) (node (lf 14161584277) (lf 9150611986836148224064) (lf 14161584277) (lf 14161584277)) (node (lf 3522841) (lf 5534689829625983565832) (lf 3522841) (lf 3522841))) (node (node (lf 48930482233353) (lf 8855256894083166552088) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512780695877238806) (lf 8412580087702768582708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 15435907148) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244383) (lf 7231916387398939181068) (lf 3244383) (lf 3244383))) (node (node (lf 53330676293661) (lf 9150666008041444212760) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559281) (lf 8412616117599299239990) (lf 17248559281) (lf 17248559281)) (node (lf 132507192058063) (lf 1130507969201946632) (lf 132507192058063) (lf 132507192058063)) (node (lf 810733704162213916) (lf 792718203792261146) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 42334217805837) (lf 105562445135936) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450121) (lf 1026906483659063324) (lf 1450121) (lf 1450121)) (node (lf 6376005711) (lf 1080987063388209210) (lf 6376005711) (lf 6376005711)) (node (lf 17249018049) (lf 1130500274633703462) (lf 17249018049) (lf 17249018049))) (node (node (lf 29138736029715) (lf 1080989264223535204) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 963864884297777196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 8412679177889687191624) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 720650713075810312) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 864774697379168280) (lf 1269787) (lf 1269787)) (node (lf 1482905) (lf 126455917412404) (lf 1482905) (lf 1482905)) (node (lf 15369789635) (lf 9150593984532266614870) (lf 15369789635) (lf 15369789635)) (node (lf 3375473) (lf 6051225691885624573972) (lf 3375473) (lf 3375473))) (node (node (lf 1008894837687255184) (lf 7896017197248293535772) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55530236715075) (lf 963870382929657910) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192107185) (lf 1130514566540247052) (lf 132507192107185) (lf 132507192107185)) (node (lf 819749699509993516) (lf 8191264183819008819232) (lf 819749699509993516) (lf 819749699509993516)))))) (node (node (node (node (node (lf 286739) (lf 900814492802809900) (lf 6272640672762163413028) (lf 286739)) (node (lf 2617548835) (lf 8855247889082935050268) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 126456051744822) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153054011731837136) (lf 1130485979774369812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 95118293049477) (lf 1116998270033264704) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 8412724189696705167388) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 15435907130) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 1130525563401519142) (lf 3195139) (lf 3195139))) (node (node (lf 10182728842672787832836) (lf 136348770959466) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030849709) (lf 1026915279752085548) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 1008916274136957000) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 7010555456314998652936) (lf 3391789) (lf 3391789))) (node (node (lf 85231410240267290920763402) (lf 9150449835259330035736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998272919437464) (lf 8265105214304626065460) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1876069) (lf 1080990368768327766) (lf 1876069) (lf 1876069)) (node (lf 3539313) (lf 693635712381304852) (lf 3539313) (lf 3539313)))) (node (node (node (lf 872488965) (lf 864790093830291508) (lf 7010555475006696325162) (lf 872488965)) (node (lf 29140078338053) (lf 85767007715356) (lf 29140078338053) (lf 29140078338053)) (node (lf 126458200129730) (lf 1116992771199942710) (lf 126458200129730) (lf 126458200129730)) (node (lf 2056419) (lf 1130496975025029142) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 6040420363) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 7084360466799689891884) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1008911876090331200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 819754092120686644) (lf 3691421747) (lf 3691421747)) (node (lf 794701) (lf 1080990367828803656) (lf 794701) (lf 794701)) (node (lf 3359035) (lf 5682263784414951669772) (lf 3359035) (lf 3359035))) (node (node (lf 2214830093) (lf 1116976278525280280) (lf 2214830093) (lf 2214830093)) (node (lf 4362592315) (lf 1117019163505655860) (lf 4362592315) (lf 4362592315)) (node (lf 16577847527) (lf 1117024657037197402) (lf 16577847527) (lf 16577847527)) (node (lf 3359103) (lf 720658410730946582) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 864791188308672523) (lf 104460584681534) (lf 11074183301)) (node (lf 99517413499013) (lf 864776897476165660) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 1026930672914726970) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130743) (lf 1130517866014703642) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 117657073041494) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 864785690750566444) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898621072) (lf 105560230543424) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3326223) (lf 1130534361910591562) (lf 3326223) (lf 3326223))) (node (node (lf 117659959222418) (lf 8855247886883911794712) (lf 117659959222418) (lf 117659959222418)) (node (lf 12148170901) (lf 1008905279020417076) (lf 12148170901) (lf 12148170901)) (node (lf 123710025162959) (lf 131948912263244) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 6272631652368769122316) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 1008889886529028120) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 864791190053584950) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 1117024664419238000) (lf 15906676909) (lf 15906676909)) (node (lf 83572212465688) (lf 6493974574551758274586) (lf 83572212465688) (lf 83572212465688)))) (node (node (node (lf 106507) (lf 123154631229498) (lf 122052770775128) (lf 106507)) (node (lf 127005875364007) (lf 126454306799644) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624688778) (lf 126458199195706) (lf 13624688778) (lf 13624688778)) (node (lf 2105581) (lf 1130534359092019232) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 136347495645195) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1116998268758081600) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 6051207670890045292552) (lf 3178785) (lf 3178785))) (node (node (lf 88520954929301) (lf 963853888912834584) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292311) (lf 7896107282434980642868) (lf 12819292311) (lf 12819292311)) (node (lf 141302345375905) (lf 1117024657037197388) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375461) (lf 7674755338759085572108) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972919787536) (lf 7895981168451274506268) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570650179) (lf 963870381587398710) (lf 5570650179) (lf 5570650179)) (node (lf 1080995317645164718) (lf 137997836943368) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 963856091493089308) (lf 84669375381530) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1138821) (lf 963864887586111532) (lf 765702103586127908) (lf 1138821)) (node (lf 11476967587) (lf 7379517370382741323804) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8412724203990356328502) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153054011731607728) (lf 1130494775867523092) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 774704907479523466) (lf 963880277192015883) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 136347495776314) (lf 1695947) (lf 1695947)) (node (lf 3260675) (lf 1130507971483648042) (lf 3260675) (lf 3260675))) (node (node (lf 12147925139) (lf 702645108646051864) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 8412724198492798189612) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987498056) (lf 1080973869248626760) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244337) (lf 855758702970912776) (lf 3244337) (lf 3244337))) (node (node (lf 85772310036618) (lf 8265042148516679974936) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414164371814629402) (lf 1008905279020679220) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339044) (lf 123152416637018) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539315) (lf 6272631656766815633428) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409392645) (lf 98961147199499) (lf 8781505956480817807402) (lf 1409392645)) (node (lf 11611185315) (lf 1026906483658801180) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 963875879145439290) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859763) (lf 1130517865746268182) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 123154631229516) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 8412526040109193527340) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 1080969471202000960) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326217) (lf 1130514569895690302) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 8412490000317058220056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 7896026217641687826484) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 9150666034429723279432) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 5682272791614206427148) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 1035945572240637976) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148527) (lf 100060658876470) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642341) (lf 126458870448224) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473791) (lf 7453250300183650320406) (lf 3473791) (lf 3473791)))) (node (node (node (lf 188423) (lf 1008906381418037302) (lf 8191291225207982391364) (lf 188423)) (node (lf 8412526040113556504708) (lf 7896107269240841109532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 1117002666804314170) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117028512710705334) (lf 1130534358689366042) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14026940557) (lf 123151745499143) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 94565114003500) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 1035951072483213376) (lf 5839151123) (lf 5839151123)) (node (lf 3277077) (lf 138003608223832) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 7379517368183718068248) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148056213) (lf 1080962874132086836) (lf 12148056213) (lf 12148056213)) (node (lf 14967029966) (lf 123152416637004) (lf 14967029966) (lf 14967029966)) (node (lf 3277139) (lf 747674509863337996) (lf 3277139) (lf 3277139))) (node (node (lf 6375858207) (lf 1026904285038542872) (lf 6375858207) (lf 6375858207)) (node (lf 12953575613) (lf 864791191127326774) (lf 12953575613) (lf 12953575613)) (node (lf 62129856929871) (lf 1130485978969063432) (lf 62129856929871) (lf 62129856929871)) (node (lf 1026904287253135384) (lf 6493992588950267789338) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1155211) (lf 7114014731) (lf 1155211) (lf 1155211)) (node (lf 11208532105) (lf 963856088204754972) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 15435776058) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449862207) (lf 1130507971080994852) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403111059) (lf 1117015860944044039) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 963864884029259820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788950) (lf 1026930672914759752) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293473) (lf 7453160220494521352200) (lf 3293473) (lf 3293473))) (node (node (lf 10805780631) (lf 126454038216728) (lf 10805780631) (lf 10805780631)) (node (lf 1499317) (lf 1035937877538177076) (lf 1499317) (lf 1499317)) (node (lf 1153045214564843680) (lf 117654858448982) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3539301) (lf 76972793987084) (lf 3539301) (lf 3539301))) (node (node (lf 106113677893777) (lf 8855211860285916020764) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 126456051630134) (lf 14161584323) (lf 14161584323)) (node (lf 62129856913457) (lf 1130491476795719692) (lf 62129856913457) (lf 62129856913457)) (node (lf 1080949679992307723) (lf 765699903489130528) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 792723701350400036) (lf 1204363)) (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 15503794371) (lf 9150593966940080570422) (lf 15503794371) (lf 15503794371)) (node (lf 811091) (lf 1130514567077117972) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 1008916274136809483) (lf 385041) (lf 385041)) (node (lf 95668988559498) (lf 126454307045404) (lf 95668988559498) (lf 95668988559498)) (node (lf 1958095) (lf 8265042170506912530496) (lf 1958095) (lf 1958095)) (node (lf 3326211) (lf 1130525563669954602) (lf 3326211) (lf 3326211))) (node (node (lf 10268876933) (lf 7895909108658213191704) (lf 10268876933) (lf 10268876933)) (node (lf 132504104607917) (lf 1035953270164324396) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087627) (lf 1008916274808094792) (lf 6376087627) (lf 6376087627)) (node (lf 3391797) (lf 8191237149027105013768) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 9150485864056349065240) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1080962874132348980) (lf 12953559213) (lf 12953559213)) (node (lf 130307497435301) (lf 125351439925338) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424633) (lf 765693306419363860) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 1008905279020367883) (lf 909823887658270768) (lf 4630814725)) (node (lf 125905692565667) (lf 1116978477548388380) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 126456722620474) (lf 57729259970569) (lf 57729259970569)) (node (lf 991351) (lf 1130534358420930582) (lf 991351) (lf 991351))) (node (node (lf 2214731789) (lf 15436177484) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 7084369473998944649260) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 8412679173491640680512) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260685) (lf 138001460822078) (lf 3260685) (lf 3260685))) (node (node (lf 100615582834835) (lf 7084360455804573614104) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 1035927981933379636) (lf 12282388643) (lf 12282388643)) (node (lf 6510338127) (lf 126458199195724) (lf 6510338127) (lf 6510338127)) (node (lf 3408193) (lf 6125012663782550487052) (lf 3408193) (lf 3408193))) (node (node (lf 846764701413228684) (lf 1008889885857890328) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228309039) (lf 1026920777309962294) (lf 4228309039) (lf 4228309039)) (node (lf 61030076801067) (lf 9150666047623862812768) (lf 61030076801067) (lf 61030076801067)) (node (lf 702645114081869848) (lf 855766398478565398) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 79791760533807327459983364) (lf 1080963975456096310) (lf 936859779073704010) (lf 79791760533807327459983364)) (node (lf 1324087980348203014) (lf 1035937875927564316) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 58829174300739) (lf 125351037075514) (lf 58829174300739) (lf 58829174300739)) (node (lf 206716307161192) (lf 1130500274231050272) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879587985) (lf 125353654517850) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 7896071249239915102252) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1035953271506501696) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 1130534363252768862) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 8412535036313332006936) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 7896071253637961613364) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338081) (lf 125351439925324) (lf 6510338081) (lf 6510338081)) (node (lf 3342681) (lf 765688908372852748) (lf 3342681) (lf 3342681))) (node (node (lf 35736342732825) (lf 1080990364607578136) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559217) (lf 7896107283534492270646) (lf 12953559217) (lf 12953559217)) (node (lf 7449960527) (lf 1130494775062216712) (lf 7449960527) (lf 7449960527)) (node (lf 1116976278524854283) (lf 6494019610548032061466) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 1155085) (lf 136348770959418) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 963856089278496796) (lf 1450149) (lf 1450149)) (node (lf 5167947789) (lf 1026943867054456890) (lf 5167947789) (lf 5167947789)) (node (lf 210014103650366) (lf 137999715991588) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161240211) (lf 125351439925259) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 126455380541484) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038103) (lf 1117002666804346952) (lf 14967038103) (lf 14967038103)) (node (lf 3227943) (lf 6051225685288554807304) (lf 3227943) (lf 3227943))) (node (node (lf 10268876937) (lf 7379562404179991855128) (lf 10268876937) (lf 10268876937)) (node (lf 2039991) (lf 98962086920244) (lf 2039991) (lf 2039991)) (node (lf 6778806339) (lf 1035951073959608406) (lf 6778806339) (lf 6778806339)) (node (lf 3457387) (lf 7010438369321756573716) (lf 3457387) (lf 3457387))) (node (node (lf 123708011454617) (lf 7084360458003596869660) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 8265105215404137693238) (lf 1859779) (lf 1859779)) (node (lf 1657386792662138928) (lf 1130500272888872972) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 1116978478823964700) (lf 8191210140623480274976) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 90166933520420) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8855256896282189807644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909059) (lf 126456051875894) (lf 15503909059) (lf 15503909059)) (node (lf 2056439) (lf 1130488178931875862) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 1080973869248479239) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 1116978477548781596) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 8855337980866691924032) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 1130511270421233712) (lf 3514795) (lf 3514795))) (node (node (lf 12147990677) (lf 1035913686402957336) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 1080990365949755436) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1026930673317609544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 8191291192222633558024) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 1026904284635693080) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 8855446060660679245876) (lf 12684992669) (lf 12684992669)) (node (lf 1062975421309026468) (lf 131956831289434) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539321) (lf 6272586621870053474326) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 1080962875944468532) (lf 936853182003937342) (lf 13221568645)) (node (lf 15369347237) (lf 864776896402423836) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 109956263641146) (lf 57730333745161) (lf 57730333745161)) (node (lf 974903) (lf 1130496975293464602) (lf 974903) (lf 974903))) (node (node (lf 3288473609) (lf 131950724382796) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 819749696221659180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 9150548936441364922432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 1130517869235929162) (lf 3211535) (lf 3211535))) (node (node (lf 100065759912082) (lf 810731501850624024) (lf 100065759912082) (lf 100065759912082)) (node (lf 169328347856932) (lf 864790088797077556) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087583) (lf 123151745499212) (lf 6376087583) (lf 6376087583)) (node (lf 3490115) (lf 693631314334793740) (lf 3490115) (lf 3490115))) (node (node (lf 2214846487) (lf 1080947480969560088) (lf 2214846487) (lf 2214846487)) (node (lf 12886466734) (lf 1116992771199549494) (lf 12886466734) (lf 12886466734)) (node (lf 1630363545428901930) (lf 1080989262411546724) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 810731505138958360) (lf 8191291199919214952470) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 13490069641) (lf 109955995090955) (lf 999913472794493008) (lf 13490069641)) (node (lf 15503515811) (lf 963856087936237596) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385855918090) (lf 136347495530554) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17181909238) (lf 1130517866417356832) (lf 17181909238) (lf 17181909238))) (node (node (lf 1543675923) (lf 7114276875) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 9150449846254446313516) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 126456722964544) (lf 1720516) (lf 1720516)) (node (lf 3195163) (lf 5903624711100845686792) (lf 3195163) (lf 3195163))) (node (node (lf 10330320810210796666888) (lf 9150404799263056248856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819292339) (lf 1035933479491600436) (lf 12819292339) (lf 12819292339)) (node (lf 6510288929) (lf 131956831289420) (lf 6510288929) (lf 6510288929)) (node (lf 3277151) (lf 792710506137124876) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293657) (lf 774704901707366428) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 1035937877672394806) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507192058031) (lf 1130514566271811592) (lf 132507192058031) (lf 132507192058031)) (node (lf 819740903416971292) (lf 855768597501820954) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 80999653353768227677749252) (lf 1026926277485690944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 126454306914332) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 1117015860944044090) (lf 7449747535) (lf 7449747535)) (node (lf 17248952545) (lf 1130507971215212582) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004465171) (lf 15436177514) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 8412679162496524402732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348761) (lf 1035945575461863496) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195179) (lf 720650714149552136) (lf 3195179) (lf 3195179))) (node (node (lf 32437673631771) (lf 8265006119719660945432) (lf 32437673631771) (lf 32437673631771)) (node (lf 2039989) (lf 98963160662068) (lf 2039989) (lf 2039989)) (node (lf 15369789603) (lf 1035953272982896726) (lf 15369789603) (lf 15369789603)) (node (lf 3408241) (lf 6272586620770541846548) (lf 3408241) (lf 3408241))) (node (node (lf 1008911880453062808) (lf 810733700873879580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55530505150531) (lf 8855401025763917086774) (lf 55530505150531) (lf 55530505150531)) (node (lf 141303419363505) (lf 1130517865075179532) (lf 141303419363505) (lf 141303419363505)) (node (lf 94561892663303) (lf 936836690403262496) (lf 94561892663303) (lf 94561892663303)))))))
set_option maxRecDepth 524288 in
private def p34876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399c898827b1bd2454c0cb80890f0606441a9836706ca393c71b8e8b01ca082c8a7515b81ca028c35e86bf0d821a14344868d0dce1b7c36981e3031214c40975153858e0f0c1df836706ca0f1471b8e8b02a2082c8a95141813644d474d80a701560b1417482df1d163aac105829b053a39e470280430112065c8a083bd078a0f4c733915722b309ec6f45157a2a605240ab81511c3a38dc8aac0e7027d454e061913100a2078437386850de609528a0c0a7015644d474d809b05be3aac14d8e79053a3814021808905d23a2c10582c506a60d9c71b827b1bd2454473381ab035e45028a8c05104a61bcc34286a5017e44c48a78151000201528a7c05102a24536096914784a6451636a877b0df1450672780e5038a014470e827b1bd2053401480bf226f04b402a86d10f421a92143c6e90f461b2a04dc287077a0d9c89b8287077a026c89a8e9b074638dc8a0837706ea18f4586892d0ce641ec83b511d888a018a143d145078a44d474d9137159a2c2414388131022026c035911ca26f44d489b8e9aa23b029c05782df1d5644748a1c3d31ccd44f63d48788a26b01cc89a5137a26e0f148a1809b00d644f476b914d014e02ac05782c505d20b7c7458eab00a2451a8a6c06b078a0f0c1a983691d16014410582cf04a61bcc37b86850d1a1c2c360914f1d56453417e514f81360c6c1ea8e67229e02c423c848b01460314766514f9cce199403780711c0a06dc727819b0fb544f603591372286026c88c913d07860d4c1b48e8b00a2082c16782530dee1a3436080a3016645341ea8e67016e03147028ecd00de44ac0588e4f090e147c763514d81663aac05c80bf1c0a37a48a5c06f229300e4046513d815602bc895913ca26f44dc8a1c09b1c6e450c76b9149077e02bc172854f1d36139c8a0d141221f0374072910ea293450c76b8e37009e026c1e29145014e02ac05782c505be0b947558e9b00d6451e88e91211cce425c76651439c6e013c04d91190a76445c036851f1c9e01c40ca913501ba3a6c8a083c5228645161b983c2a28701c40c8809b014e02bc16282df1d5644748948e67017206ac7025141809e0ef41df8353058a0ba409a8e8b227f1b5c10582530d2a1bea89ece4f0a3e1194763513b8f561dce3d28772a2731bec05186950d8944de1b383bca26b0b94149409ba262399c04d8e4f038a38dc1b3913387a60ef204dd1311cce026404a8071032206a40cb81ab1c3a3814017807f0d661a2438691311cce027404a809b077e0f141ea82fd1d5544c60de81bf1c9e38dc896c071225505fe10582528137027404d80ab015e0ba416f82e5225a3a2c7558e9b1dae082c2a7854b09ce05fc1de835304a61be434886d52262393c0ca80dd01de03a471b8e1d0262053c7695131838a44be1b38e3682ff027404c8095078a44bc17e8e4f0e1606f43428e670dfa07cc144818302fe27a2897c191032a07cc0778e67037e38da896c1cd039238dc727912b81de0652894c2fd224f028c892c70b22471e8435e5121818e0bf438586850d7a028c23d9116a23b030c17e870b0e221a1434886bd0dda028c88c8ed70a9615440f28197223a0644727511f87da166288ec1970332066c70e8e052237010404451198902445e8638ec68f07029c1e1469d8d3a1e0a88ac6370ce6444e83d8654a223189c30f82630b59443e8858e4ea21b102c26f510b80e20652884c4950a9d41fe31b907ea20f18a430f8425084e125427c5105892a15a286cc2ed077d1c963048611091a17a2350c6a10e49086686c8726842f085c10c8632a20743ac87bd0f70f4d440631b8674a1ab435439350ff865243f632c90fb868243e63ca87178f4a1c5a34dc7970d361ce41e450f78d461e4c32c50f581f60d02879c6790cbd43c631b8658a1df084401150ed8d461cd2873c4d321cd43ae31f8674a1d3077c1e550e7823e1382872c6a30e6a0f2a871c3cb06b6438639a871f8f521c7a86fc4d321bb045427047198e320f2c34d8738a1b71e9c86cc7a90e29435e19383408f1b04a41ad46db8f1a187234fc69f0db543563d48792a1a707cc2b850d18d361c8c1ad47518f521d42867d0cd0c650c863cc8718861b0c8418680b0a19b007400f8584a19704a4276429185c60a42263c67b0cbd12f625e80a9098d432631f83ad06b10d261a480eb0245431e03a848f07e611a2862c16701ce048a861cd552183357c2d78d60a17f0bfc85ec6f321771e8438550b9872e19b285bc4250c92108a85ac0d102e6018a859c77b0da942c60568022842308441098632a15f123c21150ad8cbe190c3228428a15703440b681faa153181c30882e1214f126405850a58c4218b427c50a388f612aa850d0972139427e3d0874a8acf159c336509d9bbe147c6f2509b89f2192484c446380ea0fb42315099891211041f58424a12f158c245854aa12b12242228424a1270354848c44700c5118e2438462a11f122422284228473093411c8022a11b18ec845c50b0cb142261cf866ca10f0e64336508585ce0a4a841c6570b1e42063ca87698f4a1da225bc4af096e02c283fc65720fb19cc83dc79320f31ea43d350778c72141432c418f81ee063a83ac63b0cb141ce26a84d7004517ee17b85faa0e30cb41d2838ca0df08541718268a0db41b45eb850717ed41b627e850117b541ae25084a51aa5) (ReplayFast.packedGroup 6 0x17c42f782f705f214e47228e811d8607240289191090a44e2389c7130ded14e62dc89030a7201448de88dc8a73120c2dc890300d646a429c868d0dee4644744453980de1b0405181c90a72070c29f8e3b1c8e363c71c8cc70086033c0f980889207380473a8ec900de010c3bcc0cf0119176e8c7912d059a46ec24185b90bb61de434686f712063a1c8dfc0512321240e33186610c12240c6d19191237b147c71e51bb853a0a6c14c806b231e431c89682cd1bfa39147408e711d8601448c88043090a072437a86f70d121a3436f86c10ef2028c2ed80c7050a3afc03790c7225a391416680cf091202248c681971d8612140e480a3030e030c0708e5d2236385a8ccd1991b8542fe7408ddf232202fc85f51b980ea11928dbcb1d0b9a2c7a8d4c06b1be637b470091a9232146d635e87a10d6146ce0378039011146c64f68a0504522a428d7c5cd190d05a633291ad00c605b40b481b4a35b199401c803b03711b1e03a848708c91a4624386908d33028c34c86c6a357000c12a51a98dee072434691a78d82028a8d2c2e506ce0f0a8d1c69505fd4686102829687770d9404d83bb225a466c7208e8d231e3a9c313861f218e3a842d685b90a3e36728cfc2d72267014412a512b85320232348c06f08c90eee89580b3012a0eec04d83651cfa0b5c0288e2923363a34105919f1bb602f472b91592266390412980e50df21a4436a812d0292053470983d3035e07ea8cfc3bb233644ac059803900de4676332866322ef09ec8bb5199850a32228bbc2bb011944ae1dd806f06ca39f404d919923363a348b880af233a44ac8bb519d84160b5c0288255225a39048ca82d700a21bdc34686c1014607248c68ea6a3370b948b8519980d201ac7208e8d22160b948cbc01d052d45de8ca82d700a2028c360868d0dee45dc1a983c305ca3a348c8c20b04a945de028825302fe081474682e5052d44ce1a99132a25701bc895917722c7456472b43bb813646541b28e7d05ae01448b28df7226a019c74683bb077a458c8cb80a3078602ac057912b1cae46447149177039a450475381f30a9544ae0de81bf1c8244ac714519784160b5c02886c123271a3437b8254a2c70eec1de8df7016e0f4c72b43bb86ca026c313861f0b5a464c7518e7d22ca44d4746820b05ae01441a982530df21a4436a86f70d1a1b046fb8067232a18a430f9163014602dc05a8e571bb6425c1dd8ea71c5209ec736829f1d4a13e42748b00a32b120c84ad0c71d410eee6fb8067212e03647538485014602d46ed8489232a0eec058801b212946568968665215606e401d84452169458e8b1912d1c8207240de8ea7212e395a8c9ce7d22ca44d4746820b05ae01441a982530df21a4436a86f70d1a1b046fb8067017611fc0519163232344b472081c91d4e463e24a918d89ee153a8b1c3531cfa01447149177037e073488591411cae3a9c06e80e922c6384c2738131029e3a92765c5f10bde3b2a8c5c0dd01ca442c71f5189a18e39128c3c055000204b2180c0c708fe0c028c2c07f05fa1acc8c1c7a30e1946063c886d2a2ff198c3308608a2fb1b4c389c7910d810c0605185f10d8a0c0434ac6950e2545ee034806b1c7d45e6037808c86cb0ba41b283c2a2ef39040e28e28a2eb38fc0e28e26a23701bc0d7911aa2d71e84368515b809e456a8abc04f005602f40a8912380aa0da605191230d490c562f78e9881371994331809b22d601bc1b4831505d245bc15d9151842a0a5a898c441082542f61e8836507790c561b48e791d16081c028809b053219943318315012a02748988e6707aa3aac15d82e507860efc1a983c521790c5604d83151d560b7c18783be862b0da473c8e8b040e45ac037809b0532199433182f105760b9414b801d2216393c03483152286030c8a78e66862b0b948b5806f062a11e405851438592014405191290d820f1434683bd0dee0d4c129512f82fe0f141a983bc86d345ac1b4819700860c54887c06f01150da6897814922d6454473391591c9e455c1a9827b1bd2013404d82b11d560ab474d82c722861a1436886f302fe3a2c1b48e37221e45ce0e2812ca28744bc0a4916b01360ac4755827b1bd202fc02691511cce1a9402a802902ea3872897d15706a645ac04d82b11d5609ec6f480bf009a454473382ad1d360b1c18a9143077e07ec17481af1d1638740bf80290de61a143528055029a44ba8a1d151228545660d59140a2af45448998e66a2a345648b5809b055a3a6c8b882e91d16082c1588eab058e45441de83c522ad45468b5809b05623aac1568e9b04160b1c1a99151225d42f617e90bd04a545c61e18373077d45be16f83d1077d45b63d186dea2d7026c8b282df077e026c1e891658cca198c15f82c300e60b948b343158136199433180a5014e0efc18a9165057e45a61619167841e0a5a8b2c09b014e0efc18a8eab078a1e0c05480a50532033c06580c908ca3b347338de91d8e44c41b2804d00da3a2c1649120a2c7153c2a480af03e60efa8b0c7a30d7d0f5616f83d5077d457e37381e2a2bb028c89186e6a28301c40c8409ba26a3a6c8a0914f1cce026c75583d1077a0d4c1b383651c6e3a2c027820b059e09dc13e82531cf237a4379802b017a05448a9c6850d4a01528a7c3d3077d026e89a8e9b01360a6c73c829d1c0a010c03782c72282)) (q (ReplayFast.packedGroup 6 0x64438e81f30e7a304c3cf908a8d971b2c1b78379179d1b2e89686270cc61b2c59c8bcf07060e04613895b0c6e47d48fbc2290b36306a8fac6291c460cfc38e873d0f3e19640aa850d1baa2f8422184de8d9718ac30f836b06e6098c66f432f871e0e44197832d06520a0c135c26b22e21b2a8f8c27d04f6390414d8e3a8d970a647218ddd225a38ac3658df9019246cc0d681ab1c2a39640a5912d1c5603248d981ab1cb206fc0d68e15009e04b436886d50f421dec36486f9020a05fc0198e7f04de39ba365c29f053a39bc13c8e9c84d747c47218071225a38ac3658e59032a45640748df91c2a02d40a6826a8d9744b471580bd02a209ae8f9804d00aa1a9435387a10f461bcc365817f1cfe04146fc829f053a39bc1358e9c820b01c40d68e15020a065c0c841ad80e206b28f9c071004e00a46fc8e15035b03a40d68192a3e347b41df91ef86e60de459c5171a2e247b617682df05c947ae19683b3071d446e065911a8f4f1ea43d39100a3d31b2c3d186a6a3cf0ca41c791e58e4e1ea43c98656a3c738fc2dc8e44a13b42746e8453f88f2124c24684990a7e44a40638ec91d7e147c723453f830614fc72551e18c2217928efc48d0161477616382c91cf5476e2408684a3b303a48854e0d9c1a052c71151d5a3aa475e1769170a3ab0bc41724dc38652370a8e7c28b22c3028c8b086fea35746ac8e78df4a3a7431c74851d1878a0c0a8e6c7910ded472e7138e111bb247260a6812ca36f02fc05c8dcaa3570a8414e8e6aa3371bac8ccc7910d51462e02891cca25f16e474050bf89061a1218ac04f014645f409a42e586ca0c541728685a18e3a0229cc70b06050eee06380a285cb014418a853901360eec16683650cc61984313861f23961a1413d86090b5a431c7168ddf1d8a17bc4eb81511cba453c1728e91233242fa6e1c33f04320e3a58fc7a90e4d1a1618a83bb06ca026c33286630cc2189c30f86090b5a1a1473b919b0bde0aec7359199236d1a16331827f0cca1a148cd82bb163e17bc74c829b236d2c7e03a8b1f05360a846fa80c922911a161038051059a19943318ec51b8609548db85ef0de60aec34282e50e16453c17f80c31cb938d60aa8ec09b870a6414d91351d21339617283be8d13030c05f8dd2862b0eec1b2809b062a16e46e180c30d120f4c8d546899b86472418a820b013616e4028806d07760b343318661077a0d4c0bf86f50d121bfc14582f505f218246724dc381360c542dc8e352392120c03683bb059a0d948c581bf225e46ac1e986630cc2189c30f86090b5a337c17b8dc2a25f082c028828b0dfa1bfc34286890e161bd489782fca3970e041ba83bca357198c33086270c3e18242d691cb1cc9462e02882cd22eb028c360868d8d1a1bdc8c8514b867e450e87c8656862b38d48e480510136120c03683bb059a450c89a914b062a39540df80a30d821a3437b91751bb209ec735820704a945d602881bf01461b0434686f70d7a1a1435281512356015218ac09b077614e40368483239238d48a1914b062a44d48c58051059a0d9433186610c4e187c8a783d3014e02bc1de835306ea07ec0cb917522b206a46fa8e11054239ac13d86090b5a3a646ec85ef029a275a8bac06d22ea38fc05186bf0d821a2434686df0da6062409a851f09ce153c74b514ba26a02cc05f80b91bb2452c6fa4315a26a0c540df917523a2395218ac051059a0c5489351d1a26a442c0748e112282065c02882cd07a645641de8df506a600bc03f86b10d0a1bcc12b51439c6a4724028809b090601b429c83bb059a1994331829922ca450c15d827b1d3237642f780bf224e06fc8ba91591ca9450e8b2806f053238d48e4809b090601b41dd83650cc61984313861f05ca0a5c8a7801d040a442c8e89143018618242d68e650bde367c6e184551abd47460df81c51c7138d68e4809b090601b429c83bb06ca38d4713807305ca0a4c14b914f053200741028e212216030c70f81bd228538d62dc86630cc2189c30f86090b5a472c71a51cf853637c285ac03b216947360148054a393026c1b283bb0a72472473d85b9239943ee87d8656a39b198c33086270c3e18242d68e89239717bc6e151c99c4a013c241806d059a01cc1728293052e0a6400e910b1c7a07148a78e530186449c2f78e88a38f1e8c3595127a24e0bfa8e2c6910c19470e1a9817ea35301bc3bc46a38d461e9c33a51a5a31e3b2289ed18f1c011d9e30e913d0ecd23761fd84de8bb7033c02180888a7344b404d83bb059a0d94863918f0a72469473d8e971c7e3a44242806d0bb601448c78e970392237405191290d820f1434683bd0dee0d4c12b45db8166030c06380bf017239547498dd90bb637d246ed18f1d2e147c0e4806d00a244b414c88dd014602cc06380bf01723a4c6ec8df5236611140b448dd853201b402886bf0d821a2434686df0e8e1bdc12b825506a6001c00587830786062422e80ab032e01f40478df48a73463c896809b07760b341b2853911ba16e48e08e3d23523a1a8e0c06b00a2082c8c891bd85161bd48ddc7a30dfd46a604d8365077614e446e85b90c4e187c28f89038b5a367246ec06b231e431c8968e451d023b0c0e4820b090a450c05980c3018e02fc05c8e5d1d7e377c6fe85db82da00e488e453980d6463c863912d059a0a6414d829d0bb6) (q (ReplayFast.packedGroup 6 0x73475a46a99bf2019c74e8e8f058e0a2c10582091cfe09b4737453f9d3a199433083c507c206540c89159003a03a40cb8df91c2a019c05c802f00fe1acc3d1870d05fa0b1416382971d1d0a3689684510cca189c30f86610cc61aa440d828d0a7e0f840ca9159003a0afc161829704da0b9c2d68c870766307a40dc4510cca18ac30f866306d609848a8826d06e60aec59146a988a21994315861f0cc60f14591835506d609848a886a882d345c4721897102d20d561e2886d06a905a608291711c8625c4146826b1c820b2c332866302d238fc8bd881b057638f413d820b1ba20a2c05f83018dfa42ec17e41698cc2199413591711c8625c429f83e102d2390408282e305ce38f47278051169a0b2c1d983b50cde214c7258301212e391a4b8c16904d639048b88e4305960414315861f06a6098471e836b12e20b9c7278c278cde463c7254b4d9c9e390433086630cde392c84b8e470c1a2ce62f88c8c964b03ec2704b23959e0e9c56e497180a238fc8bd820b237a05fa0b4d17104d604144b881691c7925c6721845122a2206c4b88acf074e0dcc56e49718cca198c354481b9c86199433186a9051914fe4368c38851b2c8c5674169820a09ac22891710cca19841288169078a0f841b9838105191146332866300e601bc15f881a851b01441358e4122e2390c165810508a20a344298c09184e1bcc3d0870b05fa02cc06380b11c8e14fc84b8e4f0cde392a146c26b1c8245c472182cb020a0a32228c26b1c8245c472182cb020a2eec146c3571c3e04fc00e8297238238fa0b4ce3d00a209ac72091711c860b2c08286650cc62ce471c816918e22b3c438886f18720eb45dd8c270df61bdc1b783750ec61e445a689710d261c041468e3f052e0084102820f0586032c0fd81af1c12119c62d810301fa3914228800c82d32ce471c9171164a38f41358e411c8604144368375191e02cc05f80c7017207ec1018dd11c8e37b40b4806f096d323e436835305960e9c6474c2780a2309a647c05111020bf438787910dee309e0bf8253234238fa59cd1711c7a01441358e411c860b2c08283c7018630e417e83b30e1e1e4437b8256964b38f4721862b0c3e387c1b5835710da2eea354c26d057509ae082826b07a204141358389a3da0efa135c3890d52390c1d386a904d63932354c3890c56187c896827106d61aa4436830f16470ecc561486d87660e9c5e746a98c4e09dc331859b225a18ac30f827106d6198475b826b0d522b0c60d8313184a16bc32f8c268d530e24178832d0d960e3a135c62704ee198c2cd86a904e2187c56e8313060a09ac66f46cb879243b439346a9861e0e0c18e8b23163216bc5924389959e0c4c18286270c3e09c4643826b8b5a125c2f24105a2e20e2413586270cc6041472182771c76166c6418229169a0de41b78c3906ab0eb45dd4105a25a0bc431586270c3e198c138827706d6166c5dd8c83020a30e41c18379063a323c5a68b391919041614c8779225a0eb41e48e2b1d1e39fc39b82cf06aa1c5c082438984d618ac313861f0cc645c41c4912d0d523a743658c39075a2eec1b5836f04da2d34736859b0452320a365c2990ef23a348968e291d3a1994330837307c22eec365835704da39f2354c2990ef221c433286610d5230e41b9838306f20e041f08bbb191e2d344b88327032245640f991ab18f608848468725a1f20cfa354d12d0c56187c330866305ee323435483ad17760dac13182610e491aa617a82f305321de4896886f10da38ac747915705360a7473f8e6f1bf2082c13d81ad051e377470a870123e605343c886a900a90e26720826b22e2390c43882992116029c1c48e3b05360a8471f8ded052a004c04651e983e60f821c4c26b22e221c414c826d23d238f47218e41059621bc43683891c7d422e165826b10de21c44368299052638fc14d8e3b04da38f41c4c20b051e1a34380432f8c7a14d433a4283a1b20b92135d17123de0e2419787270f521cd41358e9d04ee39bc1e4908a84d747bc1c48e43225a38ac14c87791d1e0a0c19787270f521c5414d829d1bf206b470a80df04d647d6194833ea3df0e2419787270f521c5414c8353065a47bc73b87791d1e0a0c0828e7f22af09b41388e6f05363a72082c3531cee0a643bc8e8f00d6041414d829f1d3a37e413e8ddd019a44b47158071032a456400f8e59037e455c23c80b108d20b848f8ceaf09063ae23bcc0710ef1041603882991cde0cfc13d82771bba3a740828df9053a3a3c8f4c20f0529041605f91f3225a38ac0d68e1501be05348c591e9020947be1a983891c8639de8f683c287130ecc1c44779852a00748854389865e1c9c3d487150ef20e9c1c44b61840a0a521c4c6270cc60e241b9836f16c20cfc110859b1ced0e263138663179e47bc19f822123ed0cbe197838907260cb43bcc329074e47bc5b0836f179d0e2614c828307120ecc1d391f523e209b413b8dd11c7a3934720804d017e05fc14e86f31bda1e8403780430e160c0c2f987791c8d00b621b802d00b147d671d908b8c4e198c2cd8e77179e306c11491ee9cef0dcc1b78b61045233621c4c3b307112ce611485af1ced1b2e14083db22b246ac6fb829f1cd90e26896807107120e8c332862b0c3e19841d386cb044209b413b836b179e47bc1c1838107c2309c4ad833f0c6e) (ReplayFast.packedGroup 6 0x2eec2dc8ecca5230b74058528f9bfe425c6f7528d9cae425c751528ba512425c72a82a91bdd4a266ff82a91d253b0674d82a91c090c568ba8465062938d63308663093611fc88b844d85d6478218ac3150716071c8ba8069009a38d423c854f0a96139c2a8844d231e38b476080e502aa04bc36886d30f421e4437386e1030e4a249388ec708fe3afc84b8e5d03ce066c1e38dfd1d4201bc16e927aa51338b4168926b1d01113618a8e350716113422c8c5aa50f0f1c61c528585c249ea71ac31505a2071c8ba8069009a028c36087910da6146c8c784951c5a153c07284e71c6a04ba940c4950a9e139c026928101ca04bc0aa8ed2a50746947175281a31e38da930c1c700d2498293fc04d000a01625a6c48b09323b3218ad175062a119603a849108c90c560e3917524de2d3418a847f090649148c78ebf00e60b8c9249097217e0d5c72e921d1d420b6c93d4315969a0b640e3917500d2013405186c10f221b4c18a91ed231e1254713854f01ca139c09781551d290c565a682d900d2071c02680a30d821e4436991751d0a146c8c78495062a38b2742c04d231e1254712854f01ca139c09781551d0904ce02692031d4a38a40aa8132a4fb02bc14b8205227149ee33084950a9602c406d927981ae15c293bc04d227149d616c8069038e39ec8c78495062a389a939c48b0a9d2d368ba926f074618ac30f8e9b1d8e01cc1718e8b24e611ec22c918f1d9a0dac71b909706aa03941ab8e67177606045a652739d3601cc1718e8b0746489c0e38069231e125471b83158a9e03941ab84e70629486e36087910dee1af43d086a51d3601cc1718e8b0746489c026921b05b6081c387829704a6052400e835306ae04fc71b526f893249bc938c2eb242949be24c81c724a249a48c792651cf63a54713926d82aa49ae1ab9136a4d30b2c16a8e7ca4cf12642a784e7038e01a48c792651cf6498471352658cc2198c17385e524ae1842928c4990a9e139c2a581c700d2198417882e10bca18048c7857101ae02c40398e911cf6494471382d508f649860728357062945d686392609d7301348ba42a985b60aa204dc09b1d71498e0138082a4c3146428d8ec2a4bf02fc05a8df6a4bb1574433525b9d423a441d186650cc2198c06c80cf1cba0f8492ccdfd057e48ce14e9232a4af1994331807305260a5c058820f019e0b0a92ac07305ce0a5c010849308d1494e74b8df51d26147c3488e90a4a33a343008e92a49f38ac716924da4721182909c66f2425492e719851f1c59492671b84831c59491e92382d105a6485475c5247a3da3a3c90a9210a48b474c2418e9aa483484492052439d6a431c28f8eaea4833a3c1698eb8a47f01340a8812ea47b04148f18e4e88c316e4230521185a2484291dc5b9246d48e6168838b0012002c0c6845b051d48de28d8c70969b05445a652358d7a028a919c3c707162b1a918d21705963a3a917d17b22ea38fa8c4c4812311449605183c7224a0c0a916c38b18d548ae2409229a18e3aba913d22705ae0b6473f52279d160b5475c5225a18e3b0a911c5b918e144e689c8254a413120c90452218b723a3a90fc5cb05c91e2e3d2878b0c39482e1d6920a978f2f1c1d98c308e1f013490f43b987160ee21b4d1990e1d016e1b4805aa43f00ac02a521d82a202f41649136a4373a6c1538e78a4330134891521785a20b1c74e5153809a454a90ac5a90bd1484e2dc8ec2835b009c0148df3035a383a908c2d91d35483e1e38302a41b15742565137809a461c3b186fb04a6001c0019136a30f013435686d7230d446624291188e271c4c12b520b874e2eca904d0c71cb9454e8a986bca40f12048638e2ca40b120405152039d3a0d5c7145201a3021b82362c6c505121c163b18704a2cf01cc8b351ff85c217a28fed1fd1c9d0a9e10782a6a3fb0e2c74d47418f221d02154c06f05520a4a8fdd1b5014547e635f80a2a13f028c256909f0d7947de1708606a3df3a341c58e9ca3db01cc17151bd92e20f32153c073054e0a52393c7970e4d46861d98c20a2e3013405a807f00ae466435a515d81ca04b28abc38b0511454616f83bea1db01ac144481b9036028a845c5dd0cc2198c84550e5a21603a40dd50bb82b60554703508b8912181a730c3a7079138260e681cb22020e3c647c7ab0e531e943944b4d809a02f40df81e1025a46043754b238ef61c0a4b8c4510e711a6634c874c85c7085417182968d271d8c3494853a2ba079240dc77b0d851e5e3cb8e2102ba373a3cbc15502a6374a393ce311cc205446f1470d8c02179237ec6370cad1aa6872872688a31e643cb428d8d8a028a135ce43225a38aa0c8c14b068105a61948340820b0414135917102d244b41468e2b0d5239640df804f1d3a114433281950322007400f80e90376206c747870d10a63ae437e8479090611a475746fd858e01ac06186fc90a7125c33086630162179406786108e1b3a7474782c708a202bc2348eaf0e1a0bac8e08e7e8e1b3a7474782c700d6030c3868eb8903744b471581bf0186013c14b80af058a0b9c2328eb91d5e01b4386c4830dfb449c2f78eb68d531144146912d1c56013c74e81950322456400e801f01d2065c6fc8e1500ce02e4017807f0d661ac43d187a10d7e1c3437e86a9052e02bc16282e708d20bfc75c8eaf0be2120c75880a3212e)))) (q (q (ReplayFast.packedGroup 6 0x1e5e24a849724421e5c911c66f2425488624b84891d99485605192150d7d487e2b8854aa437139c02684f71c4e3a540728155025d484e74b8ed7218e0e2c9118ec2a17b11bc4544713831a000402c4601838e072475a400584e245bc002445f8e26028a002c0050c023ac422f84790e1a475a22fc0050c023ac4034804d08be3ad494b848b037a1c342a7922709ce028c360918f0f2238ac36992a088bf00143008eb101b6016c034804d039242f438692270136028c35f87a30dbe1d1c8638eaf217e02c416d8e8f0b72118422f80090a56062285fc07324422382386c2e10e1942f600286010f2f12247584601800a016c315861f038e484c23c86010a9642f42a890c7231e0dac924920b0f2e42fc1ab85d718111e5e0298ecd25023b4c84b86d10f2e399c3d092a28c03180488c8ed709064892300c47905c2179486386011d92120475f5213838e016c034804d242642f491380a30d821e443698e852426001424a81c700d2013402d90bd244e028c35e87a10dce152c2a8854f09ce14bc029862b0c3e49849419097231e0dac71087272416079a909c1c7000a01a490f924723ba071c0348005243e491c913805b218e486c8ba838b242631c28bac66f1d923a5c06d9174a437071c034804d01461afc3d187470dfe1b7c02d8ecd2436445c06d838b041648e422e886503160a2403e81970532023c702524785c21794300928f1d063a4c16a8eb8a43f001424b84891d9219bc7664c43871648e40c5852b08b900160028c43243e11e423f847b2532445a90fcc43000a01a402684950a9e4a642739227253948563d187469887001402d8c4308fe11ec85e91169887071c002849b00b601a402686611886153c2a584e7217a489c05186bf0d821e8c3c886df0dfe1d1c36992811d0a431c8c79261249e15c493a80d722eb01cc16d80b0a17b0b84863927b24a23af61c5886498871254002c05b00d2013475e8365000a3ad473f81c9218e3abc85e92270136028c35f87a30e8e310c90a50bd85c217949478eb71d1e10f4167920c86cb11f423d9224800b3af4002922706ca4772744c0d701610d968638069038e013405186bf0f461d1c02d8365087642f474492471da542f603481c7009a310e005913886cb431c35f87a30e8e1b7c35e87a10d4a071c02d8069009a45d485e838b031606340cb800100ae05249238c4306c942f68638e898d7e1e8c3a3805b00d2487c90d4c4381ae42f2002c1c700b601a402682e10bca17a486385eb251e001493f8e871d1239ec21e82d10716028c62186bd083a1e84630874b0a6a12b293fc1c700b601a402682d501461afc3d18747241a10f47628e9908ba11bc1c58e0310ca0334058520d809a028c35e87a10d4a01640019138800b071c034804d000a002493f8e871d1210f473d920d05a2028a947c07305260c6618c80b0a41b016c034804d0d7a1afc3d087a30d4a1d2c36f8057095a48340c481490aa2394c0cb80d703f949fe00581c700d2013416a91389d7b016c034804d015a02bc23c8ebd1d6a072486384971d5e489c04d80a30d7a1afc3d087a30d621d1c90a800524fe3a3c2dc846d08bd49fe15482931bf20a642378082a42b118422e8e8f08de0aa46fc4ebd88f2016c034804d038e125c91380a30d7e1e8c3a390c71d7a485490f924788c248b63378ec2a43f19bc7618e9708ba0aa42378e00a42b013424b847900d2071c91380a323ba1b043c886f70016095275ec6bf0f461bfc36f81c700d2445c90d92391d794776743866f1d153af635f87a30e8e1b7c0e38479015202b402d8069222e486c22e838b08d611bc0c58ebd1c0a065c022808aa2eb1af43d086a524fd42f61ed81fa86cb126c330856f00b63b5c733921b0aba48b218acdf905523a3a02dd175062a016c05e80bf01824a5c8b7928c80b7016c1b290bd00b647b494783151d3a431c938923123e24a7a85ec05b217a4a3c02d82dd242a46e418a91f1248d016e02d91dd2526487a951c6e703cd4a86072923ea52745bc8eec05b0b960c5495291d7a18e47c202dc3150136016c147d1d70135016e8ba8315251e153c2a5805b25261544273806900a639fc7588e9d1d664a5c863918f24ca425c8ee8797037a3abc7158e8f253e1164072820b247e1b4436a87a10ef61b9c38181e303020a3a949c66105c24a4c2f286010ae1016e947831500b649c404d847f25420d9474e82cd253d4a8694791750a96016c24d866105ba4a8418a928f00b649c404d847f248f491c94f405b893645d4947831500b6026c23f92a525460b92952d227253d4a8e2a5866125430f542b8529fa2ea4a3c2a784e7062a01a4026929da31e38ac75980e5038a05548f0c0a322fa04ba02dc49b251e0c548ba86610cc64a6402d82c523c1016e8ba8315251e4a6424d929b00b6431c23d8eaea537198433182ed23c1016e8ba831500d201348c78e2b1d6607140aa843b00b54a6624d854b0a9e198417090c724f617a42b8806f083a0f546fc8eb71d5e11bc21e888aa52f3ac484b8e58a527425c1ea8eb088d301d4234528f892a45d28d7d1af19110c568ba862b0c3e0e8c18a80b3017a02fc05a80c1251a4a2c1c5928f00de125494891b92526425c72e8e53231e4a141b58e211cce4a561ab85b917754a4e1d1852f0c56187c75f91a525063a0c1b58357250a) (ReplayFast.packedGroup 6 0x7ea29bc00908f23a148dc82e30716016c004853718d61504630848123b614bc14080050cca198492d9095176611841ab83e103e607dc1bc9207145625a45a2813f0202039c70b509580b6027c0508069009a18ac30f866106a60dac0bf813b06e61bec2b68ed38ec607ec372819703153ae614e8acc9d0b0b8c00484790d0a001402d862b0c3e3ac4226838b1d06431c75f8481250646941ab836b176539ce004847924e2001474e86851d46002402d86650c56187c330909509023a9c5e3d097231e0f841b58461a4162f1a171c009000a016c332862b0c3e198423091190bb61e5c71a8483248a01cc1719225212e0f8490490c7231e0dac7578e69878e2f1a71ac6650cc2026c76b909707c2399c76983c702ba2f1c1ba897c8f2f00243428ecd0906431c75f45dba32a3aaa230c009000a04cc74791d3089612049378e96826711e4932402d9d463a34005c2e724ad0026002800905ca0a3c004c1330d0a001402d8069009a39a401691ed2462028c35f87a30dbe1bfc3a385db1c6a1e5c758809b218e3abc85f85b908c2002400581890516065c14c829d1bf2033c04747978f2e48c47348069071621940c6818b1ce6001c07080e5032e0a2414c829d053646e4742924f0cde463c9094e859c3a381473c80471d7139ce63886610cc618349288ecc9c6b176c3428e6900d201340998005005a47b491880a30d821e44369805b1d363a3c3cb8e350a9e488a71ace9b00b6486c91145db8d0a39a4034804d0266001401691ed2462028c35f87a30dfe1b7c71a8e730bb63ac2739c685000a016c034838b10ca06340c5800701c2065c1448299053a0a6c2ed8e191bfe39cc22680470152022271ad1ed1d26176e2469270805b1a147348069009a176c91380a30d821e4437b802d231a016c34282810f2e489c1c58c71237238d48978e8a805b1a147348069009a176c91380a30d7a1e843528e851d6200b4313861f0b593a163428e6900d201342ed922701461b043c886d324723a2c74292a2a4731a147348069009a176c913813300b648e42ed805b1d3649d4911523980e6028c35e87a10e16117c89c8353040a482c14a91fd85320bf28c6d1911cfd3ae606780888bb71a14734800500d2463490b91fd0bb63ae473f402da1323ab40168eb68bb701a402680a30d7e1e8c37f86df0266016c1c58865031a062c003819705120a6414e829b24ee176a8fec6851cd201a4002918d242e3ae4741518d892e00148c692651d1d46363428e69092e04cc00282cb24ca4a6474c843f1d2939a60e381bd252e18022edcdf30bb639a271ac04d232104ce002813305ca04cc147c3a30b960a3a099c685000a3a8c02d8069009a3a740e3929d1d560b6405186bf0d821e8c3c886df0dfe1d1c3699095026647b49268e8c8267122474e8eab038e04cc73e4685800a016c315861f09361a1423c847f08f60d9488b8e352536431c8c78eaf1d0249bc1b58e2d0e270e2c1ab8bb28d0b001434282e50936001433086630d0a183402d8069009a49f48fe918d23da490494981c701461b043c886d30e2617c43378c7324260e2c90d854e8e271a148c691ed248201a4026805b0936001433086630c1a49f494981c701461afc3d187470dfe1b7c35e87a10d4a05f4389518da3fa4634342922724fa126c00286610cc6183402d8069009a48e404d8e7f252617c4039912716c344e414c8b60a4731a149138069009a028c35e87a10e1649f424d80050cc2198c306805b247217c463983a7060548e691c80730d0a489c034804d01461af43d086a524fa3a2c940805908763b4a940c069009a028c35f87a30dbe016c01280010006009c0c492a11c0a065c14c8090a4731a149138069009a028c36087910da61afc3d187470dfe1b7c02d90c723fa48e42a78e85250249d427b84e724c2493a8fed27d0936001433086630d0a183402d92a523da490494981c723f94a4e04d8e8f0be2431c94951fd80d2013405186bf0f461d1c37f86df0d7a1e8435291ed0936001433086630d0a183402d817d092a47f2952c4950c02016c342849b000a1984331860d24fa431c91380af015a01a402692a501363abc2f88da3224e16e414c82931d1d4a963428495015e02b491c82970526081414c92a123b94a8e3378e86a54301a402680a30d821e4437b912924ff0eb4129523980d2013405186bf0f461d1c37f86df0d7a1e84352849b000a198433186850c1a016c0be91fda42619bc389d1171d3647f491c871318e6128422e527d8936001433086630d0a183402d8069009a3a74755927f038e0b6403982e3014639f436087910da649f4099c133253f19bc75341338a9e13dc2738132a4fb001403982e31cfa0b640e38069009a49f2342c49b0d0a001424b929a8d0b126c0028685092e1132342c4970d0a46360e381c50c0246347154685a53a125c00280690d0a39fc93282c91d723a3a342c49b000a1984331861100d2013494e82cb01461afc3d187470dbe1af43d086a500b64a7c1c58713031a31cc0048007094249dc22e8684a53f125c2f282e7253210f474c529d800a01a474e81c7092e49949388e8d1cfa49a475c444d8cc2198c226529980d2483473d52939d5e16e46d1471380b601a40268712a4ff47bc7558c7124a317346395249832e022a923d1b91d7d488674d866f1d1d)) (q (ReplayFast.packedGroup 6 0x654074869105ce0374934804d05c6153c273817f1cf638947078e8100d6053409786d10daa1e843bd86a50d86025c05146ad896a18420bfc49705c6153c273802b09ee01c4896914102620654074869105ce0374934804d02fe4644035820b0df649dc3b186ad0dae025c71683570269025e315861f06d600ac00281050cca198423d8459012e118484b83e085c700ac24b84f700e244b48a08131032a03a434882e724d201341718e7b035a38947078e8700d605348ed912285c700ac24b84f700e244b48a08131032a03a434882e724d205fc171820b00d6013493b919109021bec7198e1b0ec60d5c0a691868d23198433185e501621844332869082ff38440bf8e2689ef49a40028e411c8a38f405f86c90a9e13dc70f8e49039649b2364c00524ca38fc105806d1c8202fc0168e4b231249da348c0d9019e06ea254ce8105c738b470b817f86ae053489b4131817a02fc8b1925e8183485c9188e8c812f1a447418e2f1c3205348c5402b800a041404b802b013603042dc9228818300ac0bf82db1d1d00ae04b802b026247b416e80c123720252098d0c7012e489c0158005020a01342548071225a45040ca80c1032e037407482db05c6153c27383651d0a16e47408e2d1c2e0d5c014814d02621b443d086c9020d3a168968e911c4e072c74c4365809a38dc74d8e8b03960d5c89f8e8485c70b6c038819501d203748968005009a00b41b28e9923a60b8c7404e9980e2065407480dd225a0014082804d00da120c2dc8e7b1c22389c0a68357025a1b543bd86c3014602f405a8e5522b237d21b2c005005a01c40ca80e901ba44b40268e9b1dae3a1403591190daa1dec3618365014512a604a807305b60a4c188c31101610d9605e80b506c9030633284a8812b001491e402b84e2001401580c1005a02bc0568097244e3a648968195003a03740748297218e025424486909d33122472340c1815e02b4002810509162d342488e471d7e06542dc801d052e3a4a015c271000a12540168097244e030405780ad005644b40ca801d01ba03a414b90c7012b11e40028105009a025403580a30d821e443698e850b723a04716870d1c2d3a160268e371c3a1c34745409588f202bc056804d00a6025473d8e2700da0d5c051917d239500ae0608479015e02b40028105009a393c86391e31c8a0a9c154829300da38ec6f68299014600ac23791b501052f1e0e58e371c5a1e5e2dc8e268e1b0d5c8e442e39c5a0b8c70b43659cce456470242e384160d5c0a6914c812f001433282e105c6062c17080050cca125c3868497012e0b8400289030f2e2f1c93d83648f2f0b843cb85e4978f0b8424b85e5012e062c3488005009a18ac30f927b251e0c34016846106d644b471e82d5245d240e038806f00ea37b485e8e448f2f0c7c948478785aa39ea04bc2e1000a199404b82e39c8601c48a0819501d2125c171409783160b840028665092e025c386ce47095301c48a0819501d20b8e17180b0812f125c938818b0d22025c1688281000a041402690c7095201c471e8e4508f6115443083b5245d12a60c58691092e431c17085e5012e0b440358005009a4a14058802d06ca035c05186bd0f421d2c2548e811d8a10f490644a98bd6062c3488005020a115485184a9087a3b542ae8e648d23001405e80b50182397c6ff91591c8d17e60148315829a015204bc18b000a199404b91ed1c7e01c48a0819501d2125c94882e3819a035c0dd418b891a1c320bfc0051c863a3c038805a812f025c1708005092e179494791d31d2638fc73d8e9900da11ec03882d5087a49ec016920c812f02d40609288812b00147228e9100b7465c0ca402d8396073c719912d1c95001600280bd017e00b402d8e5705ca0bb48a7405ba2de00b600280c1017e02f4016817f04e2025c02d8005017e02d4060802d012a189c30f818b1bf2026c3488eaf0b72240a0c5c0970502016c00280bf016a03040168095017a0e2c63890c7031619bc2dc9213212e39720c5c0050166016c04b838b10ca02f4060802d017e02d404a848901620c2c1848c73186217e43c3873d0e760f3204bc005017e030401680bd012e05fe9468e9d013f4a7c7554097800a02d418a8005016a02f4060928b005a3b048ba805b000a02fc05a80c1005a122404acea31d623b34944838b0cde31c476485b91d7e1244923402d800a030405f80b300b6027c246870d005a497c74e806f071602c41758e7d012a11845d99203070225a409f80e71d4a056c7094095813e12343868005018202fc0168e9d0716016c059925f00de02c41758e7d017a395c04a809700d20134315861f06a60dac0bf837302de3b4c37d409f800a030405a80bf01663a8c6ff82e100de002624b80b0800b001400482e5051e0026004800500b6199433082e3013e44642ed879703160e2c63885d71dae425c1f08e670d0b0f1c618418b8012475c04fc00908f249c41718009013e028423c8685009a062c9158e7f1d6a153c94b84f709ce38ac072923f0daa1dec37c919083173a14002805b0cca18ac30f8661178e062a739c4610a6f463c1b5418b8a6e016c171838b1d0a39cc0048e8703162ecc23083571c660e044b4813f01ce3b3c0ad8e1a83170e2c02d8e87013e0284034804d06a605fc1b983750df630c43b183c70dca398c0c580d9032e) (q (ReplayFast.packedGroup 6 0x31472b44f7807203248bc40d38cc215bc7468e551d2e3a4c1e3851f0aba330204bc6610cca00941f081b706ca199433182bf0cc215bc04b838b01a6147c5158c5318d630c4566807d03ba37ba04bc6610ade3a346fa8e551d2e3a4c23783c70aba329a044d269038e01a40028dd71bc237646ed8051018e11ec1c5820b01461afc3d186df0dfe0a2414c829d0536372c6ea806f0086025c88d80cb1b9a02240708197030d025e1c58661012e0d9624c921e855300146f482a78cde379206bc51f0cde0d92069ce011cc63b240cd846f144d025e330856f000a42746f28de11ba61574635409597761a9c5d94025804a001404b4025812a01a406b802500e60b6c149829905520a9c0e3828f04fa00140698dde851f036c0bfc4890161034e0028de90906375c02880d28263036c24580b081af009424b82db251e1792069c0051bae37846ea8dcb05aa00c423780bb010747ec0414025804a034c27b8e4281a7071c0e2860100f3463c7154025a2f6001406b8131247a0a3c01580c1004a3a047168ec700a2082c07283570cde3b0c12c84950a9e1bec27387630dae04d2012c38b0c56187c1b580c10d92034c012851b18e205fc2dc83571d1500961c58843108a2ecc5dd84590a3e05fc2dc845b01ca3a2c76b84950416153c2739261026a1b54369877b0f221a3c38186e1001a0a240c3802500f20a640cb80891c091b3e50583ad14451b260028dd71b9e4a546f4428f826248f406b80c1000a37647478e7b1c4e3a6c02880e506ae0a3c24a854f09ce04d436a877b0df209e4735820704a50a3e3378e96826318ac30f80d706d60014170818b051e04147218e451ba238f470f8e4701a60d5c24b80b10262240a147c18b05c218ac30f80d706d6198414784970bd21b2493d854b0a9e01bc20e857103a21b3c75792971d6e37e4759846f0872222a367c38b108a0eb41ed885c8d93062c170862b0c3e0dac35280d3016201bc3648eaf24863ac485e8df88d930e2c422886510e22184925845506ae3a02353c455175d1a96315861f06d600146eb8dcf1bba4274389428f85c218ac30f836b000a37647478e911cf6389c0698357092e02c442a884d0263115442540d78262035c147923c8d230e2c91d43659dae19841b245f9861202c2254c30b01610d962b783651d990a3e13e828e86cb0e2c3378c6b0aba399a147c0051bba377c6f4838b0b7231c48c7909c81af04c400282e1051e035c24b80b1231e09f46e88005213a3af46ee43158e8e1bfc36f851f000a310c6ee428f83160b840028661051e04147228dd11c8e38e406984970162463c481856f1c9611542ae88ae851f062c09880c122f6125c8c7828f1d0e3b0c7318ec900a2082c23d82e3818a44e2147c18b0cc2463c2b782e1000a0a3c84e92430a3e034c1c58ebf1cba4974058428f831619848c7856f05c20014147838b1bba3ac472c80d30aba234c058428f83160b84002886518d602c40698de30ab2378212bc0051ba603146f041ada442463c74b4131800a09f46ec40c181820b441678e7e81831e1c747409784fa3742003c289000e082c0c68e810a3e3a1a04ac005005709f46ee402989321132002c029000a00ac17240818ef61b3a015c28f000900a68b78005800a00a47218071032a007c01584671d5d00ae002802904d6390c038819501d238540a6802b026247cc082806d010239fc8f68e8f018216e404d8095243207340df8eb51cb2126484b844c812b11e4938408180da0014014826b1c8601c40ca80e91c2a05348a08197005604c48f9918b0d4e1e8c3598095039a06fc75a8e59252e45646fc846f0101025601580291d3a00141358e4300e206540748e15029a04c48c586a50f421b4435e82c900da037402680a3025e11e424084e70a9e3ad2014d0c7000a041404b81ad23da02548968bc7012e06b48f6809500e20654074802b026244b400281052422013412b91171c5a385c7488029029a01ac8a985d70145095e04b81ad23da0254038819501d200ac098912d000a041404c9211009a014c332866100da05fc12b80a30902120c22c847b1c3a3b5c766814d212e0f84733817b078e25f212bc005020a47b40bf804d0d7a1e8435282570b7217e470842578d7a1e84352804d0bf238720d6c097005600143308663244e0b8c038912d2282065407481ad039607040168e291c6e38b471084950a96425c8ac81ed0c1a38bc6f58e310be211bc85d89a4835b00ac04b922705c601c40ca80e9026244b42548097244e00ac171912d0c56187c1b58005020a0d940d685db0902120c22c847b1c6a3b320d6c77900da01c40ca80e901ba04c4896804d01461af436087a10f221a94369869104ae06b471283151c1d095e036804d01461b043c886f70d7a1e843588299000a0414894920b2272095c22a8003040e0d5c0418e23055a37aa348c04d1c52384c3868e7c86cb01c40ca80e901ba44b474c836485c700147278e411c8a38f4036848305c613de0e5802d08bf463c70f42e3817e001402682e31c3e0d5c22f42e3800a309a0bfc7971c6d02667508e8d0b723aaa04bc49724e2125c015800509ee01c48969141032a065c074869105ce025c04c81cb039e07040168e291c0e389c710802922b2425c7188deb250642ec14e843b22e1025e015849709ee01c489691410262) (ReplayFast.packedGroup 6 0x3b5c88c851f014639a436083530f221bdc13d8253040e39e2044d269038e01a473e8e570bb63aac028866f1d4e0224046854f09ce025c8c78e29240603948a38134812f01cc1028207052a0ab4736408d80a2395c03980af09160a5c751820505c502266fb80b7007a02bc2a784e724c2463c714403d80e6199433191690525001e3308665004a0f8400482ef007a001c044808d00de032424a80b0811b009400486610cca0f8401e81b7011a0e2c33182bf0a360d92046d2691cf639546fa8051078e066c1dd8521147d02260028de91bb2374c2dc838b250d001e01280090cc219941f0803d011a022404b838b0132001c0694099812e022493486a701ae3a1a01ec09923de48da004c0250cca198c01e807305ce0a4c14b820f058604cc0658008826700f4173807305260a640129269038e01a418a8e811d42397402883c7018604cc8944315804a00f4331866500e60b9c1498297041e0b0c14c9269038e01a40028133062a126405880c908ea376a18ac6610cca0f8493481c700d20c5423a80c9001111d60028dd71ba61a2402883c722510c5600286611bb6395c75380c90a3e02c4246856f1d4615746608289874e31aa0b8c02502e21b1435286d50da105c63328663057e18ac30f836b000a37647468e7b1d2e389c28f83570d922afa069ce870a3e05c2046c6610cca00941f08e7b000e034a01ec02524d2071c03480050cca198c01e8ddf1d023a44028820b07160c5404682888773034488e4355818e11f405142899d223a840028ddf0cca198c15f8dfd053a02e456682890dfe1e8c35f80a30a7a3b0c84b8ebf1596127423a8ac908863aea18ace9107163a0402880051bbe3a8493481c70cca19841f08e5d078e030c0b780c90072063424c854b0aa215c422280630292079c34686ea831b30c43308ec30a6615b4619416f9d223a84332866324b100f601286650cc600f41aa909701b21ac436a86c500de206c06c9097004a49a40e38069000a375c352909d1bca01441058481062a05bc3d186f50e6206348e18460831b01bc1c581c700d20f141dc8353027e004406e818d0dc61dec381912b05111b161c5802524d2071c03486650cc60afc36f86e1053a02e456687ff159e147c22c8e870146082c36246df800a427475c8dca8dab0e2c06c9097000a19943318ddb1d4e147c432827b057639b4566829f229237da358c0d9212e49a40e380050cca198c6ec8e8d1cf63a5c02884810a3e1ac4037881a8d6300146ec8179212e3a5c06c80691bea02e405186bd0d7e1b0c3d087a30ef61ac436f875f0daa07f42a885451d2a139c2748e270282007c84746d5817201a40cb818904f600048d5807e86ab0094332866107c20d5473d8e7d1ca61a161c586d486ab1984332802507c200f4246926900d20144003854f09ce1e1c1c5820b0d0a1e5c3a3835510861c4c17a82890e021e4437b927e86ab18ac30f845906a9210e930918f1c411b561e38c390daa30c2342c025007a001c93486610cca0f84246854b0aa21a14067806f000a198c6ed881b807245da1aacc39231e0dac1aa4787891a152c2a886610cca0f849348e8d1caa0f1c06187970f0e1c4a3cbc62b0c3e39ca3c3c1c700d218ac30f818103ca1bb43bd86c30146116429b886c8d0b01440e380690cca198c15f81b707760e2c105868506ca1e1c6f7829d01722b3c144845922c11e1e1c583650e8f0f1c389cc390dab11546164685871600146ed8e571bee066c4ef829f04f639b21ddc1c700d23a346fa8e55033602e41e381e5148e28fc3768459103502ee36180a2800f01443308665004a0f8493481c700d2022404b80bb07161a140b8851f1cc60f1c0618c3908b2028c35f87a30dbe1bfc003829b04f639d20b8c0390cc219941f0862b0c4e187c331846118620dac1e38171212609ec2cf8e5b1ca20eec7324685807218ac313861f0cc63a9c28f846106d605c4849827b1d3e167c7368ea90777162c63640bb807201dc06a86610cca0f8424d862b0c3e3a3472a92531cd20dac0b8911c812f199433182bf036e025c1c580bb06ca147c73192331c010d966188acd078e0a746f740bb9cae37dc753819b0a3e28aa04bce8d1bea395474b819b078e147c51f4089800a37646ed8dd3213a0e2c342403d804a19943318089007a39ec1c5809706ca023605d808c86cb39f473d8e830cca198c15f8df308de0a745654097807a39ec1c580251cfa199433083e11ca60f1c618851f06ca3a1a01ec0250112025c38686d5007905b623d83ba811b00e403780d1011902ee13d82ba807b12642a784e70a96154429792690cca198c15f8713071600f47518dff053a2b3c5668455159500f623d803d1bee031c930913d1bd500f623d838b01a201440e38069017611bc051926115961af414e829f0f4238a4736874b02da00f4253842b00c51c4e9348e8d1bea3a4c05c847b24cd1c3636886d5807201bc068919c8da3199433182bf0da20e2c37086d51d463b2414e851f15991b863328663057e37dc700851f0d922b3236ac46f1596314c14e851f1d4d1b463328663057e3a346fa8e971d26147c2378af10d9309ec8d54097804a022493486650cc20f8404b83650d4f01440e3806901a60e2c10586a70d7e1e8c37f8289053213da353c6a71d46397c76480c324091a9e23d80a3018e))))) (q (q (q (ReplayFast.packedGroup 6 0x146ed86650cc6375415d808c8053001484e90a10051025e0028ddb1bbe19843318de902fe425c3068096807b001c8f6800504ea3762012c271000d00260048007000a002e13a8ddc80131984332800907c2001c8f680050cc6002c6ef8ea11cba3a440b783c7071630e40c680251d8e17343048c3a804b00e48f686650cc61264226802504de0aea016c13701f1009606a91788017001c00486610cca0f8413a91ed000a37646ed86851ba500260038005004a001c002800b0012001c13991ed000a37a43488dd880130024003402584e63772005c2731bbd002624b9270800f19843318025000e390c7228e4124d201b40058009212e391c23d80c7005a18347278e3d00a200146e886270c3e09ec71d85ad040e44e41da91ae805b390484b8e471c7a01440368e4324d200b401e809f02d900f684b8e47018e11ec0028dd10d7a1e843a5803c805b12642a58e41212e391c063847b000a3744068805100da390c1e281f304f638ec016809f8396117a016c0051ba244a406b8299236637b2004c00b000e391403680251c86002471e8e411c96462401680051ba249a40bc827b1c76027c05c8ded00720ee204fc2070131002672591891c8600b471e805124d239040028dd11c8e031c1aa86bd0f421d2c004803d82f239342f9809e8013390c0168e4100a2392c1aa86bd0f421c2c06383c500120c0a005c0071c7a0144722806d004a390c9348e410cca19841f08e3903820f1c061800b007a48f4727807309062d84894403d9c8638f4082862b0c3e00f422c85371cd100f606181c100da04cc2f58009007a391a099c0c303820144892407980e64212005c025000e390c330866507c238f49348e411c72030c722806d03820144725918901461af43d0874b0e160f1c005920f0bd600f472785ef1c9900f6028848d0bca0b9c917400b9c9638e40618e45020a1984723856f0aba330422a90a3001317cc7264007804a01a40038eaf1cfe3a7400481d1001647c401e9297018e01e40028ddd04f639bc069c20701a500f601e800b83a239fc74e80051bba002c94b813304f639ba099c069026601e60e280788267081c063847b01a70b2404cc0512271002e73f80690c023ad4240851f000a377406886270cc605e413d800b01123ab42cf809900e60b9c14b84450137004c03140999cde3a7433286631d1e0aec14d8b070b163ada044c03f2125002e74e80051bba09ec73782070592014475880c72271002600380251d5e002428d800a807b3ad428f800b81363a74313861f0cc2198c30485ad1d6e17bc6cf40099d3a396473f82c9000a3774004827b1cde081c24c81bd00a23acc2a7918f04aa139c71586fb01ca054c3b186d7025d002672c81bd00d23ad42408009091a002c74e80c300a20b2405186c10f221bdc74782c9237d002672c81bd00d23a74061805105923ad424080a30d7a1e843ac851f1d6215740ce846d0a59001e0348025000a071c9348009000e022484b803d1bbe3a047508ec71d7e014423f80c70be2028c35e87a10e161d2c04c8179013f03440fd8203235a154404f4099a3a23a8201ec0250012001c04490970cc2198c306803d01a6026409986270c3e16b40d641338c4e187c2d68ecb19c102561d3809481a749a40e380691d563a2c766805108f6031c05186bd0f421d2c06380051bd203440bc81fb04063b648d685510be6027e031842b095900f63308663212e183493481c700d2189c30f803d013216b47658373026502663308663212e18340e886270c3e4a342d68ea90bda146c6cf4097800a37646f0838b0b722ce201ec3c5212e00146f48eab1d163b34068827b08f6031c73c8099007a381414c829b23663a6c0f980970a95022600480d30112001c004802502e2027c33786270c3e198433186090b5a3b542f78ce1035b0e9c8d7417f800a0a9a0b8d269038e01a4002862b0c3e37a47458ed701a2014488c851f08c205e413d835306d639e485582070406065c12985510df61d8c37287610312151406e84e702810226004808901a748b47634089804a001c004808901a6027c313861f0cc2198c1b986090b5a19bc76a85ef026746848d740d7854202e489440d3813e0f1493481c700d20014313861f1bd23a2c76b817904f6014488c851f0132381401c83730b5a301c1ab8e37000a37a4068806300e604fc00e8295053244842228ecc813339e405c82a1007902260128009000e0bbc044806f01960aa40bf870c811300940038089001205c436281ac811b0a6c5664089800a376c74686d50e1900f674580512251001e3308665004a0f840049269038e01a400280071bbe3a047508ec71cba01441e380c3011201cc0468ec3007a034c2a580990dda1dec36187110146174c90740d388f2034a01ecea11cba030c03486651bfa06dc01e819b015e291c2a585d70aa2214a046c66f1d8d02267508e5d078e00146ef8ec70cc219941f0866305de3a440b7838b00de032461c818d01621734245860d1875001e3308665004a0f84004800701120234315861f231e0dac28d846081a7014403980af05260a6489440998aa2032401c924903c9025e0288073015e2d3414982992241023601280090552025c04691dc812f399c3378e62811b198433283e1078e023428d8cc70b9a45fc664408d8186014493481c700d2) (ReplayFast.packedGroup 6 0xd6a399c4d309c11cc6395832102d116fe2e685be8277193409d84f88e5f018422447238f2a196238ec11d09c51c4e2bf857d00450c66036806b0b7d0c1e18383188e1b25c41e5470b83e202c2384c11f06a10a8e17b82a28e0f0ca41c9470380da01ac37646ff88a21dd237dc4510cb11bde24586f3897602c2376c5750b811b9e036848307751b9603780cb01611b8e06786e1808a443a16cc6e11e0e0b6478546e1859a0b2c78846df8152029c2f246b580fe1ad40f146dd81ea062a36dc16b027d1b663198211004615f41274003a38e46ec00146d5808a45e22d3c5a30b4e18ca369c5850c650fde1fb83f50c651b4602284e48d9b134c26f46c9892a10a2362c47f1ed11b0e02091788d830f5c33646bf82d6048a302d16b22bd021638091810109180e30286030cd90ac60668043056245e235ec39f0b8a0b0235cc0e7028d1ad68e386e88d670bb485346b186520e32353c19f020d1a9624484228d2f0cfc38b873707911a4e2b081e28d23122425f468f85da179215bc0a7077d0ad615b82b50cd91a3601084128d170eec8af4689803a093a343c1070d0b0204135461f87d610a230ec2950e290af6244842885730af433582b88c031d2c25345ed819645e2001c07f00060a2a02ad19900a9176e1f5841281830a74163806b095a000c06043f1876a0f2a1f7c3f107de18ca29fc71f0e2914de05c8031054212b2296c523031109560a88254807b010401e44d18392456a060c2c7018112b603391848107019c041449d8c76479a240c1c51c1111e6035915688eb06fc90e446d80ce498a233c2cf23810166026805880ab013402a4057809a015a0c3c069030d0a2e035828a831301a40c4407f80ce01fa09ac04f026904be027812e88bb01b422e44618f321b6a22fc7990e45116e3cc86d888b31e643b544578f4a1c1a12cc79104b111363c8875487d31e4436643bb8f4248d21dcc7a10e890ed639e873a86cb1cf439743558e7a1c721a4c73d0db909ce3b28272862b1e143bb43038f0a1db214ac7a905290c063d4877085df1ccc3ab42e38e661d32156c7330e850a463bd829085531dec3af42a78ef61bb212bc7a304ad0a5e3c7861c852b1e2430e42938eb214b2148c74f09a109ce39f83e8801b1a5c006426b8d1e003212cc68b0019095e343800c84ab0394027917284a7190c32f420580e60a420d6c047069102460378090835301d4233419580e60a5a0c9c0730525063e0398294811f01bc047418d80e2063a0c5c071032505fe225800882f3190c879417187e642ba0b7c0051bc505b60028dde82cf00146ed4137800a373a099c0051ba104b60028ddc820b00146f3403d835e00f206bc2ed23bd0306180828a8147059c8aa409f854a1c6c3c28708812f0e5c15d40958cf60236322865e8117460c37f4085838e01441ab915c80b700e4064910e807b01bc065808a804b2c8c371400b8a6a2bf2004d16f000f0024003912d000a002c6ef8eaf1d4238b413a827b24d2013c7408e7106ae081c12986fb0ec61ae40129159228237f40cb802b80ce02e4150803100fd00960038009001600146ef82751d0209ec73882071d5e49a48968e2d009e0d5c12986f30f421c2c315861f06d63a840be81050cca19841f08e5d01860f1c5d582fd050a0a643bc8e90801705f4082912d00e21994315861f0cc601b4015827504f60dac005802522b205e48a082c3032e06a43bc8351018200f402d91ab010a0f140f9853f00da072c046912908f2120422c854b1d0e0d5c55f408d8c4e198c2cd80c7017237cc6ff8e031be20d5c0448ac10b1637ea042c61f0cc2197c1c3405b8182198c33282c3001618ac30f836b00da39f47098df71cda3a349018033053e081c1298abf0df611543b186b9010900f60058e251c52388c6f58e072356081c05c802f00fe464c35a4025a25a002c0be802504d639fc72c8e9d1cde06fc061910b040e0b24036817d020a03740748e15006644e412a845700b50096330866507c244b4315861f06d601b40be810508c2116422d912d001649a401e8071032a037407480251ca639447058357040e00cc129805b801a1a4c37d402580e206540749141032e072c934912d0016009406183c7014644a435e82990f421de437381e10296383414d8e10804b002c73e8e131cda480c1039147004900f68968e211c52388c0e080c3078e44a414c829b0ef2389a015c0051bba376c01e82cb005500f603691410352065c8ac912d000a376c6e791b71b963734165804f039600bc01e807f0d661e8c35f816d0146378424090971bc900f60028299053a1de46ec402ba25a00146ed86891b9e374c0e583c723b2373406f814b000a44b46e7804f00da45040cb81e10dd61bb43c8877b0da61b0c09780a309ce11e4240854f1bc9009606f814b025900261388007225a0014315861f06d60024015817d020a44b41ed827d08c200146eb8ddf1b9e0d5c0124009800a002401540298c52022426f4009800e09f4004402588aa02545e1400b809e0144712400982fa04148968071000a375c6ef8dd31b9e0b540e08357001237a42dc8dd905b6016a004c06d00a20014170818b1bc2095c23d80a30d821e4437b8259040a082c14b8dd8800f0014003800904ea3742004c007000a002c0038275007a0e2c0128009000e47b404b802904da)) (q (ReplayFast.packedGroup 6 0x6047b881290e66203a401c79f0cb11f0618787c08f8714ac29288a88f831f041cb806f00e60afc15c85c704421f0c42b88fd120a18ec196857506f220fc8fa871b0e2a0c0c14a85910fbb132446e47c384420e041bc87dd0f861e543b4871723ea20f45a6883a8fbb184c31d882110a247d42d7858f0fa30c0c38d47c38cae16bc2da87cf11ea226c83b86e7883a23221d7c19f070601ec0378073108a200c31d87c110ea0ebc3ca86570b5e0c3c435823f05710ebe0cf8803070601ec42283af0fc21c5c37347c1872e01bc0398317184d1b9e1c083790f86208c29cc32702020d02227c017001e0e041bc8122875f0e2c227886704420ebc07d834f10460c9c1a183550f3e42341c087c2875f0e5c1abc06f00e206e20cfc38300f61b6c0cf835710890e2e1cc806f00e2372a1abc63b00ea005c007807307020de43e18823064e0d5c09187e102020d0438a875110ca1ccc43185050252132c2768f751ef2147c6ee435790460c9c3e1806f00e20e6443681f310ce42343ca871718860d020cfc38300f61b6c037807300e20e041bc819f073221b41ed83d303e60d5c1d7838b17550ebe427852110990e2e1c08379073221b41ed83d303e60d5c1c583b300de01cc81382a11ea50e2e1c08379073221b41ed83d303e60d5c1e280ab00ea01bc03980190716402c6708fa91e8e403480481c7075e09a402780b9201e16a480885ef0dce14e21c5c38b0f820d548fa852710611f063cf908d0a4e1f1a1c5c26d073221b40f983d31b8622ba1abc06f050a1f041c58dd506ad1f061428dd106af215441e87d111da47d487c908c833f0de41c086db00de01c45b083db07a61f740cf828506ae1f046e887d904da375c03e88bc8f83005c007812300de06041c588591e560a747cc4357850a21520cfc3d307b6005c007812300de01cc0cf88210f820404794807d1095067e00b800f024601bc0398071175606040cf88591e520a841ab48598f960404419435790b23e547c7835704da3e425d5cf391f3e3f5c7ec835705423f4c1368fcc8fbb01bc03980710fbe1f741968bab1bbe0e4c79c8fd70e560a8419091f4975701d403987e907661fac142851b20552d861c083790db62d845d58ddf850a1faa5d5c7b7002e003c091807317563e247ba81531f2d2eae3db807317563e8c0a78fee9757052c0ac8fb096c3005c1c0800f06f2048c36d806f00e22eac1428b611bba377c7978f3302961f425b0c38106f2005c007812317560a145b04ddf853a0a7c0d18fc704ee3f0a6eec06f00e23c9c14e829f1f0209dc7be4ddb876641fa6eccf65053e40626ebcf2f1e6e0d5c79e419f80de01cc7a8819f1f25375614f829b1eb5374e3ca871723e937460378071053e0a6c79d4dcf9e920a748094dcd8aea163a5d5c073175637340cd819f1f1137365d5806f00e63ca40cc8f4096c32d843f54dcb83e606da6e1c07500e6213c46988f311d933868058fa906ae401a621c0fb0371216642c8c4307a63dda621cf711e4a066c7b948599eea0e2c7b847f78c821e3203dc87700f621643fb818111d123ce142845520563ebc1ab902090b30e6443681f30f6b23cc29088e8876315d414284550b8101ee037807100f61fdc1cc87b5089e207c1d8806f00e601c43ec8907050a3ce41508fd68fb301bc03980711e6a3f3414e8fce8f6b0de4420885904420ecc6e1444f873201bc039807105720ec61ed81b680f701ec1d8819700de005c007807300e20e041bc87d9024621040808f271efa0a7c7bf43b1832e01bc00b800f00e601c41c0827706f21f64091884102023c9c7c0829d1efd01ee42c832d103e33841d783b10702207c037807318861f6440f81970f6a0f1403a806f00ca005c007807104ee08ec09188410202241c4618f271f0a3e0403d844f225133860378073071e1cac190830f057208848fa83791081310e18782b88f530e6c3d44c278b8a0afa5e3c3150e592eae037807300e23ce47e281a31efd21261d983a710912d860c088e0969b15d42d7858e8f5308ec16047a78f4e1ea236dc017028e1b6c3994b238c762c8a3d3c7a71f16067c7a14b39a1a21eb23d4c7a91f912c8e1ad86590d421e7a36dc0170db525f631d832d068214fc1ad490380de01c40f681b691b321f4291887a916b18ec19683a521c521b60378071036d214e23087ac9087102c366481b8a4a21923d4cf8303463cf23d3c19903363caa3d2c19f1e890876309861709d5086e10d821d0c650a3603582c705191e8e8d4839f221d1e863d090590aba3fea3d0c5590ac23ff23ccc5b30b5e349a3cbc7a70f25164e2d785930f23420432b478f8aea16423c4c5f70f0f1a743cd46af8e1a41d2177c2ef0d5d1b163628f6d09063d9a362c47b0d891e161f584de830f07140728186806b00d408340f581ea442a3bdc04f23c11de62c087778c9618ca045c2c705fa022c876448f81de051a1f9c48f07e51dc619087388edb0a142e6902e8a7b14f42eb86708ed70ecc881418b81d2062a3b2c5cd0ce51d8e26f87618c5a16621f9c3f308491d7e31184de8eb319e433647578b8618423aac65f0c42166a3a7c355067d1d360e8856c8e971d2c45a4391874e0e42151c06700d60a8a3a5c52311b11d1e340831d0c111d1626984e28e87102c272473f8cfe19b239ec67f096a15c239dc327075a) (q (ReplayFast.packedGroup 6 0x8848a54f69822a1d0a7b3cb050a462bca7adcc030a462faa1fcc3f90b313d4611485af1bd318dc6f44d2b87da06a268fcd2b0b5e16d468f4d2b9b7e16cc695469785ee08a434b4f49846641ca6f4c6fd21061e5430c8de89e8f3d1c29385211a893d1e6c785231a9d3ad608a84e495173ad45454f438b9618227a0cf431e813d162938cf29e8714a475a4f419a9e14ac5454f3d89fa141c6804f3b8a4e14846a04f378202075c7254b839732148c5c14d539e6e148c2908d529e6f364c2938d489e6b366c2908dac971f14ec2998d7c96f32de42918b8e9e670c9c87e4f2f981e3cae2908c049e533ca4653852319813ca6290852719493c9e6a585231b153c9686f8cfc9e2341cc26f4f0b8a0235d2764ca090a562e0a1a1c32108b20d0c76485909e0f0fec3c84f05a102195276cc04908253b5e07d90d69dab15fc119859a9da7170c4254ecf952a14ac6ad4ecd8c9218ca3e8c7d10f1d3b2e12f8583043d3b261fd8ec781f6138a547cec714da149c5474ec78a5614a46a940d38186034a762c3ad1d8a157c2a983cb1bba43aa762c3ad20ea398c3c985571d8741e48754ebd9d7a149c2948a649d833afc520cca70a56290275fc5270a5228ea75ecd4b0a562a1a500cebd16f214ac5004ebd8a4e14a44fd4a0396f614ac5014e4f8b86393a74cc5c31d311a6e34d86569d67170c7594ebb875a1a5a3c8c79110c5121e24391b89d730c9c5f54eb58a422a02759ce4f03511c8e193878b0e453ac625a860a9d5f14d43384ead8b963a823e8c7d106893aae8fb86109bbf377c72b4ea7a3fe1842752c2291cfb39f483a4725864e1c9432c44a9863e12a2751c04301213a86178860a9d3f07dc2b64e9d84523a6e193833e9d3319e43034e97844237e274ac4b50c0d3a4e021910e9d230c4c15d4487890e15a2747c3131cfd392e1d68e4a9d1b0aec15f8611047a3a2e067910e9d0f016c1614493890e124c3064e85890e11a2741c4b51cb53a06189861087e30fc43d84e7f847e0aea73ec3270e4939ee0b48341064e2eda721c3971c8539e60c08a549beb37d432c4e758b5e16cc5b84e738b5e16cc52d4e718a0e142c4c84e6f8212008a736c1d71cc539ae2d785b11a591bee31b86fa9cd3141c2808d789ccf0e943574e6583ba398e1d686ae9cbf19ec33644d989b2008a72ed1bd0cb1396e33f85689cb30c4c1614e578c7e0eb4339421984321ac272ac3a70dfa43543584e5382d2394687c86fc9c9f0fe488f4e3b9c761eb2726d0db0ce5131606c84c49c971c6486b477f8efe17d2693c5cd1a4d37d66fa87949c931dc41e64e478f2e1962722c3a718d1170623087750b81390e18782c29c83388c6954e3f8b9a44526fecdfd20e91ebe18a87af0ce538f6125859e9c77114437e4e39847e168271bca5d0b5e296a71ac637210538ce11f82c28dff1bfc2df4e2f80c205ea709c44304fd375664786728ed70b9c2f246b58c7e1daa256c0b70d6902e605c84ac84ab02f412a474187c61d026e7cdd51b9d030605c80c08d4f038435346ad80a2384a23cc67f0d590b4616884788f470eb4875446d819e1e8a05ac0b508d9206e1cd881a914f148429388a69c5b1c1c4344e2b8826137a383c06900d61c1a714c6670ad121461d188509c4f03ec1a24e258c46197a3d2c0cf011d06660cc87a51f9536f62d885b51b79388e2e68d249a5316c42d78d289c4313cc8844e1f8b06008a702c637222619c210ac3eb0d49081610a82048c0b03dc8854255838a054430282548bc70e7c33f8e048bc3178405785e29c3b0b2c06385f3213d386e0fe886b03f5386687b86708ef71bd48994705837e030c3bd428da1da1c1414641998346066479f4e1781f6139270ac2f70799015602a86ea9c2701ac10582568d4f00bc3534e118c4613823c3c62d09c51b063c385f487bb0f7436046998d3212aa707c28520e1383631c86589c17453c003409984160262704c2cf237d381e3cb86fc9c0b17143364e038702048a700c63b1bff450c86b417f853e3c120b6c17f02d937f63ca8dfb8e2e435a6fcc57b0b3537de16a926a9beb1c5c1a24df382a23dea6f8c6370ce137be0ba87329bdb485422e4deb874e44026f4c717067d379e2e185989bcb171c3364697864e1a5a30ec61d067d0bfe1b482fe9bc70e8c1b54de1875a43ac6efc3c91bbb0ed43d84dd7838a071c8714dcb8c5a18c410f4dc394e613f45434207840e467a01cc0390192018a670c015003600843a4d07309c51d0623d846b08ba100c3a08748988742c42124bab8152029c2f4460f87da11a209ac1c501ca04d2305c60b0cce183a5b0c411008e167a5a6c70d0cb524161cf88fda1ca06da476c141002e02c2464c4d30c9a18ca435c68321710af615e844890cf139426a841290c715d42c648598c9a13e242ac4010b661632428c66b0cce47a2427c5bb227619c2426c6370ca91b0e33581b70d8606d2425c57b0b3120fe19a810f06a120f6011907309c2043408481fa880f101c207802290770eb41e54823808a02423c0c4590f0120862ba858f0e9f1d3c3b7481b80de01cc2e3824905811f8611d82b88fb7206c3f047c1894217d236dc7c3089f1fa429187e4875f41e4339419f8b8619b203dc6db070601ec0cf83af0f821ff4409844f0716148440b444f90260de43fc83810f7201c43ed844f0202) (ReplayFast.packedGroup 6 0x47a62e1842523a6470c8f191e7881245fa8f1c5c30822404a8e9c3990d021d1c8e4861103e612cc8cf83e0884b170c21282771bf11f363e685070a161f123e6c7cd0a1a2262212c5c3084a474a8f0c3d5000d474e13b85a0884b474c16d8409084a104420480ad20ce47842048411015a45fa8f0c57f0466477e12e821ea3bb18b426f51db9186475e29188e8a3a709dc8e948918f8e1f2e282850d11211f1e3e385230f95474e18e85c30b3618b486e8386a3a30e640f981baa39714bc2b6494b874e252a8e4c3990d02464430881ef019e23f28c5c4112315470e1ab81151f8d47062bf82370b35461e2ef81949b27029c1014b8f971e461c6c951b9a372001a001c00323f1403608a81ed03661814270410b873a06ec0db810b201939361d38e4d23e90a1e143810682cf47540b351bf85360f22670c40919c1409e8138c6b0a463152813c5210a4e314a80ac29b0d6140360388022a01719a40dd4f4b9e96405414e900c9ea72eac3054dcf9b9e409c7a982a1201546f63348608956b0eb41d38ab4a3770e9c1c742db85b6064a8dbd15b084546d68c88bab0c1146ce1d1907e841f083c0c740ef81de04fa8d7c1a90afa0fb42cf4df3a34a3e346f98ee0a35b037c09751ab862e0b0a8d2cefd1de2055c7d24efd8296053477e51a188d2001a38cc719067d1476394878b0a3a0e3a8cfc2ed0bd1409624a842488eb400c791903b1f8211d4812519d8c7e1cea8ccc3a707951c1607287048a7f3a6c29f873a8927124c8dc51918c224644304516f850a45ba8c4c64b20ce18ca8bdd17b2311465e1d38bac9f930fac8c74fc59f923f128cac0f30c65464e2cd862f0afa15fc1a8810b0045463e19983350045462e1ce84092315419e19b918e8cdf41a4823866f20cd464624684bea31f0ce4011518d8cfe1cfc30490d9000d41f631b907c9c3318dc70c518b823e46128c4cc3d07662f4a8c3c5351ae5461641f83510666008a8c1c64d09b60ce4319517fa0e6008c08684e097630e9c1d68bb0a2ef395c8bb8672a2fb0e9c1c650b9a17226dc29d89aaa2f70eb48bbc3a7177d45d622f87aca2e703ac0768632980318dc60051718152080a8b7d1f5074e08628b4c329064e2ed28b1cdd30df945861d3907e9c7738ec6f8515f83da1cf28aed15d15c61434495515d8a02141449345918c7616428adc6490b594566247817aa2af148c67b4985979e26140948cbaa2a72b842918ae4a29f2da42918b6490ab15d442a514d8b5e2e928a5c53b1f152e565cb852317012dfe5bf8523172945260dd9147819e1b524d3c9c10a46269a1e0c0a7078135966d285231ac944fe0f68570a27b0fac2134ba9975216c45b9513b8aea16ea6f1c63d1bc51dfe29d877ea27314bc3d15137845237a2897c63b0f2144ae1d683c8a19717343c4884c8eff132c86545158ed21dfa14bc2290c7e3a7485d832706aa145414b5125a35215c2600c63d0c7e3002891cddd0ce50fc61d683f11cad448632184c6a23f02a42a7511d938614146ba511b89fa142c4d650d18a42434288cc52717d1445e2d98b52a22b18b426a8f76a22719243198e1f8b02387a6f1c75120f2132c29d84ed0cea04946f151098b5e38ec7c54e478c6e391a37dc2cb018e44a230ec32f0df61eb22c8c2290c3a13241148327067e1c6c18188dd0b211d3e3a7878ea17f42fc271510389fa142c4d450f9846209040114d5b8a46356a808c5af20210a36163828c8be3031c2f882cd224d1c8e31d8722a1030c7c25c860a9bbf19548408dcc8efb14fc1a043af875e1df2154c3ad0b9a377a05dc0bb0552151287bc5231a651876193861ca1eb14ec69950ed875a300a874c53b0f450d0e264834288c30c9c3208460a1cb05f40da4689808e1a22871c5d9224d43462938af0a17f0fec2c850bd8a6614d46b8400b8a66002a85dc7a321b63a6a04fc229013d42e6299853513513e062998f808f5f1ebc858c5750b7942be7ba878a90430c9c1148820a15743a4853c7710681428e2938ceea14313e484fc4950a951536054854ca0fb41f432c492d83be24b284ec0d904054256121859c849b17347bc411b823609341a850938bda423e02281b8a10b173472b45f785ee17da841c40f0b39034e0e180d28e03082412c870121d941662bd859ca05f170c6fc502b8b8616822f6c1b50bda06e2810c5cd0be9406601f827e8eef15ec3bb5013848a1682808c2f70d35027e04f833ea0130c9c31d8358a00f028c84d455da0c2400c2ae9066892312443074ffd89fa2d9a7fdc10d09c52cbe31d8639165d3fce2938b809fb3047c272476189be199c3b0493d927a25042828b869f9f09dc1f0493d8a1613f449e4b799f9e2de27e9c5b516dd38162e68e049f9f149c2908b769f9b270427f8d729f93142c27e850713153f1e052820310d93f167e285050a1a33ea7e2c98f0a0226aa7d8cfb1208215847fb4fb18ab615647f94faf9fea40fc2ae90449f5308846e54fa38a4e32c27cfc52713313e66293852117d13e5e122859c9f2b148c6c84f93936e148c4ce4f91820e0a1c0f14f8f8c6e43f27c5c5cd1be1393e72784688d831b044264f898a4e34c27c2c1ef07c13e0e32582630af616b27bac4c90c363dd27c0c53519653dfe2e187589efb14ec6f84f798f121bf27bbc5ad092e108a338c53b0ce13dd687a84e29edb)))) (q (q (ReplayFast.packedGroup 6 0xbc1c081e90dd60fa4353818d247a3b8a017c551078a02dc0f0802f034e055c02a81e883c30744341857115de0e0403b91d1034e48fc7708027078a490491e818d1ef63dc40ae81bd03c149060df815103c13b8691e8ee11dba054c2208912a47f1ccc2158214a47b1ccc27084d7028148de2f285ac86d30da417e4147828e3bec0a88fa0831b06342704e038826007c7015235842e37da1ebc3d7246904ce8a08132a46b180c06d84c09f63110410a46bf81ce1afa0a3c15d02a63b8a079c0f3028d2bd60088af49f5f0cb41c74f49956605a45684e6f815a153a70bc59524712be6104829b01150b5616782d48347037c0d14af5803e104a0f3c021003e2bd20d1c1bf0296068c017828703cd2bd619d83ee95e728542918a10818316e40604aef83a21a0c1c08abb811215c2405ca530a662942404c67b0ae11a4e06286928ef73ec47d7473b81a2080a0ecc1d903be077448b41d992f6076451e47258b861d1a267c04f00a20d7216ac6ad0ef5025e2e28096843b1cec57d821d15f216bc57a8af70af60b542ce8221099d0b5639d8afb043a2be42d7923515e908767a4873b15f639bc5778639246e2aac10e8ae10b662bd457b85c30af640bc110872515761efc415421d8e762bec7378aef247e24a410e8ad520ee1e7c1da82d515e6202417883cd03a21cf2404c2d515e612d410e873b15f62b547a4860b0b9641f41d38aca85ff02fc17f8058899f1cec57d8e6f15de48dc5558f490c72385c6fa42d58a422bc210ed23715561cec57d821d1e9239bc57782d515ea170c2d082211c1a1e5438b923c85ab48fc49482d506e62aea16ad2371556490411582250b1239bc5778129246e2aac193873b15f63d2431c880b101241dc59187930e3e0d7416a91330dea1c8c26684cf04ad490691b8aab1e921cec73e8afaa47f3d2491b8aab1cde2bbc39d8afb043a38343ca871706ea2aec1938e17068148f68fa8aca843b2bdc91e8abb15e248dc555873b15f63d247378aef099643c429d87230f261d4410e523d880a1034406864b04c6419c5788f491cde2bbc39d8afb1bc61e4c7064f499cde2bbc39d8afb09fa2bcc28289290a022b84406923d15f216bc57a8af70af6102c3a1859d09be045c7a4523d80c219fc25a873d246215a40fa849501620c2c30f4e6f8e762bec91e8ae10b6616d457a8af715f23b4c2e1902f1daa091491f880d0a1a24a42048e6f0e6548fe91e923715561cec57d8ae10b6a2be42d98af515ee18dc81782210efa37d291ec41d15ed48e6025824e8e771cec577809515e648dc555838506ee0e0c4948abb15aa0c9c1d690ab0efb03ec399473ba46e2aac91c8af30cf6197c31186350c8e138455d80fb064e0e141c1892915aa04a43be873aa47348dc555837715760c9c1c2838312522b5409483ad244148de91b837f15f548de57b836f246e2bd42d9923915c1187627e861ca477142c357523995760df44949239083a2bba91cc63b0a0a41dc3c987510efe2bc291bc2430af616748178af9246b16d42058ae0a467170c20585a0a46312d4224485390a619d23adc545031245b43ad4781894210042fa87810b1948be63b83b3181d11ae2e68791227611ac2fa522d8af6102c2ce46fb88fa073c37d5091863a1a0481786110c12168424685e917560bac13f8381007e424223bca630a4629ea04fc329050a1d3c23b809e844f089c8fa522b818e11f489451b38b9a46cc1f082f11ef114fe31f853e967318fc59c90eaa45313d4279821aa44f1b540dd4fab82a23eaa912c63921fd488e20585c71095488631e8b39065d37ee6fd87aaa43f048c399521da1b605a290dcddd233148663288386a3370ca41c745558aaa17d20f0c0bd03c2466c02b5217800204ba90ac14b0795484e1948294a4231c5c1948f750529483e19683a506b148362e28681062e1822905d10f058548262058de68f0f171c3c3859ea40f170c902c40b1095480e10d8194a3f7052c8fd411b873a046a8ffc5c71c7147062e391c09baf431c00344d1837a375a155c06909a1083e155820ea3f706fc8d64e499c9205a28fcc03b00c547de2cc8ed5080d47ce1cd866ca3e3170c2cd470d8e1a195a8f7c10121f947a61708e88a14f429c8cc4ea79d4e181a7cbc339066e15ec20b84071f2e419a3cbc79710993f5629990ea9bef3bec7ef8fd51bee3e828e9c5c3084a0e74121859b0c5e1c228dac13d204a13e2727c6690c21382e136836a86170c2c2ef860a81f3188c31280f8884b170c76a8425073e08fc1898e8f0b42166c16180730afa01148bf48418af620ae32582631eed1efe2be84090b311b6614286b0884b170c76a842523c61b647698df9081208848da867f0c1218442e585dd0bbe46a4727900d2392382c8e980fb036215b4297917f108238643df83450e2a41e46f847bf8f7e143441548419082207c43b888722de241a8e9c5c31da6102433f86110e661a92705c73f1c1623f28e4c39903e623f28dac5c30db23b4c20491e3084a3b548e4917f014a470c33491908db3478c21285c31daa1b6433f86090c2212cc8da85990c5a15f427185e9021a02ac01151b58db210942e1867f0c2212cc30491e31daa10242f480ab22fd1b6621285c31daa1b6433491b48db3170c21291d3238646d433091e320e647a42d0859909c618bc310810d0db1) (ReplayFast.packedGroup 6 0xc8c10e86cd05ee228c3ecc505206d06c60d886bd8d7a22bc29088a88d7b148c29388d2836307441b880a50e4e07ec3ec82f10d7a06c446c8833879a1ce422888ea8d7b01c4052872703f6003c40c88490fb2205c35e85ed01f60bc40e888311c8a148c43d8e4910c120c6419852310611af603780730d79205e0078019102d1f66052872703f6212440c800f00321f641278c27873e309a3ecc727109220640e88e3d01f601cc03782b900ea28b47228523116620c411487d89c8b21f44198dcf10c938f6039806f0572029439381fb1092006c00780710bda19ac23c841309c9246e31884e09093206400b800f109207cc091807b063a170c33f80ad0156006c23c86090bd215ec399882a91d71f1c39988eb0a4641dc45148eba0ee231a424c5c3014a07ec33f881906e219440568425096a481c7534819814a20640fd881d873a047c1ab481986da01ea3dac371103a16bc40c405980b21e8a1b8ce3d06e21ed240bc313049d0dc671e88eb102e38f41b88383015a006c21190df215a21163348fc686e30e14056801b102e108c3218e3d002e134c850816b06e204fa40bc38306fe190c71e8017001e094c33386691c8a470c1c2812309c21d0c272862d0b5a09c405583bf00de01cc00c82bf102e48e448d83771092211442e4e45815a02ac0bc85e49c7b02b400d91db012a44842144e0386261822613c06f00e6309a422c3a7075a21126e7c329214d31ae0ad91a4902f205c290881295df170c8484a2d843a148c409491b80de01cc6e748f381560f0a475c8eb0a42236a3ecc7d90a363d2a3c0c0ab015a17a23b3c19b03c51d6600d800f08251c9e1b9807a8e2302b405585e502f217a2387c6690cd63a02386c021003e0cea30bc4c90c2e42fa04dc2630626171413f837500720b0c15c86690c22182406a809b230d1bbe2e2875888c3132c22a84610eea16ea374c5b30c721b2e78288628d7f1afc635852914551afe292852114591ade5a18c5f1cfa2eba355c5c7082238f234ac2c1019a443a346c39b04760aea29bc5b10f0114461d39123233103fe19580ff068112468a68ba0889b18ec8a18e9a87db186419f43e983e615b21eec7670b190f5e31d870c842b085430343cf8bbe18221b4c64b06d50bf6194828507250b9e2ba86570f2a1e4c3c883fb24210b16009868c85672674295891a855f08fc153c5c70b35085624c91e8841f170c30341e984fe01841c341e58cd606da0f0c3690e1d06b62998df08347148c52f40df81be06fc7c8417fa3420fb4003416b89a61ccc26f80490d7d04ee269813a828f18dc3c841378e6604ce02484de81bb0ecc196838c8183126434740b9836611b40da409d986e0ecc5e6407f85ce065203bd071074a1b2a02ccddd107500c62b480d90ad900be7228cbc80573cb47c3819b1f1900060e88683078a154457781a7005e15b40b580010e4e01dc08f83990cda124404e80dd00620f44015812e806302dc577802f02d600040d38077023e07443938683073219b42b68491013a0374018857109160f142a883e107ae180c215840b00b2172414c807f0d6e0a9c0f281c1037e3bb202cc15100b102760e8868307323f3c0e886830ae215b42458049016e0f142a883d104da04bc09b82990b8a0abc09981e5013a06fc34780c1004e02e2060cee91dde030477a4133855e0a6409780b70dd2471c099807f058e0b240138f02826f165c91c802108261cf42e441338dde1a5409780b723f901de05b8aef005e05ac00081d10e4e052434185710092069c1e2855102660a64435813701ba0acc1a78077025e048c00b80e9096e051c16281bd05fa07941538710826f02dc018807f0d6e0a9c0f281bd0316051a099c137000205ac34181d10ada15c4577817f15de07440b58001026e1c9c205873d0b920f7202cc3c502ba0f4402c8fb70d5607040994137800205ac0d38aef078a15440978137035a0744577802f02d6000439381490092069c341834f0246007491c837304da102c2cb8a0f149a068c4f1866d041e28941e78a5111e629620d6c1d115de00bc0b580010d0615c42b6848b09ba069c1e281e1025e154421583eb216e07443938149005606b406e412f825e05740a88fb2825f04bc77541ad869e06b41088e170c650786215817f83a21c9c24583d6826f00ac06ec0dd02ba3eaa015c0b7005614dc35b809d02670a9c0f2412f82a63c2206ecf0102a63b9a03bc049069e165c70140558a4627a2000c001016e069c1e2855103d2009c02a4001834e00041c583810f6d000634181d1005e15b42b881e1042a139c84c83eb091642dc1f483c50aa2069c05b81e90dd2471c375844d230205ac26e8aef00ee47640c68ee10a22000406e810901d604cc0df812e826704dc319857b1de616cc48e400183a201dc0c6821507d6122c85b8049016e008c09981bf000104ce1f580490046085424590b7026e48a41088ee707ae05fa000c4e7025e0004072807f026648a41088ef9053e3bda770cef11df606fc353c0e5025d0fa60d381e103a201dc1c08913073223f20f0c1d10d0611042b841a38d060744231857082d70744017807701ce01240b581a3027d05fe018802b02fe01fa0d1d12d031a0db4091418d873206da017caef03a20e040f0802f02b248f46f9402f816e2bbc0d3807723a207842a883c50346)) (q (ReplayFast.packedGroup 6 0xe3435391451c113eae31786250c5618c410d91ed00fe16b2275c4cb0a7613aa7c2c3b3065d3abe1d990ea918f129446341178212045c0114767837a1d9a750c1df1d413aa631e8eae9d3f0e647c24e178d063a7a1f4c68307d121861cd88608427084c70b4097862e025a1eac5c51f5504de269813681b3125c863868f000d035e06c80d700560f548ea8ea88be30e748c9447f88fe17c27d9c66511f91dfe31e877e9dfb440c7e6414f829e3bf27d5c39723553a3e2e38e8e9f2333e429a8d069f1b11043484f87808e43ba3b3c0b70ecd1a9e0e286a69ef705dc3e3424f808e008c12784091e213dce33d85689ee304740868e1e9ebb0fac8984f5982321cca750d19912e23a827aac5cb1f053d362e290889e970e9478148cd8252233279cc1291f793cb608b840d09c53c16132821e9e070cb43fb4f018c7a0e9c7308ddd0ce903ce07986b909c13be620284de8f131e2432b4ef781f64392239c4730f3d3bd609d8eef8e66134c76684de9ddb075c83b8e7f92e246626e3c5c7072e0c3c73f4dc59b8e17346e241c1838607043cb4eeb80fe0ae228ac5cd0a2a218a1d7c3af0be9085610a86109dd301ac8e74ecd8ad2401c2b6470d8af63b321fbc70d07ed249e1bf8aa915920ddc55c80fb070a249c774838315a53ba61d2832706821c5438f87f715c602548558ae685ab082c16a4ee789a61ccc26f8ee38092176a770d0e106b1163e196878a87db08a43b4871707da163a75fc04f009a058a72cc3a721e2391c3cf85571cb13a8628590f09cb30ed48cc4e498452374e6e990f09c8b141c8784e3d874e0cba0d9c605036537461868681109517fe4c68523131117f62ff85fd0cd91a4e0ac86929b7b19e47014dbb8d0619ec1c34d2987ee108a065c0a703f5023e065808e9a3b17348584c33988a077c6154041836e01040da42d1808e010c0dc4085841602141684c27814a080226cc0ed09b12f1e2de8bc707192f16389824911252d361cd824923092ade0208e8a956b2ec45e247998f3236f455a85b31b752ad66de8dc6945b16bc83f46c38b8a1b0a507c4a30be925862e2823d1cb125361d281d707ad252e26984d5105523d68fb8ed50e26101c80948eb9d36436c72b48e58d02171418b861091b716742d0862f0cd60d4246cc57b2105235e0eb8b4c91a70e7c0da48cd8cb6058434f879c918f128469f48b794f614ac69f449b893615aa00ac01f002a048a14fc29f1ec23d3414d8f58916714cc6bd48afa17a3642451c5210a4a11da04cc2cf0131226e19391ee9127171c2cf488b8812137a440d0f71ad11c261ce87088517030c893418986b613a4875402581ba47ac1458025031121fe1d9832d10fb04a42828b2290f30a1406e4871a1e20eb43cf907d076a172c75083c890cb188c8864861848e04841a8485d8b8e08fc6fc43bb88fa073c1dd45ab818616aa3ecc7d9075a0ecc4b0484b87320f8214fc84b20520a7c80b484b85420a7480747999a3a1e646948d2e90930fac211483387d6008a2d5c2cd234d16962d285ab0c6503c60789194813301ac04c481985da0f0a398c7312335061e09a9201030d205e2b085591fd5201e2928d408d1b1714189868c900b20145e583b3186920161d683a7176d027604e83ad074e2ee23f1cab5156e0ecc56347b397920ecc619415b82aa056c0ae8f728de310a430f83f587ea137a032c9b90a46267a001c06505a616e424187b30005020604086f08fb3252c4a647cf83220f2a3e5c3a7075a2ed23e3c0d523f11f161d69196895b066c25647b597ce14ac50943f183ae0fc23d4cb6b02d231123b1cbd50a56283a373cebf192d06c62698ecc80e311042cc402b805601bc03886db022a06c2239c3b51cc106c60d881b283cb0794402444f801e00641278817184d06c60f686bc805706c4015810a884b41d486a907083cb1f8c440887d10f6079442e437180de01cc2e287a883cb0a1403a806f00e601c403e8f551e7211540c088708333090c817410b80de006c00780190f8620c4085844e805706c401581990e7a1af20ccc02b067a06c41b886510036005c007819901f6048c0f28891084a148c4329225118d1096430922511450d5e459852311ad079626984df084a104a0ccc06f00e206cc36d402b867a06c41b888130b6a0d5c3ec806f00e20794227819900550796037807103ca11cc4458523112511ce2058762805701bc00b800f00e2048c015844e86af0dc440985b50b5e0cf40d883570f9e226c47a85050dcd0d5e05680a500de005c007807106ae048c0f2886d0cd21af43e385710a0a1304205884b0d9a23321abc7430e661f2c3e241b1903220c40d881d106e2029439381fb08e603ec1ab839f102616bc2da87b5106621fc3a188788f6b03ec3da8743100d20ce17b88329027239429188be88e706c423987d98fb2148c1b888e50b5e235a3ecc371117e16bc459447383621c9c0e880ab014a01cc03887d908e6148c43d88bf116e15ec1578323043a0bdc70a87370a361c5c7eb8dd1068911ce1b880ab014a01bc43e88e5115216d444988db0af60abc191881305ee11cc238840b1eb91f663e380a50e4e06c41b880ab00ea212443e88e50b6a224c46d857b08160abc3668323145a231c17b87d890931f1c052872703620dc405580750a4621ec45f85b5111622dc2bd82af0816) (q (ReplayFast.packedGroup 6 0x195c0e887930ada41e42978dea85c7139c00180b7010a086c31d83a5065a19a4171850d05da37ac297856d03a2466445a87370e720c1e394845f1f9a0d62176c32d0f561eb4394845f06b23f341ad42e389ce000c05b808504360b641cf839b13f214945b442dfa3821d5c3718eea85b30e94196897d06821c5438b871f163e1cdc80483cb02a63f3210dc0850cd200c404a80b7073619ac14c877d05b21ccc26986cd1d9a14bc1d691011c0e01643d581d10e2e15c410d85b50b5e0b7c4218e7b16910b7e86b8b4084370eb429791010f620ed43d6845f0f561c5c6f082f11c0e00ac273821b0dae182437b85df16950b665a88e4b21ae074438a856d20f244e210dcb4f1bf61e8a042c0b7073600c41cf8095010a0b64297821b0efa401c16eca210a4a303216cc6690ada07443be8dcf04372cc429289f283eb074402c403183ea00c409b86cd10ba3d720fac6cd213200c20e5c1531db900c63878030838f19a42449104837b05d42b8403186ea00c20c5c3cb12e21bf20b5c05b057101361d38dcf07961cd483c91011d9100c601880b700060e7c1cd83770c9a19a426981370e661b3407d812301ce13e429783a7009a401c09a81691b9e1c5438b81d103ae05740a990790e6e15c455086771cc202242f78ef2826b27042928922809b0134097c90d0a4a24fa026c3a7009a281c504850d1c0e27e42d7884301d710745d0404d874e075c2928b9924364402018c377073e1f6c1ba8397006219a409785710a5e19341cf839b0cca134c09b87330d9a05ac07d801507f603ac0449067088242643bb804d04c6405c1d1915104fe088409891011c0e1eac68f87690e2e1e3c1a28b48826331d42928a36825f04bc0fa8397056e0e7c326839b09a604dc399816b002a419c80b8a310a4a31ba097c39f072e0dd40fd4031873e0e5c3348375006103ae46483eb20cd02de1cb839f016b02d451f8523147502d6292852b194902ce64a85b3198502865258525199501363108733026e134c70f80e709f2151c2d183068007013400186691bde15c2042cbb30a4a282a013c0270d9d020e117823d0045009e1d38026800701341cf839b072e0a640b586cd08c619a477a85630e6604dc2a881770005009e1d98a0c80071b8c33280830212134c27384f521320fac01385a7222601cc01590032066416c7b79069033606f405b8002804f04240a4835f010a045c10b821b004d021600c807306760d84013c0271e623d8c7ab80851e9d009e0e380a11de23e9401384ac81431a9c8c086eb0ece3fd47f780851fd9020e371818b0212134c0a48fa11f963cfc0df80b709ea42641f5808306be028400c833b06c237da050c1490cca48d408b408389a619947f3802b222501361cf839b072e19a414c812f026e1ccc3668123002a007400b80e701d201347d080830dc6095479f81a71f95020e02786cd026e15a42b88fe50a8e032c41e86e5077e3a2405980d11e7e3f7c7ed8efb0596072c01380830c1e3f8a026c397073e0a641cd87330262032c33481370246039c12a85690a8e1b941df81c7003a005400b883d01a23a2403480eb0d9a134c2a8866b042a028416f860f0099028605984e70dbe112c0e3806901423dac7988edb1ede3d7c7b186c5009e10f470e40a1826a028416c82dd08de02d435d82e3094e12ac21e85d520d10b7681f82cb2071013681b8f1b20ba415c026847e826b071c16e847b0269071e0e381c51f6d04d67de8f1d20c60714241813485bf19942d385e685bb01a409a8f1d1de23c24791846f009e17cc34c413580d2013401391a7010646047de903f207204d41d6912884ab425c84d41318e6604dc09186cd0cca19a42b6857109ea42648b9857b1eb9020e237847b010504be1cf839b072e04bc4fa89f70262025450441318cd242da018c03103f615b2097c39f072e386c297812f07460ef40988e4706ee28da098ce1b0a5e04c47eb87330cd20e7c1cb8665073604bc15b81fb0ae20efc17482ed05be02ac1de864d06a63394335801509a6137c09b906701121b8c09186330572039c2ca844106ee182423a8a5d030f2a542d88aa0826319a41cf83970cca0e6c09782b703f615c41df82df077a339426984df026e1ccc1fd86e301f6048c15c9183148e08842ca87d1148504be1cf8e1b228214bc3348397073624442a88f8f0ae2134c26f81370e66022407d8123002e039c075812f02d21c541aa871720f22c7c3cf873721e204c404a8a4a82630e9c3d18fcf23323c3412a8fb6825f139c511812f1fea3f2c0c38fa4825f04bc78681511f6d04be1e383ad025e282c098864d05ba0daa7c7c39f1c360e5c1cd81370e6603ec09190c501d6134c0e8866909ea02347c78a23146e398c505901714613e3e1948dcf1f1e292a70dc6690cca0e7c33580311c3615b20c3c3ad030d426e269909b09bd244648780951222248c85bce7f1fae429e0e891caa14337ac6478fcea107420c1cf8a8ea123149c546c52b1519408e8118467205939d61d28fae975339d45d443078cd219ac18350838cd20232814c1dd23310c1e1838608a02f19942d2836a9cff39fc8785013a3d6323c87546d7864e0eb48ce8de1079643241a091fb01860b248d186d6a01f336c7508c8486bf0d7c1de5007a43a37aa7ebc3a71c8d3f3e1d3919a9ce739cc5494fcd9f5e) (ReplayFast.packedGroup 6 0x967038faf0c761d9428c8b691ea200920c5c6fd0f2a1ca45f18b2b03163d44729919b03a22ae407d817d11a5034e37e87930e3e0ec4626885f175a2d046158a2d0c7637a48048e0707ae1a6c2e980d281470de47c78d2101460ecc3cc832d0c76380c12a8e370b5e339404c839506be016428888b504a214bc2e5812509d219dc681439583ae0df44ca42559c06183a051cf8f1c0634842c983b30c1e028c52d86fd0f2a1ca47da8fae81471e5c31d89e30d060e54196863b0dfa381c3ca87930a5e1ca483c871f0ada15a47d781890146095428c8cf8872b0e542728d1f14951e5e31d86550f2e1e543948faf0a322cc452845939f1e380c6908a550b26296c64f837d1ec5164e1d8859302321bf470387950e523ebc28c8a51192a25344c645938762164a4f1ce070aa60bb4405459389c2139431883fb0c761bf42c987950f3e08843948a39076a0d447d783d714160e6c0ce89e294ab0df452a4fb794b63ed60c08d0e9f1f380c3b14d21987e2eb431d8c471a423132425c68303e6212a73cc6fd0f2641e431d87651895348608f891b09ca347e1108f8e9933119c804409987660cb431b862520ea399c3ca87930f3e1ad40e187290e3e0ed424280dd06b23984061809888e711546908c990c4a41d42f784728f8b1eac3b245c19cf2342222acd1f17b9062e5f2818b17810ec63e28bc10f8a0ecc6154343850a15d41d884550eea0d0c2e04fad8a5633a27b5cb311ed53e96573852115c916462ba85909f432f942828bd69f1f0fec2c94e71a0e61382691cd231ce2344a7b5ca510a4629327b1cd2f132a25345f14f61899614642764f5f944a14a46224a55988e348c64c8a55132225345ee4f57848e14ac2948cec848f294c2938a4c846b0e6c2718a2309ae13541238235004530fe512852b187d066e17b819a86230c141884f4f814e0bac79fc06304fd33d62958cf49e6333dc2958a5c947328e42958c909e3702a40fd4f0d89c2135c784d10b03713a2627084e509ae13548858e889df746a4885818c96e72dcc49c850516cd3bd669189910a0a33f2775ccf70a463442770c5231a153b76687852319e93b6e1fd8f750e4533be2828ce8987730ec6774ec997b6149c5ea483d907a311274acc910a4e325a708c11f09c2246c27284d51c213a2648884129a3333d42938d189cd73ff45b54e4589fa3c9227ac4f51a29387667b85271a352d965b5852716c92ba66238d231a4232645ee8ae916d9386e12f8f769c23012c2094dbd9b7a313a4a5c62d1295380e40e8dfb823e37de2ca84e08173403486e811503da13942b880450c0a02e22fcd0a31a250c6e18d85f89b9333b46e0c5231a0d2ba61d2863b065243ec24e869b07ae03ec0be82f703a2234c5744dbd988e16bc6264d1f97c616bc5f24ce5993e16bc6504c6f8b8a36f261dc5231a112cc6295852519d513d62938cf089cf139c27a41418cfe3a52078c0f102812a2634190d2919b14144664a8781f613242704a2394460d4251bc11f146d246e08f891b0e11292e48d83508b2f165c3364a3b9c22131a51bc709144718c42714a218b8e4222506c23b0e11282e1d291bf20e1282659290d69383171c2058e3892e317148f949118092423a486cdc5209520f62938c3e81ef03dc2f6476188161d8432f453f825214fa2dcd04b207a16e481647dba2e613747c3477d94f614ec5384777a3da0aea3b3cd1f1b8239ac6e44561a00a158483247579472060464a47058fd617343f8419b9fe23d840cd8fdc8dcb171423c46d7876630ea1e3cfa71f760f1c7da46cf822e138a362c6670ae116f632b87950ee61e2414d85bc8d7f149c29584768d77143428089b28d5312ec30646a7990a37ac66d4699a12229ac2948d508cef42948ad4625a0ea41ec72b45598c4a15647ff404f809e01447d645598ab21572312c55b0ab9183e677852b14a9139e2738fc51a3613fc4cb45a38cce44fa2cac63109aa135c87c870889eb3f144da8d050a1235f2256c6250c5e16b2255c6690cd6380a253c22123e911ee2918a8488eb137c272872f08df135c09142df8cd219ac16f435f9dc20f2a16fc31305be1822171c525172d0b7e1cf86690cd608fc16f8e3880070134001908284370e943548e74809b000c1cb839f009a3b0205bc4d309be0b8c09d404d84360134194877d016e18dc87d40b78efa086c026835f016e14a40b48715163e1c1c38b873720f20a6400185b508de194c8038dcf1f9e0e9c73086730386076c0c086b1058e1214467912688df1df410d804d0c6e43fa05bc21b0efa01341af8003073e11bc05b8e5288df086c3be804d02d20d543cf8e4506bf0e7c1af80858a5202121afc003073e0d7c1b0ca890a4a36321afc41d14a60bb62928d0685c70fac81242d989a61ccc3c281168437000c1cf839b140107d61d3818a816f16cc543885d15110216290852714c101c62938a66809b0e7c35f80038efa000a018c52f03e9000e04280b704360e94196800300620254273839f0736013476483410e2a1c5c83c871f163e1cdc8388faf0e0e18fc6e791770f464674730848505a6054c382404d810a02dc10d866900060254273839f073619ac16c835f05c60bb40e8804d116a14bc0928569214a12d420e807109210bb631d83a5065a139c2b6852f1bd6013459c815305d90d7e31d83a507ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141437589bf0b96132c7be87ab12e616ae38b832923ea16243c54259882e098c01587570c72192c2d78e0d0f2a1e4c38b81d51bc631ca0ead0ff150e1dc2081c1d51c1a1e7c1da879320f21e5438b863921fe47d46f583a71cc21dc408180fd044a150433985ab099a09623b8d1f50b12484a3aec38923411d5e31890670e3b103438e46eb84c6192c01585ad0dcf18b47b884e08d871b0c6bd850513911b0e28584fd13651ad67f98b9e8cef149c69d439589d60e5433b86a7883e1a8e09b84130d9913ae32884eb1b2919de20e83948c2f043c011460f8a4a36622fcca7d0a4629922f7ca430bab149466145d3923a170629289b88b2747d43b88e6089d7148c861439586e60e546c1837513a241dc3c98d9920f214ec353439586e60dd40328395196e18e428290770f2613ac661439586ea01941ca85458a0a14b66b585231a690e5631b90f1072a1e4c6328c6d09d71d442754395874e0e52274c5271ab1127629390c289373e1c2714481824a0da2239c527133d11562938d34876314846ca4395a1e21e7c1da907d0bde0f22183c5cb20f90bb668985b51b550aae297849a84ab0c9c7b6424f9e8a345a123c7dd0529082e2e68a0e83c70e8c42541dd9dae1cca0d0c0251e6200940d08e1c838b088438441a1849e01ea0c8c5c51cee422203dc0251c3a00940d08f30804b2cc4012807b032207145128247065a0ecc31d868103ba14bc33a8b390f561eb4394845f06b247ac06e848101ca382437a916d0a5a29320eece17122621fc7778a4e838b01ec3b1419180f600941d8876303c606447af86e7041607140ee82ec838b0cb431d83cb00b222d4155835f0e6e13a475081c484170cb431d8a53072a3a8430e855b0cea2ce43d583070f5906468788e4703221e543cf8729076a3ebc4058181192a40a468341e38ec60ec41058c3f147219fc2a8863b03c60aac0e8856d0a5e19d422a87aa83c70cb42a8863b072a07442b6852f0cea378459c87ab0f5a030c24081530e52117c0f180dd06b209543754395865a18ec02c8511116a0d7c29785cb024a13a41288a570cee293a105c67f21e2391c3ca852f0e520e547d7820b0ead0e561ca8c2a88ab1ca40ce8fae86f719fc2b642ab865a18ec1e580590a2222d410d835f0e6e1214274848103021ca42a280dd0eba09568e68e08838b1ca47e64191985628947328c4480f706441cc802500f609540e2847305560dec08a8e8886f7142c290898c855718dc6228d13065a0ecc1bd8b6b07020aac22a87210f561ccc68a83590ce63dc412885cb22b50dee08f837b0e661152239cbdb20da142c86f894e838b43c43c990791d9220f41d984730b263f5424e83b321e21e543948b691ba63a943588221038a2b9224ec3b321e21e4c83c8fd5065a1c7c31b835904a241f43ca85cb0ed218dc68685750b1e12746854593865a43c43c9871f0c6e0ecc1ac825120fa172c3ca87691a2e15d42c78d15093a0aac5b5449d823e185c11084ad0e1111ce1d990f10f2641e46898fd51a1111564c7887f19f509560c8824f8732009403d868103e602e41f4857109763844744810d0f8e0c7442586b30dee1d1c90682e90d8609fc302824f058a137a0e2c281012d06461d881c508aa06840c88c970c3a324c86f89770a161ad42998c9483230cb431d847304aa127486f90dd0992164c73585c10322381a2e0cf910a6614ec67d4593a1ba20742ca449d89ce1ccc07d811f093a263c49c90070ab6373a24ecea116d625f40a98dce84ab0cb40cb90751cfe0954591879503a2052c75087170e521ea48dd839d023e4392239cd131d4218747928990834306840124455804a0ec40e28c2b08aa311430e8c4121be258c619923a88ab30ac31d867f0172258c22a85051882134c87387330d9a2d0407d8ecd064e0d0429786a30e29115633f8e470a5e0e563a68e62859f157c02c42ab8e2e1ca474e91f501ba2b9c11082810b8a0e7c7484255865a41d435a86251cfe2c8c3ca879f090a1ca41da80dd237639841638254841719fc35a90a71cfd07161d88025175a2f040d08bdb1d4218744a790df17ad068633f80b90317380c1c340d3850a1eba051c129244100960128d1122ae00960698025014638dc2d78cf48147034c307402581a6028c61f818b0ec60ecc37e87950e523ebc7db83b30dfa1e543948faf0e2e0cb4012852503420d045b4418b97ba2db41d985c10939034e0698dbd08aa062c0e285af1a321a0c05c899510fe3b9c68141c58bf21a0c05c899110fe3b9c67e418b81a636f422a80a3031633942d78ba9065a0ecc31b8387022a437c2708d031a1e132429d819190a6162485d418b81a636f43cc802b014611cc0c58d231c8a344a0c5c387022a437c0f684e101721394311862d09aa402c0228f7704be45fa069c1970146034c0c58191038a3b74012c3b3065a18ec37e8ddb1c0e1e543c985d50e5241e438f80dd23d60d6c1ac81c901ca082c01241c597c607141d18b2b1ea22ae4187884b1d91071683f85cd17c106461cc8bdd16da0ecc24e8e5302fa03ec0da81f30bf1062e6238c4d175a2d047a88ac91cf20c3c1d1884b1079034e0cb80a307622ba437e87950f261c5c39490790e3e034c0c5863b065a3ebc1c6835b06b20b3c0e280e50416376c7038485004a2dc464f83d70d36064412ac0c30555) (ReplayFast.packedGroup 6 0x108a130c6811da640bc025857b0b8600ac21087bf09a646240bf830d079e184406a8166824b28142958b7c82072914017c52b19550016002837302060dd41a1836f024a262c0178cd70d6635fc4e6850504c11ace33f83130b8a0e7c30886c72319098658b8ba11902057e878879f076a1e5439483a71ba64054730412586ea040c1b98343131600bc33f802b0c9a134c39986cd01f6043477384b50ad21cf4202852f0a8e074438587570eba3e1c25482610c1609fc86c85cb00a60dac092845b0c6e37c428887ad02be25b222dcca90a46330a1a1c103000a07c6548852b1aa9040e4c5802f0cfe0dcc002892f06de283c0f8863702060a2425a85690e7a14bc0e8834308b61acc2828b8b16023614114916f18cd1ace70c8ead1cb9116e4a2893113aa08a48b7896e8687283c31b898319722d7c1718c3682071d2c2d9889d193633fc4c98b6f020631220f8c02f131624bc507836f0cfe0dcc002802b0c9a134c09b87330d9a03ec0868ee7051212d42b4873d080a14bc2a381d103e21d5c3ae917f1f0e12a412e860b04fe172c359805306d6049431b8df106861eb40afc45b02bd283e33f80b8925f16cc4c58373000a00bc1ba872f0bd300ac39e8f1b095212d439e860b019617a2397ca570a5633c203ec91d133e01f4497461f896a19fc39791050c3d027e6d78b9d162231e46a68229013d278e2d98da888e7142c23949918a4e315a4c5c005131635342918d8c93170dd4002898b131b142c29389a09317262c0028e590a4e31624c5c373000a149c655497f8a4e34da038c52900e125f666784fd197125ce0089178916b26e429089c2868725bc4a28931137626844ea832904520d0a450d0990d99010602091790319227e79e8d16879f1a04015830d079e02c244bc0450375217e03c821e909f41f481383a71e51202e3358e4e8f5341cc8c44779881a112401d84e48e9b19ac8de45818c5a160430b84e08def19fc01586f7016249e430546178242185a375c5830c5a160430ec11709c1120631685811c5604ce09984e082c31d341e54005800a05843534259811209fa0ecc04b2031058620e80058ca20dcc0ec825906ea0dbc0b08481000a14045b94481a22e2d72002c02f06e609640ec836f0c3a18dc002867f0dd61204259860b05e215bc0e88e5c8dd7172c83e83a70dcb2d042d98b488c3b14bc70c85cb092a120212cc33d03b209641ba894b09c2137c00a8ed884b300ac4a584e109be3dc412c44f1931616cc4d6448184c6192c88884ad1a510a2618986e483b300bc20d8373000a06b625a867f0a9e15a20b2c70b0e7905865b385b317110016002816106ea0dbc5ad826316ae24f40b24161800a05840d6836f170d06b6002837502c206b41b78a00835b0dbc49e82890dd50586002837502c206b41b7852913f906b61b7893d035900161318375000a07647e2848102ca32dc2d98c92890333342d98c9683b300141ba81d912f632d42858529147a1bac2e58f811c310766002837502c225fc28290770f26290420b82630c9600ac3ab8de31981058613184fd02c900161ba81611f8a07640028d750b6633ea002d0f10f3a1a7c31b84550b66262c0ef8529000a293a0eccfc504c605940ec85b3131e225444b8103188907667e2894b09c203ec9128c7682cb43c43c9875120f218dc30e8ea90a6a0e8c2784005929600ac27080fb1ee243f40b2882b064a00143bc416186ea05840ec848111011e5e538852b1a65120632885211df907661ba81610ca613f428289c3138e15d415986eb12d6172c85c89b72142146c427416186ea00bc32582630c6e43c43cf83b502c20e8c83e83c90b960bc484085ad0c1618b47c6844504fe08847638df482c343c43ce869f0c6e098c3d4879703b229c44d5810123de075c0b08325090107660ec8e7f0a5228a23cbd0f10f261d4483c86370f2e0acc40582898b960a22405c63720f21d443cb82630c9612b41b48de3024a13bc30d91ef14f50a26878879320f241f47be82888f531ea40d68c630dd60e9c18341ada1e21e4c83c86eb0b9641f40d683a718c11ea6131864b21e21e4c3a890790c6e105c01587970dd61d5c2e58de3051241f23cbc2631d5214d4278c5cb095a0da409284f0872b141c2d98f0a805f0e5401785af0ca2430428ec5231b3d0bfe2028022805f00bc0eac41f083a1a8a017c02f072a07541b7914c83ab0e542d7802f0c6e361c1ba89d70a0a32240ea8e0c85c7141483b81d58f2a1e4c38b81d4805f0bfc01783950b5e0dbc17142ff86e600bc1ca85af05fe14946b842ff872a16bc017837505fe141428e47718a7637aa17fc3950b5e00bc1ba82ff0a4a332217fc02f072a16bc31b85b31c1a1e743cf869f076a147408081d705fd147629289be85ff37d472e83cb02ca08ac11482cb05fd09661f5882a805f0dcc1ca85af04b229e41b78375171a1dc437585cb0b5e35c44d986370b5e32f4634802f06521444726867302b216243d5851d200d1dc62d7836f171a18dc32c87950f261c5c0ea8c6884b30e542d7837504b2248483b87950f261c5c3b8836f140d1dc62d789210a0a18e40ea8a3484b3098c32583950b5e1944015836f04b22ea44a384170a0a41dc3c987571bc62e5a12cc3950b5e16cc32882591142227c64f89951b7a040e28281031cfd096631c85af04b2)) (q (ReplayFast.packedGroup 6 0x177447283d5019e12fa059c0b3205e0c7c27882430b861efc76980050ca2474c33f85c114ca17741de849a89e30c7c0598ed30822170c3df86510056474c002819909e21adc280850d1daa41cc30e89990a56245a35bd02f0b8619fc769865123a6088400284f114ca172c4038e7d0d6e2b6e4fd852313fd1ade328907d076614ac35b4807800a2bcc3cbc0050e4b14ac2928be889e3170c76987bf205e00ac2bd86490e661c9421087db0bbe0f0c0bf431f81660c7c28385010ca213c48e980050b821e5a0e6c5290399170601583bd1da615ec81785c30f7e192421091a10fb61cca278c0b30ca2474c1c0831f0567143428382b2863f02cc8178243205e088432891d3063d07362958bea8167201c0e68a0f0166140428686a709e102ce00285b30b82201c0e686af141e00ac56d811f21ce165427180b3073a047c31d86590f3e0ed44c0c6250b9644ac73182f103a2452430540b38c7619643c98751130232dc3bf80b295b7170440381cd141e2abe00292188d5f2fb42918c04839b201c2e08aaf0b66001440281cd12da18ec32c87950e5229543578b2294ab2b6c66c8879186925b65e58c0f12ae3a845db41cd955e0df40e6432f95b633646668cb7186a0cbc6478878839b00142d988050ca2295431d86590f2641e4591832f039a0e1a357c6af0132077c4b64b23999a026463b4ae59cda267a403c5b30bf216cc36cc52b100d17061bc85c10a02143436c8aaf141e3b9c2784aaf8a0e14342d9839521be270a36cc5c10a1a16cc36c852b0702247236cc381133d17062d986d90c7619643ca87290b822b945574ae98a462e42572cb7f10f22d22560c31d0c7619643c9871f10960e8c80482511cfa3ccc11080fb04fe13dc8e845c18b821b6431d83991e6603ec7444a87932231da36cc5c10b660014560831d150e212c1d18637166a306c32c87950e521b645db4a87800a16cc79745c18b662a1c50183810bf218ec44d85c0950f16cc0028a19943214ac5f64963988a2eb484689628b4719ac0f691490b4529ee38a871f219129c605791b694cb3ec43034a4d875a18945268e4694b70a142124a4d8bb241d43cf83b50c4a1214731912b03860a2a167c553059d1d9e0028651004a16d43b38c1d1636321437cd0750dcb435443c4207818602ea0e6c5b30292001487887950f261c5c38f8381100a41f47238a55039a293437241cd9cfa40241938e7b040e2c8c37c81cd216646b252acbb717962cd40af8ac0949b02645ae4a419c3e16b2516cb5b0a4e2d52512ce8704fd281616f8e8e8087010c02381ba932715ec1f58f76931710442048983a0ce2324269830d0e252106293852119d616d46a347c7843a149c2918b048aff136c18644999fa62e92016c24309310016002802d04c3102c0ec40f181e234da0ecc02b0f8d03c62918d6c81b334dc2958a74805b00b40ec80f10b6a0014130840910820362130c02d03b203c42da857f01b333fc71185051c32018629d8d0a805b076401680050056098420580d900c225bc48f874309be043425d84d50dc125be29589a084c3076407885b5000a0984204884119e216d47704261800a03c42da802b0afe09844c9457f9296137a0ecc0f10b6a00b4002802b03b2210c3668411081233c4833896f22fe15fc76a8663119125be2958a56925f34ec2918d7091eb34ec2958a7891b705f417e489d8a56357a445c40b0f8f137c25d84d509ae1b82030c40b00c20af61fa82bc84c3098412282331e2103c6078802d0f5314746af426180561674316857d04c103c601680050af6076406c894b111620aa06ccf8304c603640158f9706ea03c2385c683210d0766015857b04c63e0c20e841f01b210848c183750dc207642f246e1848a08cc01141d985c241640ec8f4e8d1f00ac6fc8ed5048a008a261d0730c39059e00391e102cd03c62bd864b0b5a106c07844bba3ba167224cc02b0b3a236c2be857f0c2d0da605380af09850c7e500816d9ba6409a078c64b0d1e03c41b4402d800a170c016816d08f212d40a0802b0cfe3aac18f867f07a30f44753431f863e106c058416d805a19fc00285c302da3a0400285c3005a05bc0b6865123a612ec887831305be38ca1b0c617169905b6002802d0cfe170c0b6860706c20f4624c856886c319fc2e186071d4e170c0b7802b1daa41cc1b987bf0bba0f420b7c01108220d840b7416d800a00b432891d30966170c1b787bf06e6478c0158ed520e60f440b684e08d9f14942958d4282db19fc2598e850056045c3e3849b233e18241d0816d0e7d126e8d083a10e7d0f46015857b0eba46221b0c7bf0056166431686270c42126a016c02d000a00ac2e188f5003e481c20586cd06c10d0e371834286c340ac13d82bc86871b840668f5284cf192c2ef82670b590c3632691b4805b00b4002865123a601c60388360856f3a4c15f426f861a0f82132c68107460f447a1907c84c315fc367416f805616842cd84110e2500b6328800523a6170c015864b1da640bc2bd804b04c200b47e287bf1eee0994137816f0f5100b6025857b0c9600ac3df8f7720ce09940119073022e4504016420181520802130c00504c23b4c817804b0af6170c015842106ea1efc2698469231219840bf82b72322018c0b642619da640bc025857b0c96170c01582610f7e3ddc13287a92116) (q (ReplayFast.packedGroup 6 0x1642f741f98452164485d8cac83a73af42c88d4e837b12d472d8e2109c1049618e802b096a1cf4185860b03f2074a059c0b304ca04943288799037a090c0158394837b06f40598265024a19443cc824300560e542da820d04cb0494132865123a63842132c1bd01660494266802b04ca13a42e182430be247c4317811a89d3049405984cd1c220992266c00509330e6c2e2868d04760c4c83782c304fe0df401c42658b660494059800503e2170c266837904ca14ac50d8a9713da291452d8a30868718e431d8bfa84cb35742788bee824b02cc0928ee119e106f6059872e824b02cc01585b3037a12645d091e30b861efc76a917f024906f62da80b3037a1ea2106c0b3113a2a620dec5b30166194410681bd0b8a474c1898343141e1acc4e6884b0a1a09921a1c5b30ca2474c1a141bd841a19448e9820d09d2283c2d980b3000a30644e6850d037a16cc50789cd0a1a00145608c1889d3083401584e90b861efc0b78ed522fd14f629185271b1913c657b8cab14b63162274c5b301660d0e1d889e28473171418982df1c7208fc1a182c2841b02cc10685c3047213360b787bf0056143476a90730c3a0ade4b7891e847302cc106823901660adc53383218a4629fa15bc02b0b8605bc76a90730f7e1874059863b113625ba11cc0051436089e2958bee841b02cc2d981f083b30adc15d41bd8b6602cc58b8db91902296c66b40df850a0c9c83883a500ee1cac39482f50642117c39b8169044e0d6c1e5855f01bd02ce059885d0379074e2ee80b0816702cc00286510342074c0ec82430999076600282390ca2076405981a103a613a4106838689d308e4328800503a6437c1c342ed97aa148c5ec41d981660764176423986f208e2266c02b2316416211cc239000a07640e9868307d2434c24584c101b612fe05385c085db21046e442398166001432881d3107a08e4127863b05da0e0427386590dca3e92176cb65064e093c86f873301f60d0438a8355163e1e7c4b1887922a508e60e980b3000a19440d08ec9165613c44a781f315722f841cc86510c6e2eb43488fa109d1076e08f8ce11236138426b823883b319440de91d303a702cc7b541bd8166001407e41778e66005435140fd8ca20092059c5b30b6a02cc07e81770a02143442e8299000a18dc6df8c1d11f623e46c189d10e66437c1be82ed01f639cc5d18cdb075a435c7258d990e2a1c5c0e981db20f21cdc72b853d21c60f220bbc0fd10ba03f40bb80b30b6a16cc0028c1d097e336c3078a93073e06f44e881d91b0641d43c9871f1e96321225fc005183a18dc18782ed06f22e8c193889b1526212c1d18ee710fa360a111ccaf0a463322106c57b0056088c86e87bf1bf205bc311917f041a3dda229c45314d6148c54144538a5614946a342738a5639b44d24257995e14ac52441d98e66439c07d8dfd174506f601590df0dd607b486e811503761354368845281fb09cc0bb80b30b6a16cc002865101fa140428684cd037a13c40c541bd816616cc2da817701fa140428684cd11ea095c0ec8409082215ec01584bf0212045c347825f0cce456c21086df098206f2266cd8313a2437c3078e7281fb001413985b5016616cc1ae84cd0ca205dc07e838709e3088c86e87bf09ae1a3a266c57b0056090c0168df9082210243359185231e126e30b831f84be087c03c8a71032503f605980050b6616d4139835d01fa00142d985b5016609cc1ae857b0c6e0df40ec8411081212fc07d86590f2a0c7c38b849a897f13843998452893737f47a48b7f16c6296c5a744538056188c1dbce1b20e50d766df8c1d1636321452d8cda85db0e044e84273897e05dc34180b30b6a09cc05c86910d7509ce05985b5097e14341c08257934a14ac4904223822a168c27240fd8b6a001418f863705da0c9c6fe8e7d0936196407d803304421fbc54e89ef0fda29ac49087930f3a1ccc82c822301fa1c7c53c83fb0fee04a41db835d22661bd412b8579099a114c13944bf86f202cc0bb84bf0b6616d43b380050bbe13c2348c1f30d061ccc09b90d3021a3bea2efc5df16fe2acc37c8b4e8bbf07cc1cc8dfd1cfa03ec11081bb20b2033636a80a7019a17061e1884a89e316d40598177097e0e640f980050c6e30945628b3b177a13a687f865901f61e540da872911b512fe1bc80b30b6a00141c0831f05da37f407d8733093629e4490887f1469126e31d852b1136269218fcbf30a56287a176cb810a56281a0bbc17710ba02cc2da831f0a0214342838d7b05da27221cad18b00590c7e05985b5000a18dc4208b13182a36cc63e82850cb2435406e43078a4e2fca176cd5121be2a320bbc0b30b6a16cc27482ec816702cc0bb867f0b8a00ac18986090c2217742ef86f2832325c43469255000d05de059885d016605dc11d80b302ee0e6c2e283130d1a0df416191ed007209fa0bbc0b303220c4c00285b3005620140bb8395063e08bc11e907309be0c1c7d8860a863f0014402830706261714255860b0586033c34841778166064418985c50ca200140268177045e0e1c015841f022e1cca0bbc2bb23da09fc1c381770e650646059831f11ca1a040c8849b1e9a18a4234cfb109bd064600280b3241a0c7c2ee8681083e11a424d8f4d0322001a24dc0b3241a177c4728317072e1714117823d032a3a2c15f431fa41a) (ReplayFast.packedGroup 6 0x36ac6d8859116260c3c1938db307f61034202874f044245fc12f8e12872b00ac05981d9023e0e742ca84e3081a10148c2823122fd0c1e1838c1485c7076400980b3000a18dc7018239072a257411e8b3b183a10745ff82e317790e560598013047219441ca841d0a3a430a1cac013072a269429189be872b001432881d91c060e1c00980b3000a07647018239028a18dc0158683073207cc1f490d3072a14146c48d871b062e34373859116060c3c1f080c1096e0ba40f543958cb21e4c38f8751125e0c2e1f4852f0d0604a471884ed210e186c2e487f7061e2142175c62f06660cd42039094805b102c01642cf943e2a744f78a491c1e28d20e9c1d315310986059826103b216bc15cc6d90bf109a612288d8847b0014610423984c202ca0fec52114c507a65748b7a83b3004c22941d38b5e07c20a0cdab09fa360a092c3271779037e83982ce809b137c23784e4806312342f24013816600ac01880130736013408f8235081a101411d9184809b0014018812503a6004e0598031024a00ac32880050b8a0c4c00988e50e1e182c0fe823d045e0cbc5d581d8802702cc0188289024a171425c84b10026483434086c7009a421c8cf8006809b0e041cb80de802700c418981250b8a02cc00286510056004c1cf81ef079e07f2009c0b300620c4c09285c5000a194401582390282004c11e822f20e607a4332804d06161384866864f22e507a60188651000a02cc2e2812506260504009822f0972076603f81d8802707f40f4906f05d60ae4134801308d9050601880b3024a12e418985c5000a1944015874d03fa050411e839483d716b47d8875e82df103402384e4824b00c418985c5024a1c3c305816f03d608ec34681bd1f56283402d41eb806202cc092870f0626171447280050ca200ac0f5823d045e0e5683982cf070d0cbe197917e861741cc1678123004610143a442cf872a1382092c0310b8a02cc25c82cf024a0c2a167c39b059d0f3e117907309c20434041832f880a3c42185c005006202cc328802b061608f41179073065d0e5677c8116865f1074234430b862617140f581e90b5212aa167c5c5062608ec22281bc843b18ec60c41fd83d241bc15d41ef873e021c4b041d3862617141cd81d30d1907ae3bb81e883a741bc11d8a24837b1ddc13f416f8626171416182bf045e461a0a0c013045e482a06fc02b037a4832018c0b30282037c018409f8056027a06fc5c300564824205816f0c5a3fec389409f848617c2018c141016600c425a915f0cfe434c7018aae806305040028031016619440e981eb013e07f41c3839d023e0e5204fc1ef032e18dc0a48eb521be045486e821d013e037c1ce826f8c0a424a06fc32f059e2a1c5bc8f4701be2c3a04fd0dd21be00ac4be8595059e027a10ec00508ea13f42908bf483d7074c0a08031000a00ac1cc805f03d60e5413780fb023e08740028473079e2e6a10ec21d1262142c588421d931a36bc2c88b9c83a70504018821d099a43c43ca87290616074a10ec03109d20de487887950e52074e0e98b17190221e46dc41d3800a074c10e85271621074e87887950e521c5c0e98ea510f22d2a274c00508ea0de4293821d165a2ebc7248bec899b001423a8bcd1cb22ee223ac005182107be002809c828302cc01881ef0cfe12d423a85c30282125c753447588ea00c40f780b30e7a17a46f7861e88eb0de4059803103de19fc25a831d0c16172c2b4852f1be21eac3b4877908ea0fec0f886cf23621e3c54b41bda33e06f2137c00512b2142c60841fd975642020f7c03100e106f634081fd04dd00c60598031005606f4018802b1bf607bc01884cd000a02cc01586e70ca619441c3802b1d6a4374206862316f23ca4813907304be16b42e580791f523932266c0b3240e07bc018800500560e6402f81eb083a24f41ca80fb079f409c7a381690e361c5418a8b1f0f8e21e414282fd1f323cbc376851b18050e5627286d51e1907be01881ef0617047c0158df684cb1034202918e83df02cc90380310bd607bc002826506160e5451680991cb22cca1cac0050f8e374c87887950e5208a40af8a5512d90c2e87887950e521e4c31b90dd09922de47a38f29109e484c19485b722f90996543820d04ca28b47628b4684cb43c43c9871f0c6e0c9c75284cf159e20045268ac6841b2ed42938bae83df00140598381083a18dc32c87930ea21e549038b79204e43fc07d84e1099216ac79d8d751e5e362c3bf89c283d70e6475a811503d6489a0dec4b50379074e5bf82291cfa47d45dd41bd8616106c0b24125879e17743a3405f814e02a40f783c31ba100c6059802b006204940e984b50cfe396c39e837d037a0c2c3bc821503f63c6c37b866300be112426e8fc90b4d074e09280b300623b0400281cd06fa3b1423b8ec50a5626740eb8e630a0a107469941cd839a074a0fccc2d10f232b2092c379006302cc90380b3000a00c450084b50e7a396c09281d10a5e07e429589f300b227da0fccb2d00b22d520e9ca110a4e285a018c1d303f202cc0028af3041a17bc75e84b50e7a00c472d420d8166083425a873d1cb60744297826500b22782132c2290b2242ec523420d9516164410e852713d507e60598005024a3af435f821d1422164453441d3816614a4295821d0f2e074c25a873d1cb604940e8852f03f2)))) (q (q (ReplayFast.packedGroup 6 0xe1c1c98481183203f41a180130caa1e543b48c1f10aa2fba240c23b07260d0c00986550f2a1da40f8848110c60fec213448180260e6c41f81431f82361409489d4884f0fd4213446f8cfe1aa20edc81d03b511b633286630329062631e818888d307243ad41e18c76226a05fc0bf03c1111640d8bc48843282c6414407873e3a221fec3fd0aee16321e7c52313790f1e25085fa876f196c3ca87170ed215d476d8862872b27dc0ec8a068727009490c437187f605fa1aec9fb063f14945bb430b97022d540ec8b2c839b14340e6402586fa0092120c1d71075065616182c1060a06520bfcf4710c60c1a04cc44514d1009604c885d02fe3b9c328809910ba0dbc120830b10c208ec51b817f004a137c240831f0c4613541db42418132217411d891b07f6004c120431f880e0d5c3e184010fc90c2e318834709c505fe1bc809904760e6c0bf85c50d1a0dc418991ed028228920bfc09906de08ec31b817f146e0c2c039806f0fc20bc400983950f121f0c382430b813208ec0bf839b107e08d409083471c3e137c311907304be106c10f82738ed616b20bfc09910ba0dbc1fd817f07f6026442e839b0476004c0a082418c6e195c3ca876908d105fe40e840681330df41bc82410132090c6fc866b06de40bc2bd9095002620fc204841102fe0c2c00c8073014a02ac19182728617463c18f802282ff0264121902f06de05fa17cc409231d0b3e26e863284e720fc20484110286008c03780a511e6207414f81fb03ca1ff43dc83c7101d090604c857b0816425204cc36f06fa0de404c41d5879e137a0e6c50112f502660e68241002619440ea863704e6009416786550f2a1da43948099073a207408f859509c60fec849817d05f21abc365858d17762f3c30c91ba85f30fec00986370caa1e7c1da87950e5226048f58a550d9630e204cc2cf013207e650c82f90a5607e45e142f99426287450884010dd107e6295895117ce3bb45d74099802618dc16786550f2a1ca404c85ef03f214ac20086cb148d07e60fc8ad4834f1f8c013852b03f102660098637059e19543cf83b5077a0eb47318871013244ac3d28f65034e28bc4ef8a330542377a167c6370026143428089b112a624ac4b391e510f109ce701867f096a1cf42b48f1b0a9d0736139833d021618dc00982310cae246c3c981cd1d8241e41d68ec50f460f5c85c81d70ef9080e0d885830b01042e0528203021509ce009841d0ca2009413984d3067a3b4439984df0266043c08f81ff021611d2139c3bd083a134c3e6850d0e66137c09987d9021e3adc23a424186fa0dbc1bc8240833b06741c9424185f218dc00986510cae1e543b4830b0482068435d835d04e6207408f859509c60fec4318421184909ce31b80130cae1e5439482cf04e62f444ae8bbd074e235a210c49d191909ce1398256861710740bf42419c060c2a118c23104820d3c73843958fa622143f88857129a21d20a6c14d1f810be61b7837d08de0e5432881a1091a0de400986370caa1e7c1da82f90842004c31b86550f3e0ed424e8c3908da2b3a24ec0130caa1e4c3a887950e5202648f58cbb130a3d84663448d8a0214344b38953125626b44d8832d07660a142e68575178d11be7ac846e85f321343ca87730c6e38fc2e690cb100a1f8c85882f91bbe0bdc1428af888df0e540bf4421977611bc561417f89a61ccc09b84df021e10841bc83bd02fe11d405280ab00c60c8c1a3834f0b4a09fa23acfc9222511ce30b873288df2f3c17b8e6088db0bdc89543959c060de41ca446980260ae44318461888a2a042918a68888b14942958d448667004c1fd81cd1d7a18ec199439586fa0c2e1b7841d028a004c18584df09ca188c316863109ae13540908395014a02ac47981e50f8607ec19187df0fce1edc1e3c129078d0e5601190f907290c2e1fd830b080f004c1ab87c30fd644bc3ef430b881a10148c783cf0b0608c412f830b043d0f3e20684050c2e39c21d8ca5b1cea0e94733819d13ce3c0c485439584be087c03c85ac86671e447a0418d814e0f0c74f40e983e64744074818c81ef198c319917301ed0c2e16d8e1285ff04544694239a2ea1d920a0ca0d146e20fc199840d05fd004e11c8013028200142d786ae802708e40a085af00260c1e79d8f2685c7446c88e4261893a36a2059c3b11b51004e05980050026098408a90df01e707b40794013816608e40a085af00260b8c20e854500c9004e11c8141000a1944183839504c20e1c31d86590f261d4438f90790166001420e81450b5e004c1f4852f1f16273c1858d80872b16bc70182b8860f08e40a082e38b5e004c27541d98b9a18920a0c013000a0f3c183839508d207641e782e3002602cc015846d022a437c27290dd0dce1034264862320e61ad412f85ad0b9611bc0a08407088a13f42ba8d5108c23642237ce7d0e46162479d8daa88db194424e8db088d302cc1718f6903b10f3e171826121be02cc171800504c207b408a80f381e638ba171c013000a0b8c183823905c6004c0598395079e10743998db10922275c07d850b1bf90f3e1e78005072a48621e7c01305c60e5435a86c3080e11141e789c90a4e2692222cdb30a4e358a1e7c63b0cb21e4c09487510f2a1c5c1e78f7509dd101e33b8d7a879f004c1e785210a4e351a1e7c23905c6076400980b30056) (ReplayFast.packedGroup 6 0x2962097c63b0026195c3cf83b5083a11ca07fc025193a107466f40eb80ca009431d801309a6380c2708b7f01f637fa032c02f0a0a009431d80130ca232ec32b879f076a062c1208a76804b019401289510a462552032c065005e143401280ff01d6210c3b140ff80ca00bc012801301d61b341fd86370f222862075c5050f690196009802f004a14142868e0301d601944218733165603ec7298bac81d700bc7018013004a03ac39980fb0d9a0fec0a38b351ca62eda075c50500cb2f9c2918bf4804b03ac1d8806501d6009431d802f002619440ed80ff0cae1e543cd87170d3a04bc0d1873301f6474c86b8947124a24ec1e38938834717fc28089990a4626a2097c1db0e8603ec86b84f081ff076c31d8937064e03fc4bb84e9039903fe266874280cb03ac1d880eb005e380c0098065001a13c2075c63b005e004c28680eb01fe0f5c32b87950e2e04bc399884301f6435c7b588431c062d02097c02f004a141428680eb01fe004c31d86570f3e0ed43ca87170ca204bc57181a31f5a293a0d1ce0316ce474c86b8d0302b23852097c02f004a141407580ff002618ec32b879f076a1e5438b8743081603ec26f90d70c5a379c09781f10346075c2958e151a7507c657e852513cd04be70184ec81ff03ac017850d0a0a009431d801301fe210c56986570f2a1ca443c8c2a81ff18ec649874301f632cc32b87950e2e435c5ab8e030a4a28f2075c63b0026195c3ca876901d6380c24e802f01d6380c28282b681d718ec00986570f2a1c5c3b4802f0a1a03fc366873307f603ec43190d701d62db207fc02f0a0a13aa01acb5715ae208465b4025806a0d8401280ff0a56267c012863b002612e4196852512d103fe01281f10c76004c48e84b9065a243a012c02f0a1a00d4009812f07ae07f407f8025189107f631d8013025e195c3cf83b5048218ec009812f0cae1e543b4802f07ae14140f8849d145104be017850d006a07c409780ff147104be009863b03e200bc282812f0cae1e543b4852b03fa1b341fd8863195107f601785050c76004c65b84b9065a30ba097ca3d0962290a07fc2490816111201ac1f1005e07f4097400d8c76195c3ca871721ae113401987930e3e0c9c26787730aea1c0c3c88225006a1e2c07f852b0a4a0f94135800d05220ab42808402825f04bc31d80130cae1e543b4832721f603ec39984e507f6218c2e98743075214ac28dc9990a0226221d4c9170a02244a0fec02f0a1a14140f8863b0026194432b87950e2e07f41d488431ed50ea64e08b730a72293a0fec63b0026195c3ca87170ed207f4366873307f603ec43190d7140507f631d86570f2a1c5c0fe879107f6139407d90d7075100d601986570f2a1dcc2ba87030f2208943c580e307ca1a1401a44f1927e148c49d44ef92ca148c4b443d78c76195c3c9871f065a0e941ad815307ad13ae00984eb09db2dd42918b8489d718ec19384b90a5913a639984cd81f643ea25cc6570f2a15d43c887dd0f1512c678386cc89570eac345448d823a043438941dd8e2e0c9c857402f805e07c421041a79f323d6a085c5cd219638fc7c586fb0be900be0d38025005e077408580130c7619543cf83b508e72a5c12089d4805f00bc87381a683bb069c085802519bd069e009863b021619543ca8717005e07745bf410b821612ac0d3825783b2114a0d3c10b08e6004c31d86550f2a1ca42558257034e38fa239c48d06c24862085c48d243200bc12191f10c4e170c76a810b0e660d3439f410b8afa0cf40858472895712340ed9218891b4864017801320ea1e543b4848d093b1b341fd886305711236873802e89070b9400342eb8486206c2e382eb0903046c2f8402f83e200bc210c72515e50ff65a3852716850e4e2108b18805f00bc0f8c651031500be01781f107260af620582bd04f612ea1e6ca3d0a56328a1d8c3b10a5614944cd43b19232148c48a43a993fa14945c242b7834614ac2928d308347068c53741fd971229cc29c89ac83e30e4c1a180130caa1e4c38f81fd075207c432a87950ed2218c1fd84df09920adc32a87930ea204a427743a9997229d473689ae844f2fe489b8abc805f19441c38e03005d06765c4885516e902460d28e14805f48641c9802f044e00bc1c98a1a805f0ea40ce848107260d0c0098655076202441c9802e81231e7c1da852b07fa090c00985c323c6024476a818f079a259452d8928879b25340eb8acb079a0bc414f43fd9342075c3cf83b51abe385457b43b18726291424083a907260d0c00986550f2a1ca44f68e0f14610ea61c98343002619543c9871f03fb36144ea8cdf1e96321a0fcc1fd14c106760ce81f901f906762408393091a03f41d4849d0baa0d0c00986550f2a1da442a89790caa1e543b4886307f621542ba8729185a163c26484e301f60cb456a8ca3050a067446643a981fa12742958ae500260d0c32a87950f261c7c3ce869f0f3e0ed424e852b0ee61ca43b48dcd07fa14941d889650e06075c46b83cd1d7e0eac1d484830fc512761a180130caa1e543b48a5715222154533448385ea0a6c37690b1090637b2246c39319be2a5c4ea8013129a321a0c8c5c504760c4c1cd82c30cfe1cfc1de800703224712240c651070e12041b0c23f06c111161cd883f088a048451143619036171c3df91c10b4210441b044818ca2)) (q (ReplayFast.packedGroup 6 0x369a199c29f00a90c7e282850b1a650c2e00f857e85ab40948aa84f8858f15c42b680db0c06122c260414d9f3a053479140f581ea0d42123c2c7048e10fc21984391e250b1e12382c7086a10b479042c79e3210ec82842c1815e064c10f4247848e0b0421784311e450b0678e843720c10ab66978cf70946346a151c9951312128c4c7429b8002400a135c26b139212844ce41a383462a7a149c9dd0b62274a0fec1fd09cd0a466938e4084d7127c25289a483fb3f140fe425781fa265a030c06119fd09268018f2302a23f02123d055209a10f478a422da21e029c9014227892a2122104c26d1eed08162e683ae83fb07f428484fb136907f64e585031af907e66db850913b9077685e81dc83e3272c0948c1683cb0a3c2b741dd9af614ec45741d9815e0f0a0d1c5251b49067638990671191062e698852514bd05ce36a91a9223e15aa089c53d1a8614846a641078d9e299a081c6bf03f203fe29485251a7d03ce26f8e211d0503ae286850113590156075852b00a903ae4f2852515e10386070852b01e503866298525144d019608a806480e318dc2e685bc804b0a4c1dc845c801b00940068bf10a463022017c22105490096038800d004a038421090df005d01c6012837d00e200343574071802601c436683fb028d01c6070800d004a004c07580710f2a1da443183fb09ca045421040eb83461082070c00d034d01c632b8639044e2cba006c0ff01d601c4006802508c2044c07040ff801a2dfc19380130c7643ec07d80eb00e2009423080e18e6600ba038c18b001a03fc0388b7f0026113431d86570f3e0ed43ca8729072618ec00986570f2a1ca43c9871f226e2b3c8388467241d01c60068cd9001a32b408380e1001a32b407f80251eb201c40814107801a03fc56e8013226e2dfa07fc00d08c2009407580ff21be00bc01240ff81fe00940d180eb801a3d1a070c52719a10366039806f0581003600680251eb2038406c810701d5038600680e10cfe03ac31d80130cae1e4c83c91391ddd03ae009800d01b21ccc07d80ea820f18ec00986570f2641e48428452820714ac2918a3e81ff437c01240e1801a00947ac863b0026195c3ca871701b200342698a091401036601290df001903167b58501056d01c60f68113073a06ec03881b481031c0c89d86ed05a61c02038c4f722b100d66708a2308224612006c02506fa00d4038800d004a0204017812e810302047358f69140102062838501170d00d60098025006a003403880e101fe154431d86570f2a1c5c86b80fb089a08843cf83b5029202043a184531ed6036428081f11c2a069406240d98e863dac280885d01b103fe31d86570f2a1c5c86b80fb0d7e1d0c07f85070a0234ca07fcce909fa33b2070c035001a009401780130c76195c3ca871721ae113401983270f261c7c39490dd0992409c3c58e7520e2483c2bc80e105a9031631d86570f261c7c19384cf0f3e0ed43cd869d0f2a115c1518e150bee0bdc2fd80c50ba2173c255869a80e30034012807101fe00bc0818106825f077456d4107872a14ac1854103801a00940388831025d03fe5bc8071801a18ec01a80130cae1e5438b8025089a435c11080fb00e200bc040825681e7148c515408189c218b48f84071806a020403881d90d3101c60408013001a1134110902f00e102060068035002600940a48587032e409c226863b0cae1e5438b90d700660c9c3c9871f0e52296c1d28e75084a0d6c0728209045a0204083400d806a004c0128103033a03fc07982b90026009401a8103033a03fc079863b0cae1e543b48793029200340bd832d02e50776295831e81e718ec32b879b0d3a045407981a309ca03f41fd85010f22360c57f81198b9a17da07fc0130292046431d80fe833b0674081803503b218ec00986570f2641e46c190e91b31068e08a80f300c9067601281030c7600d400986cb07f6139408a825682570eac095835a82e727d42928b448207009408181a303ba0ae431d80130cae1e543b481490f2200341fd84e502e6453c280819c83bb0ae431d80130cae1e543b486cb076e0fec2728173229e21541ae41a3820618ec00986570f2a0ccc75e8a010aea077208cc119001a280208ccdc30a56352c27e8d34820718ec0128a0f01ff004c32b87950ed20dc475a4035831600d205fc5cd0f8100d601a83cd004a00d407f810303ca15ec0d1863b0292004c32b879514720464280862309aa3ddc102827104ea09b4819903b1e46407c163829b017d079601a80ff10ba040a0d1c40b0e8647fc26f8109097613540f286e083170df4012412f8b863b548f187bf0985046638b84e1023203ec29590d713ed046627080fb21ae2d5207fc12f006a009408c84e50c760fec00980fe825f00d4097417b8aea091c2c641738e7a05cc918412f802618ec07580fb09ca0fec07fc7910bdd03ae31d86570f2a1c5c86b89f70a4a2d6201acf29004a00d4017c02f017319a405c4035804a0df400980251e5204540798065006a03ac28080fc81d718ec08a86550f2a1da427283fb10c6116a032c1ed073e06ec043886721b900be48181ed21ba04540dd81b509ca123c208817b20e6470427b4025805e0094032895b0a0a14345fe8be1083a307a032c02500ca0f3c4d1406581d60194017850d004a18ec00980ff0cae1e7c1da812f0482) (q (ReplayFast.packedGroup 6 0x1fd44f880cb152902be0eb83cb0436016439c81810a5e117c7818eef1ae501de03d804f014215441be837f12ea24cc3eb895f0faa0cb431f80af032e276c0698879050a17642eb872b0e5201dc22f873705ea0d6c1db83ca815f0df41bf804f026901ee050802706f206441bc837f009e337456f8bd3187a0cb431f837d130e221c1de8ce700f615d4142872b0e5a2f1c22f83150b963c0c1ac86ed19c632fc128844b095a001c10140a1815e0de41bf800d22f6009c1be80a11b6a31fc60b88ef1b5a272c478863f065a032c58a868d0502037403b87af0e561cb41b287290bb2175c22f83150f621cdc3fb835b0dda43ac1e581270a2e081a065c32d0c7e21e4142872b0e5a0d9403b87af08be0c543d882f505e6175c3fb835b0dda43ac0938517017502861bc837f001a0282057c37906fe00347d18cd481571f2c3d940a18a4e14846a4403581ca11a2018d0ed198100b65d5846e804f0de4006802706fe0ef48bd8031006a17846e2802d209501d6121839b0b8e0bac8ff82af2382103c3168621032a08b415d4035804e090c9168031804e076c1bc837f006a0df4018805d801a338a01ac02704860dfc1bc8df90af6416442e866b01560be4204849b006900c600683951bba276461182411535009e0188379001a0dfc1be802700ba08ec03a839b001a37144ec8c231202322c31f851103ae050454d407586fe0de4671405d801a01741ae8e03154101768bd8ce31916308c590832d05ee39846f087370e520e3c28c8da08063009c1bc837f00ba08ec1cd803107620502018c0310c620d1c2704031804e017411d839b06a22184057837f180220fc1bc800d22f60ef420b841b1bae068c15c81310062137422185a70b4a01d413f80231c3e0bc410f82810f5e02842e68077185100c611d84df0c4618b407a80cb08922adc3f08271060a00c42d640f58c5a188c8f6827281a30de41bf8370819709f40b540af883a009a03dc00d19ce2f4c56f8879187901761bc837f00ba02ac118405d9c060de41bf80ab004e0174318834704c901761bc837f0156009c02e834d00f6097c27084e5081a41ca03dc0ab09c21394311862d09aa135c2068a4110be008a02ec37906fe02ac013835100ba097c20b861680bb0d441bc800d06fe02ac013837d00f60174087841d1c3e2a3c0ea821f00f2064c0f580af01960e4a03dc35106f20dfc055802704fe0b6c08781211c3e087c20b8022807f05447dd402786fe009c1bc82ac804f0df4096803904f6009c1ce811f01ea06e2013c12d04f609f41be80390286009c1cd82930fc1009e1bc837f06fa04b413e827b04ea00340a1917b077a07e401c802706a20cd425686df0dba07ec09f87a70336061c0b8402786fa009c096866900f600fc044806301a215c203dc12d028609d4399807b09c505c67cd8fbb02963fe20a1c37906fe0df4013812d04fa09ec13a800d03f200e401d90b5068e0d347bd8063014a029c05483c10dbe46e40a186c50585050e006917b0326080c0b881c7053904b6701814303821b8c136823b07360a3c09682939f560d42096c14303821b8c136828f00e608ec1cd883f009e0dfc1bc812109ba0ef48bd812d08ea3ec2147c7e1060a1d64147426d8382050c0278fb106fe0de43998347077a45ec055812d040507060a186cd0382137a12bc31104fd070626a86a482870de41bf837d009e07e40a1823b0736091c0e08a4a8343356c6cd4143804e013c1bf83790342095c1de917b025a050a12bc37f06f20d3c1a38121021e13741f583bd22f602ac09682031c3e185c2d282c1084507e612b8d2f14ba32845f28d2d0b9a0fc20f8c25f04fd071e0c383b91d9d066e149819a838304842ed41a1809e0dfc1238f308337248c4ee8987033624ca0a1c73309c206c4311863104da34a40e38350809f0de4006402786fa0dfc1bc8027028609f413d82751c061e6402783bd0e6607f404e9046809f0ef401c879900763dec031832322aa013c0d0917b208e07e482141a183421e640e0850d0a0e27120e0c1ff203e41a47b7903b2006418403382a1038211fa013c14304f6009c3848fd9103a00fc7e44027828609d4013834d03631384399807b8c464452013c37906fe0df40a1827b149620fc0ff807b077a00ec1a38f7b00c602940548e1f22aa46e40d881fd0a9a009c8bd877b03e1009e1de83af004e411a0a1ce0302850a762dc829c875f0a4c2da85b3201e36aa0a1c37906fa0dfc0ff83d7058a1d6457a8ee700f607f41d783eb0286185c6f943d7897a091c7b543cf801a45ea1d5cdd920590ab62f0800d077a0ab217cc41105f102ae00680ab015a0eaa14ec29d20450ee62d985b106b90e961d283b3075a30b21d2cbaf074e2f0a156d17b0749009e0138ec10a521f2a0fcc2ad20d607e21dbc1bf0d15034e4ed897513a6034c49943b1815a02ac00685e500e90ebe1de87d90526411a1d5c5e5075501d6015807500e60ef4483917b0b710eae03983bd120e207c43b890922f61db2191c0a70152179a170c2e106450ea655a83b3176230ba15dc69505750e963cc890c872b00346e28ce31cae308a0ead07303a90e4e2a7856a853b40b481a829d1ec907c62a48d7d171e07c47dc4293852616d42d989d086e30034547436194da14946a4426584ca138a13cc5e105ca09e4082435d8a4a) (ReplayFast.packedGroup 6 0x41e02f80290dfa1e4c38f90790f361a743ca8729014e0a641e2810702d6068c5f588ad1156042c0c58c54834700a402f80a7020e05ac04986fd0f261c7c3ca87290532304c63d818b876605c664c86b082d73e546a8410780be00a437e879320f21e6c34e80a705320f145cf8835106e042c59986fd0f261c7c3ca87290c6e2d1c1d9832d0345024e37e879b0d3a1e543b9863708d5022e37e879320f21e6c34e87950ee618dc1268ddf0e063474112810b0126022a053c05f014d03362c3893d1282143407e841d1739029e5bc913702d5017e01481870d0607cc1c5805f061e0e0442580a70ada030454482e5095e12dc17489050a9e0ad412c86cc814f017c1878029030e212c0ec83c3014e1304544405f830e07cc34180290b0e1724843862909be03347d94029830e1a041c0805f1e9a2394014810480bf061c02f8727063a18dc37e87930e3e05c40d98ddb07660cb40c585cb06b2182c12886e7020d06ce37e87930f2a1da431b83fd226e0c9c0bd8ace82e318dc0b89137041a0b9c561418b8dfa1e543948637031644dc1738b1c83172dfc43c8ab080bf061c1c0831d0d0207cc425873d00be3d340f7878300c6041202fc1870716017c0c541a381ba119c1ac4187804e061a0cdc3ad2021062631d825500f1061e0098141002601e411086fd0f2a1da46e68b7e82ef0f140064125865204920a3c71520f21c7c0c4407980f2000415c4079804e01e2040c32b010101e60978079000a05060708141028e11820a0c3fb065218dc26684e480f301e4006408f800a306203cc10306e601e4000808f057216bc22940c5804e04ba047c027000218dc09786570f2a1e4c3b482b908421184193817a80f3004c18e80790b8a0e5c1ea8289070200e40de4079818a0c74047805500f20a7a062c31d0c161e940629135066504c62c18130825b21943b04009a18e0022083d15b03d5034e20e88a0819714bc2ac40c58702031401380011d7a015489b8a00818b0c7406580c5212e182a062c6811dde0c7475880c50cdd032e18e8eb10d02009c00083e10cd6183425980cb02ee153a065c6810ad9026606984fd0a1626c2047c7a5011e061a01ac48500690006030885d0002018404c80bfa45a192c817857b1bf2098c82c8f8306ea198c4c984112306064405282e11e7d01d60f681ba80c3044c0658001020e073404c80bf0b8e0e7c06c814100ea1ea400986370cae1e4c83c879b0d3a02640dc8f8b0b9a01843e0812d038234da03ac4090822134c1f9830d00e902fe08381cd03660264013801303aa18dc32b879b0d3a066c3d486370cae1e6c34e81b91c0a068c05f8060804b145c01241b99aba148c6ce419b833604d48ae81b9052217da0eac001020e02643668733026e1024695810d00ea00646214075881201d40ce41b383da437c08a90dd09ae139420881b302e6442c17f41bb82e606ea088c111112d073608386510b86474c25a867f07a2181a0cdc50d039a14040cd41b98372326a0e3ce69113d070662c87711a8506e62808cb883472bdc62c8b7d02be32aa0cdc9b312560f1c4cc41998c5a12342714195871612dc5444191882210240ce418f80220474784418b8082442c4b991c8808307cc1cc8040830f1a0c2b84131866e3c1207fd1af000d0056399813709a60054186812281330dcc000405b8a36143467740018002003402d86510262069c07f809880b704c402d81a682e32cb42938b328263004c0988171001a371c140863b0cae1e5439480dd204d05c60988001001a0e6400980270c762de432b8dff0f2a3d1c81380fb0e5205ac17e817d21264164089416ba1a23d9a098c05b0b8e00344358627054d016e000800d07d22a2424581310cc607cc341839900b6032c16384bf0981054618782e4828731cc2918c5c80b7000402d839900190506449848d0f0d04c60f9870b0c4e46bc2cf80071f661e0c36a40ffa466474a02dc5c30e7e189c8f84001801a00042e38e4300b60c3c42e8dc720de09fa04cc30f10ba171c43591af0bc2120a000c00d15de009c00080cb00260264097842101fe18ec19384e8813304bc210852b0a4618ec19384e9013103fe0c585011ed50266528850114dd000600086990002004c35f884d0f361a7407f8a6908ee38142e685548003114c065800d004e004c083857b1bf24164331882308220004426879320f2050404c818b0262452c53041318a4a0e0409840018e6619248b98f6f024600040fb9002828321343cd869d0a463dac29580bf1501041e083852b064104fe1598f56826b1aec6818505132904c65f48b7703c2266a096cca51efa328a073d10b01cd049e1f780f48243006400d85848237170c23c410f811e1e942b840f584221b4a073c2d10bd903961ff808081a735e428289c681a3029403140cb881612ea057c3610a5611ea050c03d156e15c204fc347059d01ee01184d901ce13e203bc26b054501d61c4800680bb19440758ef4809f0e9c808402786de01740278243004e47c4313819900ea126202ec37906fe009c0278243001a45ec8f8862f0b863b540cc83bd06fa063c03b80d10cfe017409a8c8b184602bc54d40778486120408d809f00de0eac40f404f86f2013c1bf83ce809f02841bc80270322380c1bf804f05ba01dc03d837f009e009c050867f0aa204c40578a9f0fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x17d20cfc34f033d09f609686cd04fa07da0f3c67b03cd029e1cf80a682e715ec1534045808a05ca07bc66b01ed09f6205898a817f217405f412b8c8204aa139c4fd012d051e1938e7d028e3a6a118cc3b05da0ddc77581cd06e600141188edd0dfa1e543cd87170d3a09bc0028c2b159217dc2e58f83189109be0eb91f484db075c8b1423186ee474c0168f56818f031c23e8230843f001437e407fa38231bc03f8a04842b190c4c9859c8347170c0d1420f876608ea083c4d3020d079e33e80aa8327088403c411b83ce3b62038c651129201c449b80ff86e600a2038c0711291011e2058743008e03b2016c0ff005a0dea07fc0ff005a1cf207fc11b0b8619fc73780fe823702548e980af0b8619fc08d86090b9614bc0098e3a823702548e985470db612a207fd11f24e642a206bc6fd0f2a1c5c1a2812e805b00b42e1867f01ae158c13b861081af170c72d819301fe170c33f85670236035c8f0860883f70034057419f808e048a07fc67f0ad212d407f802d06960f6416f819e81ff170c0fd80ff012a3ec42cc41fb8b8619fc74c8711042a396a07fc67f0c42197a016c5c30cfe1d54016800103da02ba016c5c3005a0f6c013831323e2189c07f84b50ace067e8e983a081ff40bc2e1867f041e396c3c08214805b00b42e1867f07a60f6407f819e8237170c33f84b3043d00b6817811b0b86474c01681fa84d7059403c426596fe098e0098790814b17343604071878a25145bf801304ca249437e87950ed224dc0068263128637342ba8071128e088432580a500f1098e4a28f830b96098a132c29900261bf43cf83b50f2641e431b800d16fe24dc3de87bb126a0e9c0fa81b31bd639843b281c30bae17641454263836624d212cc0990f2909562488ba6807f3c3c01f8ff883670e9c0d940cb819615842ae424b8e660512121c2c51ce109061938a7b21ad03b609180ed09bd08ee14285cd071a2f1c1b286130f621d9211cc5ad092e1daa11ac22f1d9508c61dd8600845b047c11a421fa37219b20d1c1a323a5086e6d085231ac1086631e85cd0ce108360138b7e841319440028029070d081e08e9072840708640b4416182521fdc59c845f0a5e1ce40b041f9864e0eb485541f789a619140f5c6cd09c2102416a41e18af6190c10441d583ae11320e6c23f0001025e67f81eb03c2025c6818cfd03ee0a640e685cb111e223468286370b5e3de483f8e3b0cae0b2c0e7879b0d3a17d40fc922a812f07dc0f08cfd039a172c68081eb1a0a18dc00981d520fe195c11087950ee642c41408097192607e61d38c4083d7190c0f58ce883ef078467e81cd0b962b8c0138b67045207dc5eb88eb192600a41c18d0483ef2b8c0138b6703c233f40f783771a0907be002913683c3009c0f0885d15c507865b381e10c96098c4c990591a020884620916f06e6324a0f5c527098e33ea0f0c57b055e2f5c0e6863f1a02172c5718c4110f20ecc6ea41d7844200020e6c02716ce0734682801303ae075467e8f83089a2f5a0eacd010aea07520ebc1cd1a0a004c6808221000233f431b87911a0a000467e81c104c6192c2d6862d11b90736680802716ce0e0c64981d719fa15d40bc8d030b9a0784115837717ae0c9c31f83ad210a07343d787ab1c121c5c3b9878b0dea435c89d83e701c61ab20f0c3831926009c5b388eb06ee2f5a0ebc3831926190c680802716ce15ec42e8f830b5a2b8c5eb8251064e0eb486481cd0e42340c38b8e9b044208a48178cfc83ab004c71a41cd8c7e08e41ac41cb80260932068c3850c46131c0ff865f0cd23c32007c00f01a106b612582370045064e742846307f1059600981318382192c05240e789c209bc27240a58382098c0e585ad014a137c2e581c1129603cc1b98f2922c2409a052c0a50382098c0e585ad092e099c01383eb035a18a426b84d3129613747d8840d088645fc0b28373026217f413f822f01cd04c60e0839f1016064c17881311e52409c5bc82210b2506b62c381c1039604cc1f584132312110c08240a58382098c0e585ad092e099c2c380a506e60efc0e684df0eb21af420e81ac839b18c4269837511da0daa0e5c0270c5a15cc37384df07f6138407d858d06061e6c3b783550cae18541a08830838300a4006415582a6055477f415b877a001a0a7cdf302b607040a781591dc907060ad81cb1dbd06f68b884c483771cec80541b98672433a0d9c00520fd068e20581990b31063e26f8409022d062e31686ab20e501d605c807482e315d42e6853682d718c419b83390266138419781228217047448884e2820f04cc19740fd902e406a066c0b9120501ce039806f057d029e043818e80eb3ad408a90df081a01d204cc7170e52017a012c3e3004900a601380130051024e3408f4c81171d0489d405f82d23bdc8cd4029814e0a6402f80290a160e04293893b12a202644b24029878a029c14c80290126022c02f85270199022e31b82e70115033662d809917e1024e1e280a705321bf43cd869d00be00a43c990790a4e20b4417810b16fd00a601480a70532024c5c08bf318ba026637e87930e3e1e54394863707660b9c0b840938a4e017e37e87950ed21e4c31b80a70052017c083816b019a02640bd80931d71026606681870b0e03f41c08099083a36ba07ec0fd080e143407d81151ca625aa066c3810199) (ReplayFast.packedGroup 6 0x1ccc00484d30c8a0fac086838321ce005c00c867b108a3e1c08d817304f9006e399810d2215006600180171bca3b9a00bc41d0036002400b8019003a00a4057401b802e002400c801d0052006c6a9401d803a005c366840b1e6a1b342058009043a004c00e83fb00f6195a00ec6cd08160ae400dc0190e661b34202801b032a0e2c544810d061e020c083808904b609fa00cc017003600241484017812a044a00ac019002e005200dc6cd21be007c00c801d0036134c0258419042e02fa025c0790c8a02ba00fd0df003a01e4202840b0012134c399861d1eb2042419d841d003e01ba00ec009003600742698f2d0096084406f404ba1be012c09c8109228203e2025c009003600742028082803b10142058019002e107400e801f0e4e003200ec4d30039007e3228900803b03d4013833a803700243668d2b000e0ef40ec841d233e0542004c4d3003a007c00480730d9a012c202801b09c206a4003841d004e08bc0088107089e00ac13c401b80e6006c00e801f0d9a1934269841d024d028613d81048013007400486a7016d002609d849521be007c00e801b0c9a134c20e841501ea198400491a109c2152c0509164803f0dd400e801b0c9a134c056801f00df0064037812108da18ca00fc073003e1b3420284d30e3a1ccc086802304ba01cc3668419017f110c12b40ad883a01ca00fc73309a6137c099801e80f71e543b4817e80e704dc366801d0bb5007e0138010803b270409b801b09a6007438688c90afa000c2e3823f01b2260a00ec84309a6137c2048d2b10ba001c1b3910680230044091401b8d9a04dc19b833910660cc419c81370036000c1ba886d243d006e09b8339066e0cc4315801b0d9a0b640b581911dcd006e00d80ad09a6152c00f401b803618ac001801d0e661b343368de50b8a3b6403d852f06ee10744098073043501ee0698e2880e700ac71d85cd11fd0076269801d0aca007e1b18858803b199c001801f20ce01cc1ef801c803f134c3c2401da386309a00ac0231f8e048a008c3730022106420e864d002e222c26d801f0eba06e2008c015002204f419c864d1c150046326801f002e004400e807b092a02fc57a802d0a9502fe0088017003e193400e807b0182004400f830b1f06104a00ac117004e00541b980bf15e90396124815501c9045e00e8017003e045a09ac4e509be372c10340fd8ab603f2088c4952159043e30281b681cb3bcc0ae8fa6819b13c410184ee817344f4123407d825217fa038c00d0d06016c00980b900fa0004066837900e2091413d83d9009a04142cb4071819a1a0c122810f00e20132066c1f307160e64021823303a501f6006807d151249cc1f4407d804e02e40a281c100b6004c03c8ea304f603347b7814d00f90336344819e81730e04006407185363dba02ec0271729016e02d81c106ea016c02e8523026a004c03885051a7202e41fd863704c502e62728fd901f62dd47298c5080e3004c4d189990c72195c3c8879507f61c5c2728fd901f601c40b484ee80b70174291813502ae039402d8eb503da403405c80cd21ba045408890730486000411b804481cb017429181350026039400081db1ed21d0c11080fb035a07167288344835b08245ba40e580ba148c0ab8135002634d46ab85050c72267c32b8a0f0f26356483c821880bb055c09a80130c6e195c3c9907901ca00340e0838b070207f402e888b042901761f4852f07023e2c02e40e5835a04d400986370cae1e543b4879306ea07f40bd82631b9a0c940e286570f2a1da46e6803707f61e4c0bd85750ee608f42828b851a62231489b80e4847b1da46e6803707f615d43b9829309e21f244cd80e5a4220cac23880e483fb35bc28289bc835b055c09a801303fa3ad40f6900d019a437426a84d7047a00040d68044847b055c09a801303fa283c0f686370cae1e4c83c879b0d3a365c6cc85cd1f160aac2fa41fd83fa08566b58505137107f631b86570f2a1c5c00081db044207f43a180fb068a2e14104c50509e107f60008891046609140e9d1e71e2104d609a8013056e18e432b87950ed208542304135856e140409a85250a562cc436c88a9111504d609a87e914a2222c53e41358a463dac15c87e51115017609a802d00b9055e081815702c6074c7c985051ad2148c18f41d39ed23ad47a3863707f6098c79341c782d2409a0b1c5270a4213f46984157820619440fe81c7022a13940ab850704e5055e31b83fb04c6004c793800103b6052e1108b790167458c813408f804e2de2029c21b054e009c12a810101f6074c399808f00a602cc002829103e60982059c0270411023e04785af016608f2047c08f025235fa059c1291b0d014e07d82a7000a092c059814b00a631aa0a5c0270412001439983431dca052c17182ad09c9052e15381630692200a059c2a701f607440ac814b02ae0acc10d8027041202ca159c73309ca0acc002821a8567009c0a28ef1055b36ec55d42a793ae2734151c5af04350a8633c85c51d010a7e8fa9026853b2dfc0098dcc845b207411642939b9a009c11484f08523009c1c3428f805a409a145c63b08a2004c32b4215832637320d2c57b0429038e2e683ad210a0c9c31f87ab0f621c5c3b9878b076a435c2dd83e701c60f2c0d28686818f004c37e85cd03961e6c294907f1c760b2c295869d018e)) (q (ReplayFast.packedGroup 6 0x31e00385871dce025c01b802f1476131c07d862309be0fec49382290fa232745f08327018d044e0038377005e454c17b82290b263aec5d6402f805e044c676852119d5044e01785271b81038e09480e2805f00bc032c377000d00be33580070cc61bbc76e803700ca2f54679888919220c9c2e68575210a0eb447580e30f561ec411582250e2e0ed43e7802e81c742148ba919c80cb161c07180651ed5038e2c3852317b20c9c77380970bfe00dc64a80c78cce022e1d68160806f0e0c003ceeb004e044c00980c71876070410f87950ed2038c14e8b7f10c600dc10f87950ed2218c1fd879320f21e6c34e87730d9a025c04580071db9038e77580c71876070410f879320f21e6c34e87950ee61ca438b87690226004c6f4822b0236038c001839f012e001c1b98edd011632740858c4a8117218c2e690210432022a071ceeb018e30ec31b81c1002644dc10f87950ed21e4c57688630aea0fec90880e28237004c0a040c79dd6044c06385870026075411840c7805a3b74013882916fe046c06389f88237009c5bf802d1dba004c08d8683073207cc8d9411b804e07345548b7f005a3b745a9811785ee072a089c11318763bac08b821f0f2a1c5c08d8001094e20f208dc02716c9045e0898c3b1dd6004c006837905da07545bc41139dd60704009824f1eae044c76e813109e9044e775821f0f2a1da443183fb0aea009c5b2879b0d3a1e4c02581130012025c31c92111079044e573820b15c1042e0fa81d100bf0e9c02f41098c7e0ecc04c87c4820f04bc73e8420820b409c7818d7481d71ccc07540bb8176170c33c82770ea902ee2e186790c1200b40bc8bab025a4642034c29f16f101860308d7f00d2009c5c58b0104520ddc5fd8d850aea042c65c8e9d0e2e1cdc38a907921760a5c41d8557017501a60308d7f1602086c013806917150186082810b19722c040138b8b02120ddc5fd80610e2a1c5c83c8737020d042e1c1821b020a03fc6bf41058436009c0828b8a821325fc6bb40bb91961e8c1d6883b1cae12141e480c303860b3405d41078cf61e8c853883a80c325fc6bb8327067e0d0474e822101f635fc0308a3b04350416082810717f504160eb8104820f087c3ca8717020e47d4633410784420182082c0130899040e016810281ef087c3ca871701ee041400082211c4e15ec670882a820b087c3ca87170002088407b834501f61d0a07bc027020a488c07b87f9111503de2bd810524122e54002810b06e615ec90292230002192c4138b550a5627dc7cb8269082e03dc3704105804e04145ca8373043e1e6c34e80050212042c5a9810716a9042e17b824d16fd042642e8027020a2e5410f879b0d3a00145558aa9020f3d543e04105804e03e60168b7881c72b240138c4f187607bc5a0402f805e038a063c02f018d03d6017868a817700bc05d40df805e11fa060c02f224d001e06f826b004e2dbc06080df0cfe08a403c8aeb0b8a3d341898493000e0dcc14140df84420306002802701821da438b829d1b9a47d462540dd8316063c27040d995b224b458240d7a2422e4a069c5030a1235a2064cb97161644dc6cc40bf8026195c3ca871723ea02de515852b18a501ee2d7814080df29f42958d4080db139427084050eae39c431691de80d72ddc29589fe80d3004c89b4067832637d202ec34f044203ec057801301ad00be01788bb0a46237a017c05d002600bc381877508b2218c1fd84510cb61b3402d402f80ba00bc1e2800d00ce01a4035821f0f2a1ca41c8886e80cf017401783c5001a02fc02e802f078a00343a5806900d6019c036821f0f2a1ca41c8886880db017401783c5001a15ec817826700ba004c036806b22ce3acc818406780ba00bc1e2800d043e1e54394806e805f017401780670c6e0172033c0130cae0172017c02f00ce1e5401380c911aa148c458406780ce0a3c4394067804e1e543948707172a00b43ca87290e0e2de2017c07b016e1e54033805d005223dc02e81cd005d019e3b9806d00d616fa017c02f0ff61e54394806b01ba2002017c067004e00ba033c79508ae01ac03382a504421ca4383805d00520004434402f80ba00a43ca845700ce01ac41c802f0002017205bc07b0f2a02dc1b680c98ee61c0c39480d316fd02de0138795016e03245bf87950e52034e383886e81931dcc18c8f550e9502de39480271c5a20e203dc05d00f602dc060c795043d02fe02e806d00d61bfc10f40b78e5202fa03dc0b7067a211c02e828b0e5601ea05fc02700f72094383885a80df01a403588730722220a02ec06f00f6017205bc02710490176453805c815b19ec2328486807b00f4892407ba2421d2a039c0fb147501be4738523118101764688523115901462d7805c8097012c01481ef06da2de2025cf29030e01bc00280270b5e409c03980510e66058c5bc811304520594025405180de001481383a7030e009c31b80fb022a01ec5bc9169034e08a412087311c9a164c803814700a20b2403484d10a32121417a80ba80f7149c7628ea112a101ce0af8b7880df009c89b8b7880c739642a98dea8097077460a90bb19a5007e0e38b788037000c00481fa8007134c27090df0032002414884d309be0fac26980030036042c08687270046137c00b91c10589007685a8063019206da00cc0190cc2023200cc6cd21be) (q (ReplayFast.packedGroup 6 0x93431b8047001a087c3c990790eca1e6c34e90211f16073c23e82990f2a1dcc6f4822508d63474452828c80a7006431b8047002201241cf800d043e1e6c34e87950ee61ca438b80130216330c663846b1949012600c8047001a014c02f804900ca2b6458485cd03662b32032c019008e3d4466181171b2d012603280530032011c006821f0f2a1c5c02f91f518e2004c1268019008e003410f87950e2e017c8fa833d00a62b3417b804880cb075c00c405f80a60064023802716b22dfc08b8aac80a7014c0138b9680a70064009833d0192075c0238019001a087c3ca871700a5015637e879f076a1e4c83c87950e523f3c72a81f51bd639840d981c905a6030c2428ee880a747d46394049808e2d648fa8c30808f011c024830700a60c3c023804918da009c5c8801900220e640f9884b00260e8c12c86fc80a7011c0248c6d004e2e4400c801107322c1c02a8d8b03e6014a02ac04700923cea029c01300a6365a024c0ff0031011e0248019002600440e68587004e0e64023802d03e62e5c5858da300fa014e37e87950e52394c77b82fc8093006400980270092052c00040498032004c008802707321a0c0f991b316fe09b463840478032004c00082210166023a00ccd53004e2e640088c7500320e7c0238c0d0092269c50781ed1b4e04246d24049808e303463a83b3002200640018d73073e009c5cc83291aa600bc390845f01321ce40e881f32332332a023c37500a6001c63a821b1a92011c6cd8401004e2e6419480550442012202ac01900a635240238d9b000e100404d8da70b62128428a8da480a7004400c80031ae618f40538027173231d41948d53008e366c474832f02d636942ba80550e2a05a48fa80fb164a088427284c90c4618a431683fb07ba178c12e806d0472014a02ac0471b36006400880a711d2354c1978da50aea000c6b9863d004e2e6463a83290602484c2648b2502d21c6c181817b0512369c68e82a3050208d200cc027173231d41948d490a4e354c0238d9b0022065c586822900be001c03a89a7067e1c5483c871f163e00d400c8c0c806b18fc1d98eaf005e47ac339803506b5006602f8d53000e009c5cc80471b362c341148c7500aa0fec0798da706e6006202ac0271732011c02a8d9a80bf35240238d9b0802009c5cc8055961a08a463a832900931d3c6d24047808e217410d4047961a011c6d38c751b4a009c5cc83290476083c1d38c0d06e6332a023c02d1aa500665cc8ccb05ee164a008c019015e0e140084037875a1c5438b90790e6e01243d1401180222464295899a8033061c013812f0c6e006453e80010442004c03286570f2a1c5c1a280fb0e6603dc53f40198db2006403c82370a5600444cd88a901b9006602f802d003201e41108037043e1e543cf8717076a0d14042852b00aa02446524037802607543924011804e0524008800700ce01e4023803680cf017c0579121012e29fa008c0b5015e004406281010c6e14340334011816a2a1431b80270a1a19643ca871713fe052403587330d9a04dc07d8011016d01ae05a8a85002629fc05a8a850c6e009c28686590f2a27fc215806501ee29f41f689e900f618dc035809a80cb009c4ff8065006d02de86b8a14816b025c53f912100bd025e05a805f012e44841bb8f37180d02d600c80b4812f009c06b805e810b14ac6a3407b80f62a0a03ecc73005a31b2035c221017d00660358383015e006400280790442458c05b406f961207bc6cb406b804e01aa02fc085116d00661c180af006e009c02f8019000d01960ea8a1480bf1d0c205800102de0e040764019884200642da8037004e07540974037830e01ba00cc383006e00646d381871b31006600c805f006e061c60280130311017e340803700320e0c5428c0d1b36017c1cb85c5062e0e044d38c7502020ecc10182811d19017e02f8383161a08a460683271b4a1d3c1fd80f3000e10046a4405f87062a3a01bc10308a500660138383172e2e640c38b91004e00b45004007804e001c1c18018805f18f41d9878c8033006401780068033326c8a78007003219ec01b86230c6a191c2708bdf01f60eb486b87150e2e41e439b86750093429c1e540378032131c003402fa2420066032800707063a540038ec9006e0064529802716f23cdc1c285fe803300dc44c8ec9075a001c27a802f004e2de402f80190e661b340bc8ae7021a01241f58edd00461a5c76a8c3a80bf3b2401b802716f20c9c03e8197112a13d40178097018e1c5c02f8e9b1d2e30ea063c3ad0e421cdc3d590c90fee04ac1e487a31cae0b5c061854101e9017e7648037004e2de403e81d10e2e1ca474e8ae7073e017c813407d806e3b241d684f5000e0f2c39b87390e2e117c0138b79064e435c74d919d219203ec110825100fa1ccc0d28c3a80fb001c74e8ae700060e1403e8096806f3b2401b85ff03be0eb427a83cb0e6a41e402c80c71dba42142998d0c818f05e40034037870a001a017c02f004e453a017c02f046219ac0038663005e30ec7bf8edd006e031c64e86671bca2b4c193820f1855031e3358663005e30ec3338de522a619ac331802f1876001c7bf8edd05ee08c4154824f22423492017c037005e3244017800702263b740bc8cf0805f00bc2c38037000e0ddc29383850bfe3b9c04b80c715ce325c5ed82290a7d) (ReplayFast.packedGroup 6 0x3d441148125067e1c5458f90790286014e7e78deb0a32002a027c04f00a300bc02280290095013e022802f1ea2088a022c04500922b52022c02f008a00a401781c1000a37a4112821f0f2641e43cd869d0f2a1dcc3948717008a061c0278ad10ffe2b3c31b824d221240843b28d1d05f6073c23e828c809f07d40858deb03a219a48e540458382087c3c990790f2a1c5c002802f004e011431b9027074e018c3b28b79102a015403440459626018c568402f830e0594017804f001500be0e08005008a012c1f6802e809f148c57b40458f2a087c0e0402f804e05940228b7d005e1cf474181d10a5e01645a58b37000a07d2017c637000e10041324029830e009c0148b95008a00bc0248b42808b01245aa402f8c6e087c3c99079074e1d945bf4029808a380c5ca84f10c6e00a45518b27009e2ca2014c637172a00a4552819b167d00a602886fd0f261c7c5ca832d00ca00bc553802900a500c616680c08053002c29185870052439c20e8030808b437c0f68eb5008a4032032c35302ed0156112805480c31e8482b405f80be0f4c6eb405f87320c3c33083e106e620640a8400383e61a0c001856d24e62a2202ec0491945014e1e682991ea22d5c1ce811f01cd011e398902680873fac7e1851f1fd100de07d801e806b00dc01a8651008601743994043806e00d4013822100b6041a01ac029039a00341c08007004e004c006803500862dfc278850d004e432c71f82f103c62de2021c0290026075401b800d002608840e280fb034e0e640f980430d0647448bc82b1031900d601a8027006e004c1108b950c6e195c3ca871723ea011c5de40498a46002a023c035004e2e5400981d5005100de0008028806b0034014802d0ca2474c1c0813f004e2bbc110802d02da2de2018caf7226e2df2014c00d070200c40148007006a1434075895701f6004c700403580620e0401490f1006a37f407d800b0f261d4439985231a6a1dfc4cf403580521aba018c379005207a200cc52100170064018800b1e5100c600c800b006a331200cc38300310046204841120cd002e013800b0032035c5bc400b80160e1400c400b806e002c01880650022077c00c83270c7e0eb40fc804906be028c07d822104a21ccc6b5812d034900de02391190021002e032801103be002c1148049008e3e62018c0650022002c14c8031064e0eb40fc80a301f61ccc0304031808e301a008c019008e00440188c02802300640088d8d0cf600dc03990d68023002c0088019006a362c05d8d9105ee0aa46c74035a2420062008c0110016006433d8053008e00c68908c068023002c0328229067a00640088197204e01a4194871520f21c7c58f8377006a300a005c00b0022000c0184049864e0eb438c403180320ddc024805f119e35a403283c5180600c419381290fee2ce439086a108be05142a187170f621ce486b8e5707920f2c07d80df03a20564272814f01123ef202fc065008e3e240ef853500b23e62005c049078a006458280d900be002c02c8377157d017e02483c501b21ccc07d8dcf159901260248047157e0eb419380190cf60194046816115f9012602f804700ce0064144867b011a01ac263863522420122035c0190cf60194605806b1ae10126008839f009207440368c0702123672024c06d00921442036c0190cf601945d98c6100d70c9c045406780ce0064008839f078a01ac377815b0d8e0a82035c00700d60eb46058be902e23022035c0071dce01ac6058be918122fd42d884a10c7a0812035c32700ca006433d8161224203c2033c01900ca365c60280670b8a366407180951ad5019e00c8011073e0f1472f80ad02b5017e00c801100be19ec0338a210c4e0aba033c05f00ca011c55f8327157e0eb400c867b025a058412981f715f9017e032804700be2afc5828327075a07e405180fb0e662bf202fc0650b0e011c00c80bb0022019c19383ad000604b40a28007097a017c0518f8880bf004400180d300be35a44638f3880cf011c0d340659336149c4db8019224226ea02fc0191b222c1403f8d8a809317346ce404786ee0066023801900920032029c0371d39012600c805f009207bc033404980920044029802d0d7a068a029c05f00a601941428019000a011c66180271caa2e42032c0490bd601aa02fc0490bd6019402f806b80fa409a02fc0650022017c1cf8019043e1e543948717000a011c03391f5044200040858cc280cf0194013804901f22e42032c02700a6006410f87950ed20014024886307f601940338b7710aa001c0798b7880cf014c00c821f0f2a1da4002886307f615d43c98637242101960298019043e1e543b4800510c60fec0248c5310aa001c079902680bf2b340238ad9003200140fa821f0f3e0ed473080c310221e4c83c8deb038601242f581b3059a014c2eb80c080a7017c029801900de083202fc049002223840d1405380a6365c00c8049002205946ce4053839a0062024c01900920734029805f004e2e4202fc0190c6e011c029800d043e1e6c34e87950ee6004c02f8027172e11ac5bb405f841a014e0088049073e0a6400c8047001a087c3ca87730e521c5c3b48793002618dc0298cc911c6368c6cc8de90aea218c11583fb1a8e3dd408583ff08e2020414a405380a631c4023801900a630c4009824d05f631b402480190026)))) (q (q (ReplayFast.packedGroup 6 0x9c04680170cd2198433380550bca01f402591730b5a020c13882c280fb012c029801b0cc20fda00bc01b0096014c028802d007a01f408f801680fb012c0298051005a00f4334809c802f014400581d101f614845bc801f204e01ec02387151b9e146483c80168073014401e8039216a01f204ec4e509c2424c0d58088813701442b6407380b204540394099897a017a010c0a900420024211409789be125431884f31a51025624a809380121bc2009d05f02a63efa001c0130005005e00980168123004c36b408d8026364a000c1110001005600980148117079c00040898002004c068408580264272040c013037901fe0f0800080fb004c0dd407b802602aa03cc013075101d600983a480e7004c1004071825a0002037cf73000101b6009880480cb004c04e406380261f62030c01310890176009873a80b720240004059802645c202bce25000101560bc800080a7197c00040518cf60002027c65d0001012e3218000809319e4000404580260172021c013194d010600983bc807b004c0ff403780262f42018c5331ae900be51d8000805b0e14000402b80ae0bbc0184029801244f42134025a242000200dc3770001001e00d800700de3c5a00dcf1f00da413a009c3830001004629d85331355003627f853120010016021806500c2407428f8fd080071f640664001800601640004003800600940058523005e148c0088523000200240228029005a006c17b80128003000c012800b00560e9c01b800d0652000400480050aea148c014863d0996214a01bc00900c6002a015c049002100960248024803b18f40388674802701c4780400d804e014a004c013001a0024148800380060112009d0df009e0036399800d00263b8c3664017a1d62f22009c3850c8a00242698095083245542a584f8801b00341c2812d0c8a002426981ea801b0e14322838304a615ec20f86670cc219a433d873316c216642cd809f002a1f6a004c3770012003408e804e801b002400684110e89002626984e1001204340274009801200340098017004e048c02286cd08120074015819c803b1984332910b007a23f400e81a902cd00ae0258036802f437c0274013908600361bb8ee7083a0142001c02b07d20e0c01380550a5e0dcc027800310960e8c3c1804102fa00340099013002d003602d87310e2a3b0c006405b80b60d02031c53b0a4600a202ac3db0e4e0c24341831b092a0792001c383009e0dcc1c080fb03e60e640da800323a203bc1c1805509ee053a015c383009d008e84c80230c86131c01580bb00e500ae7ae8023081a426432184c721e612f2011c0751eba102c84c857b081200ac011864b20ce0dcc4a584890eba18ca011cf5d213221748a38409008a00ac03180db01aa008c11981f080c7018c7ae840b09121302011c02309860a44074804e80c7013c0318075826e3ec2031c02b00c63d72039c40b097901c629d800a80af10ac02b4035885600d2018c42b0061001e21e800680df10bc003406d886e001a035c43f000d019e2d8800680cb074407e404180060102031c0bb0345017e05c800680b70ca4193800c808f011c5bc405990ba0142000c0010341015600089a680a700045c140518002086a027c001015d012e00091d6808b00046a940378002230a01ac0010a1d00c60008512805f000457d4029800234f2012c0011961006e0008d66802f00045a8401380022cf2008c00118bd00360008bbe800b3594000c013001a009410f87950e2e0004013812f04de0382000c0170ca200048e980248003002c00d800106ae005c01a81cd0a46004c10f879b0d3a001443d88bf101a046445e4001801600940178001048a08cc8398221002e00d410f87950e2e009c29180110052192c0224029806218ca008c0010442005c01a80110d9a00a2018c035000a0282017c001039a009c1098198805300d407b821f0f2a1c5c0138044802f005c012c00b0026003410f879320f21e54394801b004e148c6548c5700a62dea00bc0131086003407b82bc80270dcc01a87270026222c3418017003600943998137057200f48e440258026005c03840138e4e00d401380250002102c0098233048a210c31b805b0caa1e543a48717006d009600d8306802f006c1b98035039a005c31b83810052000c17186590f2641e438f88b5005e00940188f851e5500c600d8454805f006c9178105181d00a600d81cd057100964c8801b809203fc0c381c1006216bc10f802f004e15443ca87730ed200a41cf81970ca2006c02d804b10c617340528e05227611f4012402f8f2641e43ca87730052194400d80310b5e016c02785cd005e3812027c04f195900c60188029030e01440b28cab00be024a028c03101fe32ba018c3c500261bf43c990790f2a1da43288029003600c4027857510c637341fd822100f208b4813863724222de2027cd391a9e38f462d4031878a003400986fd0f3e0ed43c990790ca200a400d8299009e22e469c8c5b1bd6466473081b30a8615040618030809f004c37e879320f21e5439487170ed200a44318dcd07f6088403c822d009e178c098862909c603ec62c816916f9013e62e80531729012e10f87950e521c5c0028c5b16fe042c656404598b247d45be402fa276145c005402981fe0114025802f009e001489b8028809f013c022802f00a2) (ReplayFast.packedGroup 4 0xc0178009028a0144024800b008215243bd806300f201d400685310026077c2518091006d003e02080510092022c81385490a4601646a88d3300863c0482485f320810016003844100070144272800b0006047445140038036009c016804d000e003c224827509be1354028866909ca005413d8135050203ec001800b218e0024038805d0c0a00145bc8203204d00162a4807900f601b427f80cb000a14c42c59052801f1394334802d09be13540138051002a01340248369010a122405880cf021d001e0168007001e09d4014807d036200ec77191f900423c42003c02d00be01f403f8009003605143308051009e012400380770022089c04b401180a20024005801120ca417c0358f1e800f00e43308051009e0124004814f01ca3b8c04b800b000e14ec0188067116501fe02880490979017e00480510092026201cc0510092002400b802d010200e402f407d8cce00240388df90f7e01fa012c02d001200947cf89aa80df0c9c3d587ad0f621c5c22f83b5068248548ce4061805a00be01e802e80b314cc87a402f880a002400b8429005e016201ec4050012005c0ba842921321b240378058802f00b4025805300a200f40308059011a005c02a86e700fa138404484d5010e45fc12f923680fb012c0298051007a06bc02c80610dce)) (q (ReplayFast.packedGroup 3 0x1d946bc400780120014005800700b62202003c00300c2001a005c0050082000c00480530c46138426f86b9007a008c223803f208e3eec7878ff9006a02f40df8753005645ac90b4005800a002c00180530c46110426f400b8006014c0258028800f015c26f4001800600247d883f5000100160028007002e000c04a8568800f001400b800700c200a2003c01709ca01cc049400580b6023c02d902700820cf484f800b000a001c0c08183030a14ec00e90451fee41043d5871700d2007c0198159050e1a4a003c53b1fc1001602d800302fa011c07d805709c1000e004801b000a000c007800a8007006c0028007005a) (q (ReplayFast.packedGroup 1 0x5c0144001801a001400580010135001602a8009000a03c2006c009000a016c005805501e1002e0048005008a2fdc31f802716f235ec078802500de) (ReplayFast.packedGroup 0 0x1b00320004001805300960192000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34876 : (runProg 6 (evenMask 217) (s34876,get4 s34876 0) p34876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h63 h64 h79 h84 h92 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4199 u93 93),(R Z7483 u108 108),(R u1 Z5 1)⟩,⟨(R Z808 u79 79),Z4945,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1724,Z5479,Z1724,Z1724⟩,⟨Z2914,Z6092,Z2914,Z2914⟩⟩,⟨⟨Z269,(R Z4456 u117 117),Z269,Z269⟩,⟨Z1023,(R (R Z5032 u109 109) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5572 u51 51) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3305 126),Z6428,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z452,(R Z4704 u51 51),Z452,Z452⟩,⟨Z1206,(R Z5280 u51 51),Z1206,Z1206⟩,⟨Z2250,(R Z5676 u117 117),Z2250,Z2250⟩,⟨Z3521,(R Z6802 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z609,Z4832,Z609,Z609⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5370 u102 102),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2547 121),(R Z5803 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3828,Z7057,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,Z7572,(R u65 Z33 65)⟩,⟨Z864,Z4964,Z864,Z864⟩,⟨(R u99 Z1808 99),(R Z5500 u51 51),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2955 121),Z6176,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4503,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5054,Z1088,Z1088⟩,⟨Z2042,Z5596,Z2042,Z2042⟩,⟨Z3339,Z6512,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z486 106),Z4748,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1228,(R Z5305 u51 51),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5695,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3574,(R Z6876 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4854 u51 51) u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1547 u93 93),(R Z5403 u51 51),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5830 u51 51) u109 109),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3866,(R Z7184 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4308,Z7788,(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4984,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1845 99),(R Z5523 u93 93),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z3034 57),Z6252,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4547 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨(R Z2079 u102 102),(R Z5625 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3385,(R Z6660 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4792,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5328 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2418 63),(R (R Z5726 u102 102) u109 109),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3635,Z6934,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z713 7),(R Z4881 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5431,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5858 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3992,(R (R Z7288 u108 108) u116 116),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4380 u93 93) u102 102),(R (R Z7844 u108 108) u116 116),(R u84 Z187 84)⟩,⟨(R u84 Z948 84),(R (R Z5004 u102 102) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,(R (R Z5551 u93 93) u109 109),Z1897,Z1897⟩,⟨(R u126 Z3195 126),(R Z6336 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4636 u109 109) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5247 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5644 u51 51),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3445,(R Z6744 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R Z569 u28 28),(R Z4813 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1369 92),(R Z5348 u117 117),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2472,(R (R Z5745 u51 51) u102 102),Z2472,Z2472⟩,⟨Z3755,(R Z6990 u116 116),Z3755,Z3755⟩⟩,⟨⟨Z779,Z4924,Z779,Z779⟩,⟨Z1656,(R Z5450 u117 117),Z1656,Z1656⟩,⟨(R (R Z2872 u117 117) u127 127),Z6012,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4068 u93 93),Z7367,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4209 u102 102),Z7501,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),(R (R Z5484 u109 109) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2926 u116 116),Z6108,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z294,(R Z4469 u102 102),Z294,Z294⟩,⟨Z1044,(R Z5037 u51 51),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5578 u51 51) u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3320,(R Z6444 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z470 106),Z4724,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1213 84),(R (R Z5288 u109 109) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2260,(R Z5681 u109 109),Z2260,Z2260⟩,⟨Z3531,(R Z6835 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z621,(R Z4838 u102 102),Z621,Z621⟩,⟨Z1458,Z5384,Z1458,Z1458⟩,⟨Z2564,(R Z5811 u117 117),Z2564,Z2564⟩,⟨Z3833,Z7070,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4265,(R Z7641 u116 116),(R u1 Z37 1)⟩,⟨Z882,(R Z4970 u93 93),Z882,Z882⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5506,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2959 121),Z6192,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4524 u102 102) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5196,Z1105,Z1105⟩,⟨Z2053,(R Z5602 u102 102),Z2053,Z2053⟩,⟨Z3353,(R Z6528 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z503,(R Z4773 u102 102),Z503,Z503⟩,⟨(R u57 Z1242 57),Z5314,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5700 u51 51),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3591,Z6889,Z3591,Z3591⟩⟩,⟨⟨Z679,(R Z4868 u109 109),Z679,Z679⟩,⟨Z1558,Z5415,Z1558,Z1558⟩,⟨(R u99 Z2658 99),(R Z5838 u51 51),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3881,Z7203,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4320,(R Z7794 u116 116),(R u65 Z70 65)⟩,⟨Z908,Z4988,Z908,Z908⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5527 u51 51) u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z3058 121),(R Z6280 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4600,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5223 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5629 u109 109),Z2083,Z2083⟩,⟨Z3412,Z6680,Z3412,Z3412⟩⟩,⟨⟨Z546,Z4797,Z546,Z546⟩,⟨Z1322,(R Z5334 u93 93),Z1322,Z1322⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5730 u102 102) u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3665,Z6950,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),Z4886,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5869 u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R Z4017 u109 109),Z7298,(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4399 u93 93),(R (R Z7851 u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u67 67),(R (R Z5008 u102 102) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5556 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3203 126),Z6352,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4644 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R Z5654 u102 102),Z2196,Z2196⟩,⟨Z3470,Z6752,Z3470,Z3470⟩⟩,⟨⟨Z574,(R (R Z4818 u93 93) u109 109),Z574,Z574⟩,⟨Z1384,(R Z5355 u109 109),Z1384,Z1384⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5789 u109 109),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3776,Z7026,Z3776,Z3776⟩⟩,⟨⟨Z784,(R Z4929 u109 109),Z784,Z784⟩,⟨(R Z1680 u35 35),(R (R Z5456 u102 102) u109 109),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6028,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4092 u109 109),Z7405,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4221 u109 109),Z7511,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4955 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1758 106),(R Z5489 u51 51),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2930 u116 116),Z6124,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4480,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1072 u117 117),(R Z5042 u51 51),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5587 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3324,Z6472,Z3324,Z3324⟩⟩,⟨⟨Z477,Z4738,Z477,Z477⟩,⟨(R u84 Z1220 84),(R Z5293 u51 51),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2265 u42 42),(R Z5685 u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3548,Z6855,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4843,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5391 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5820 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3854,Z7095,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4272 u102 102),(R Z7676 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R Z4974 u51 51) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,(R (R Z5513 u93 93) u109 109),Z1831,Z1831⟩,⟨(R u121 Z2963 121),(R Z6220 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4531 u102 102),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1114,(R Z5203 u51 51),Z1114,Z1114⟩,⟨Z2062,(R Z5606 u102 102),Z2062,Z2062⟩,⟨Z3372,Z6584,Z3372,Z3372⟩⟩,⟨⟨Z517,(R Z4779 u51 51),Z517,Z517⟩,⟨(R u121 Z1265 121),(R Z5319 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2402,(R (R Z5717 u102 102) u109 109),Z2402,Z2402⟩,⟨Z3608,(R Z6913 u108 108),Z3608,Z3608⟩⟩,⟨⟨Z690,(R Z4872 u117 117),Z690,Z690⟩,⟨Z1565,(R Z5422 u93 93),Z1565,Z1565⟩,⟨Z2678,(R Z5844 u51 51),Z2678,Z2678⟩,⟨Z3886,(R Z7234 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4348,(R Z7810 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z4994 u109 109),Z917,Z917⟩,⟨Z1876,(R (R Z5533 u93 93) u102 102),Z1876,Z1876⟩,⟨Z3071,Z6296,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R Z4623 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R Z5232 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2105 u42 42),(R Z5634 u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3422,(R (R Z6696 u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4802 u102 102),Z551,Z551⟩,⟨(R Z1339 u122 122),(R Z5338 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2454,(R Z5735 u102 102),Z2454,Z2454⟩,⟨Z3716,Z6971,Z3716,Z3716⟩⟩,⟨⟨Z758,Z4891,Z758,Z758⟩,⟨(R u92 Z1637 92),Z5440,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2829,Z5968,Z2829,Z2829⟩,⟨(R Z4036 u117 117),(R Z7316 u108 108),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5022,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u46 Z1929 46),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6380,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4667,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5260 u102 102) u109 109),Z1182,Z1182⟩,⟨(R Z2214 u35 35),(R (R Z5658 u51 51) u102 102),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3493,(R Z6760 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4822 u93 93) u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1424 92),Z5360,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5793 u109 109),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3801,Z7037,Z3801,Z3801⟩⟩,⟨⟨Z799,Z4935,Z799,Z799⟩,⟨(R u65 Z1695 65),(R (R Z5460 u102 102) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2888,Z6048,Z2888,Z2888⟩,⟨Z4112,(R Z7442 u116 116),Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4232,(R Z7537 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1796 99),(R Z5494 u51 51),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u57 Z2946 57),Z6152,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4488,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R Z5048 u51 51),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R Z6488 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z482 106),(R Z4743 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1224,(R Z5299 u117 117),Z1224,Z1224⟩,⟨(R u46 Z2299 46),Z5690,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3566,(R Z6861 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z653,(R Z4850 u102 102),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5395 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5825 u109 109),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3861,Z7119,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4291,(R Z7723 u108 108),(R u65 Z62 65)⟩,⟨Z899,Z4979,Z899,Z899⟩,⟨Z1835,(R (R Z5517 u93 93) u117 117),Z1835,Z1835⟩,⟨(R u57 Z3021 57),Z6236,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4537 u102 102) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,Z5210,Z1123,Z1123⟩,⟨Z2075,(R Z5620 u51 51),Z2075,Z2075⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨Z523,Z4787,Z523,Z523⟩,⟨(R u121 Z1277 121),(R Z5323 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2411 63),(R (R Z5721 u102 102) u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3616,Z6920,Z3616,Z3616⟩⟩,⟨⟨(R Z703 u110 110),(R Z4877 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1574,(R (R Z5426 u51 51) u93 93),Z1574,Z1574⟩,⟨Z2735,(R (R Z5853 u51 51) u117 117),Z2735,Z2735⟩,⟨Z3984,Z7262,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4364,(R Z7837 u108 108),(R Z164 u20 20)⟩,⟨(R Z943 u51 51),(R Z4998 u117 117),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1885,(R (R (R Z5537 u51 51) u93 93) u102 102),Z1885,Z1885⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6316,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4631 u51 51) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z5239 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z5639 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3434,(R Z6712 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z559,(R Z4808 u51 51),Z559,Z559⟩,⟨(R Z1363 u28 28),(R Z5344 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2459,(R Z5740 u102 102),Z2459,Z2459⟩,⟨Z3742,(R Z6980 u116 116),Z3742,Z3742⟩⟩,⟨⟨Z771,(R Z4896 u51 51),Z771,Z771⟩,⟨(R u92 Z1644 92),(R Z5446 u109 109),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u63 Z2840 63),Z5984,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4044,Z7334,Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z259,Z4424,Z259,Z259⟩,⟨(R u84 Z1008 84),Z5026,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R (R Z5567 u51 51) u93 93),Z1977,Z1977⟩,⟨(R u126 Z3301 126),Z6400,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z436,Z4681,Z436,Z436⟩,⟨Z1198,(R Z5265 u102 102),Z1198,Z1198⟩,⟨(R Z2238 u108 108),(R Z5672 u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3503,Z6767,Z3503,Z3503⟩⟩,⟨⟨(R u92 Z589 92),(R Z4827 u102 102),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5366 u102 102),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u57 Z2524 57),(R Z5798 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3821,Z7047,Z3821,Z3821⟩⟩,⟨⟨Z804,Z4940,Z804,Z804⟩,⟨(R u65 Z1704 65),Z5475,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6068,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4192,(R Z7459 u116 116),Z4192,Z4192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4200 u93 93),(R (R Z7484 u108 108) u116 116),(R u1 Z6 1)⟩,⟨(R Z809 u79 79),Z4946,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1734 u42 42),(R Z5481 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2920,(R Z6096 u116 116),Z2920,Z2920⟩⟩,⟨⟨Z270,Z4459,Z270,Z270⟩,⟨Z1025,(R Z5033 u109 109),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),Z6432,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z454,(R Z4709 u117 117),Z454,Z454⟩,⟨(R Z1207 u20 20),Z5282,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2251,Z5677,Z2251,Z2251⟩,⟨Z3522,Z6806,Z3522,Z3522⟩⟩,⟨⟨Z615,(R Z4833 u51 51),Z615,Z615⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5371 u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2548 121),Z5804,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3829,Z7059,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4260 u93 93),(R Z7603 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z869,(R Z4966 u93 93),Z869,Z869⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5501 u51 51),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2956 121),Z6180,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4520 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5193,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2044,(R Z5599 u102 102),Z2044,Z2044⟩,⟨Z3341,Z6516,Z3341,Z3341⟩⟩,⟨⟨Z487,Z4749,Z487,Z487⟩,⟨Z1232,(R Z5307 u117 117),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5696,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3575,(R (R Z6879 u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R Z4855 u102 102) u117 117),Z663,Z663⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨(R u99 Z2651 99),(R (R Z5832 u109 109) u117 117),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3868,Z7190,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4313 u93 93),(R Z7789 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4985,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1848 99),(R (R Z5524 u93 93) u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z3046 121),Z6260,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4548 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R Z5218 u117 117),Z1128,Z1128⟩,⟨(R Z2080 u102 102),(R Z5626 u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3386,Z6664,Z3386,Z3386⟩⟩,⟨⟨(R Z543 u67 67),Z4793,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5329 u93 93) u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u63 Z2420 63),(R (R (R Z5727 u51 51) u102 102) u109 109),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3641,Z6937,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),Z4883,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5432 u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2809 126),(R (R Z5863 u51 51) u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3996 u93 93),Z7293,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4388 u93 93),(R Z7845 u108 108),(R Z189 u67 67)⟩,⟨(R u84 Z952 84),(R Z5005 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5552 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3197 126),Z6340,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4637 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),Z5249,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5645 u51 51),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3446,Z6748,Z3446,Z3446⟩⟩,⟨⟨(R Z571 u28 28),(R Z4814 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u92 Z1370 92),Z5349,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2489,(R (R Z5747 u102 102) u117 117),Z2489,Z2489⟩,⟨Z3756,(R Z7005 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z780,Z4925,Z780,Z780⟩,⟨(R u1 Z1666 1),Z5451,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6016 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4072,(R Z7384 u108 108),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4211 u102 102),Z7503,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4952 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1752 106),(R Z5485 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2927 u116 116),Z6112,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4472 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1046,(R Z5038 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R (R Z5579 u51 51) u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,Z6448,Z3321,Z3321⟩⟩,⟨⟨Z472,Z4734,Z472,Z472⟩,⟨(R u84 Z1215 84),(R Z5289 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,(R (R Z5682 u51 51) u109 109),Z2261,Z2261⟩,⟨Z3545,Z6838,Z3545,Z3545⟩⟩,⟨⟨Z623,Z4840,Z623,Z623⟩,⟨Z1461,(R Z5385 u51 51),Z1461,Z1461⟩,⟨Z2576,(R Z5817 u109 109),Z2576,Z2576⟩,⟨Z3835,Z7073,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4268,Z7654,(R u1 Z38 1)⟩,⟨Z884,(R (R Z4971 u93 93) u109 109),Z884,Z884⟩,⟨Z1818,(R Z5509 u93 93),Z1818,Z1818⟩,⟨(R u121 Z2960 121),Z6200,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4525 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R Z5197 u102 102),Z1107,Z1107⟩,⟨Z2054,(R (R Z5603 u51 51) u102 102),Z2054,Z2054⟩,⟨Z3355,Z6532,Z3355,Z3355⟩⟩,⟨⟨Z512,Z4775,Z512,Z512⟩,⟨(R u57 Z1245 57),Z5315,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5702 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3593,Z6892,Z3593,Z3593⟩⟩,⟨⟨Z680,Z4869,Z680,Z680⟩,⟨Z1559,(R Z5418 u93 93),Z1559,Z1559⟩,⟨(R u99 Z2659 99),Z5840,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3882,(R Z7211 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4328 u102 102),(R Z7796 u116 116),(R u65 Z71 65)⟩,⟨Z909,Z4989,Z909,Z909⟩,⟨Z1871,(R (R Z5528 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3059 121),Z6284,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4601 u51 51),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5224 u93 93) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5630 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,(R Z6684 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4799 u93 93),Z547,Z547⟩,⟨(R u92 Z1325 92),(R (R Z5335 u51 51) u93 93),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5732 u102 102),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3689,Z6953,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),Z4887,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z5956,Z2825,Z2825⟩,⟨(R Z4020 u109 109),(R Z7303 u108 108),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R Z5009 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,(R (R Z5559 u93 93) u109 109),Z1925,Z1925⟩,⟨(R u126 Z3208 126),Z6356,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4656 u51 51),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5253 u51 51),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u35 35),(R (R Z5655 u102 102) u109 109),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3471,Z6753,Z3471,Z3471⟩⟩,⟨⟨(R u92 Z575 92),(R Z4819 u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1393,Z5356,Z1393,Z1393⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5790 u109 109),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3778,(R Z7027 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z796,Z4930,Z796,Z796⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5457 u102 102),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2878,Z6036,Z2878,Z2878⟩,⟨(R Z4108 u117 117),Z7408,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4224 u109 109),Z7513,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4957,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u102 102),(R Z5490 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2939 57),Z6128,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4484 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5044,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z5589,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z6476,Z3325,Z3325⟩⟩,⟨⟨Z478,Z4739,Z478,Z478⟩,⟨(R u84 Z1221 84),Z5295,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2266 u42 42),Z5687,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3550,Z6858,Z3550,Z3550⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4844 u51 51),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5392 u51 51) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5821 u109 109),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3858,Z7107,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4284 u109 109),(R (R Z7683 u108 108) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z4975 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1832,(R Z5514 u93 93),Z1832,Z1832⟩,⟨(R (R u121 Z2964 121) u122 122),Z6224,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z334,(R Z4532 u102 102),Z334,Z334⟩,⟨Z1115,Z5205,Z1115,Z1115⟩,⟨Z2064,(R Z5617 u109 109),Z2064,Z2064⟩,⟨Z3373,(R Z6588 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z518,Z4782,Z518,Z518⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2404 63),(R Z5718 u102 102),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3613,Z6917,Z3613,Z3613⟩⟩,⟨⟨(R Z700 u110 110),Z4873,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u63 Z1566 63),(R (R Z5423 u93 93) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2680,(R Z5847 u117 117),Z2680,Z2680⟩,⟨(R Z3958 u117 117),(R Z7244 u108 108),(R Z3958 u117 117),(R Z3958 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4355 u117 117),(R Z7812 u108 108),Z141⟩,⟨(R Z938 u20 20),Z4995,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1877,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1877,Z1877⟩,⟨Z3079,Z6300,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z366 71),(R Z4624 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5635,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3425,(R Z6700 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z553,Z4804,Z553,Z553⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨(R u46 Z2455 46),(R Z5736 u102 102),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3725,Z6973,Z3725,Z3725⟩⟩,⟨⟨Z761,Z4892,Z761,Z761⟩,⟨(R u92 Z1638 92),Z5441,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u63 Z2833 63),Z5972,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4040,Z7320,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),Z5023,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1933 46),(R (R Z5563 u93 93) u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6384,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4668,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R Z5261 u102 102),Z1184,Z1184⟩,⟨(R u99 Z2226 99),(R (R Z5659 u102 102) u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3498,(R Z6762 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z583,(R Z4823 u93 93),Z583,Z583⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5361,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2507,(R Z5794 u109 109),Z2507,Z2507⟩,⟨Z3803,Z7038,Z3803,Z3803⟩⟩,⟨⟨Z800,Z4937,Z800,Z800⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5461 u102 102),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2897,Z6052,Z2897,Z2897⟩,⟨Z4113,Z7456,Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),Z7558,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4961 u51 51),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1797 99),(R Z5495 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2947 57),Z6160,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4492,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1077,(R Z5049 u51 51),Z1077,Z1077⟩,⟨Z2030,(R Z5593 u51 51),Z2030,Z2030⟩,⟨Z3333,Z6492,Z3333,Z3333⟩⟩,⟨⟨Z483,Z4744,Z483,Z483⟩,⟨(R u84 Z1225 84),Z5300,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2304 46),Z5691,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3568,(R Z6870 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z654,(R (R Z4851 u102 102) u109 109),Z654,Z654⟩,⟨(R u126 Z1544 126),Z5397,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5826 u109 109),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3862,(R Z7143 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4292,(R (R Z7728 u108 108) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R Z4980 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,(R Z5518 u93 93),Z1836,Z1836⟩,⟨(R u57 Z3022 57),Z6240,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4539 u102 102) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R Z5211 u102 102),Z1124,Z1124⟩,⟨Z2076,(R Z5621 u117 117),Z2076,Z2076⟩,⟨Z3380,Z6608,Z3380,Z3380⟩⟩,⟨⟨Z529,(R Z4788 u102 102),Z529,Z529⟩,⟨(R Z1282 u93 93),Z5324,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u63 Z2413 63),(R Z5722 u102 102),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3619,Z6921,Z3619,Z3619⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4878 u51 51) u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1584,(R (R Z5427 u93 93) u117 117),Z1584,Z1584⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5854 u51 51),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3985,(R Z7263 u116 116),Z3985,Z3985⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4371 u93 93),(R (R Z7838 u108 108) u116 116),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),Z4999,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1888,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1888,Z1888⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6320,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4632 u51 51) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5241,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z5640,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3437,(R Z6727 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z561,(R Z4809 u117 117),Z561,Z561⟩,⟨(R Z1364 u28 28),Z5345,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,(R Z5741 u102 102),Z2461,Z2461⟩,⟨Z3752,Z6983,Z3752,Z3752⟩⟩,⟨⟨Z772,(R Z4899 u117 117),Z772,Z772⟩,⟨(R u92 Z1649 92),Z5447,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2848 u51 51),Z5988,(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨Z4056,(R Z7349 u108 108),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z262,(R Z4428 u102 102),Z262,Z262⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5029 u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1981 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3302 126),Z6404,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,Z4683,Z440,Z440⟩,⟨Z1202,(R Z5266 u102 102),Z1202,Z1202⟩,⟨Z2247,Z5673,Z2247,Z2247⟩,⟨Z3505,(R Z6775 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z594 u108 108),Z4829,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1432 92),(R Z5367 u102 102),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u121 Z2535 121),Z5799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,(R Z7049 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R Z805 u79 79),(R Z4941 u102 102),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1712,(R Z5476 u51 51),Z1712,Z1712⟩,⟨(R (R Z2904 u54 54) u64 64),Z6072,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4195,(R Z7475 u108 108),Z4195,Z4195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4204,(R Z7486 u116 116),(R u1 Z7 1)⟩,⟨Z811,(R Z4947 u51 51),Z811,Z811⟩,⟨(R u106 Z1740 106),(R Z5482 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2924,Z6100,Z2924,Z2924⟩⟩,⟨⟨Z272,Z4460,Z272,Z272⟩,⟨Z1032,(R Z5034 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5574 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R Z6436 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z461,(R Z4712 u117 117),Z461,Z461⟩,⟨(R u84 Z1209 84),(R Z5285 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,Z5678,Z2252,Z2252⟩,⟨Z3524,Z6818,Z3524,Z3524⟩⟩,⟨⟨Z618,(R Z4834 u117 117),Z618,Z618⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5382 u109 109),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2556 u117 117),(R (R Z5807 u51 51) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3830,Z7062,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,Z4263,(R (R Z7628 u108 108) u116 116),Z35⟩,⟨Z873,(R Z4967 u93 93),Z873,Z873⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5503 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2957 121),Z6184,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4521 u102 102) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5194 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2047,(R (R Z5600 u102 102) u109 109),Z2047,Z2047⟩,⟨Z3351,(R Z6520 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z493,Z4768,Z493,Z493⟩,⟨Z1235,(R Z5308 u117 117),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5698 u51 51) u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3579,Z6884,Z3579,Z3579⟩⟩,⟨⟨(R u46 Z665 46),(R Z4856 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1554,(R Z5409 u51 51),Z1554,Z1554⟩,⟨(R u99 Z2655 99),(R (R Z5833 u109 109) u117 117),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3875,(R Z7198 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4316 u93 93),(R Z7791 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),(R Z4986 u51 51),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1851 99),(R Z5525 u93 93),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z3047 121),Z6272,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4589 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨Z2081,(R (R Z5627 u51 51) u109 109),Z2081,Z2081⟩,⟨Z3388,(R Z6668 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4794 u51 51),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5332 u93 93) u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R (R (R Z5728 u102 102) u109 109) u117 117),Z2423,Z2423⟩,⟨Z3661,(R Z6942 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z4884 u51 51),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨(R u126 Z2813 126),(R (R Z5864 u51 51) u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4004,Z7295,Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4392 u93 93) u109 109),(R Z7846 u116 116),Z194⟩,⟨Z958,(R Z5006 u102 102),Z958,Z958⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5553 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3199 126),(R Z6344 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4640 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5250 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5647 u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3447,Z6749,Z3447,Z3447⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4815 u93 93) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1372 92),(R Z5352 u102 102),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2490,(R (R Z5748 u102 102) u117 117),Z2490,Z2490⟩,⟨Z3763,(R Z7007 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z782,(R Z4926 u102 102),Z782,Z782⟩,⟨(R u1 Z1668 1),Z5452,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6020,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4080 u102 102),(R Z7388 u108 108),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4212 u102 102),Z7506,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4953,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1753 106),(R Z5486 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2928,Z6116,Z2928,Z2928⟩⟩,⟨⟨(R Z296 u102 102),Z4477,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1047,Z5039,Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R Z5581 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3322,Z6452,Z3322,Z3322⟩⟩,⟨⟨(R u106 Z473 106),Z4735,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1217,(R Z5290 u109 109),Z1217,Z1217⟩,⟨Z2262,(R (R Z5683 u109 109) u117 117),Z2262,Z2262⟩,⟨Z3546,(R Z6852 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z625,(R Z4841 u109 109),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z5387,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5818 u51 51) u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3837,(R Z7078 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4269 u102 102),(R Z7658 u116 116),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z4972 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,(R (R Z5510 u93 93) u102 102),Z1829,Z1829⟩,⟨(R u121 Z2961 121),Z6212,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4527 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5200 u109 109),Z1108,Z1108⟩,⟨Z2055,(R (R Z5604 u102 102) u117 117),Z2055,Z2055⟩,⟨Z3357,Z6572,Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4776 u109 109),Z514,Z514⟩,⟨(R u57 Z1248 57),(R Z5316 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5703 u117 117),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3594,(R Z6897 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z683,Z4870,Z683,Z683⟩,⟨(R u63 Z1560 63),(R Z5419 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2661 u116 116),Z5841,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3883,(R Z7225 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4340 u109 109),(R Z7808 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,(R Z4991 u102 102),Z910,Z910⟩,⟨Z1873,(R Z5529 u93 93),Z1873,Z1873⟩,⟨(R u121 Z3060 121),(R Z6288 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4604 u51 51),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z5632,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,Z6688,Z3415,Z3415⟩⟩,⟨⟨Z548,Z4800,Z548,Z548⟩,⟨(R u92 Z1326 92),(R (R Z5336 u93 93) u117 117),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5733 u51 51) u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3696,(R Z6957 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),(R Z4889 u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5438 u51 51),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2827 63),Z5960,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4024,Z7308,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4405 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5010 u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u46 Z1926 46),(R (R Z5560 u93 93) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6360,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4660 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5254 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z5656 u102 102),Z2212,Z2212⟩,⟨Z3472,Z6755,Z3472,Z3472⟩⟩,⟨⟨Z577,(R Z4820 u93 93),Z577,Z577⟩,⟨(R u92 Z1421 92),Z5357,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5791 u51 51) u109 109),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3780,Z7030,Z3780,Z3780⟩⟩,⟨⟨Z797,(R Z4932 u51 51),Z797,Z797⟩,⟨(R u65 Z1692 65),(R Z5458 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2884,Z6040,Z2884,Z2884⟩,⟨Z4109,(R Z7419 u108 108),Z4109,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4225,Z7516,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4958 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1793 99),Z5491,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u57 Z2941 57),Z6136,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4485,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5045,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5590 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3326,(R Z6480 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z479 106),(R Z4740 u102 102),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨(R u46 Z2296 46),(R Z5688 u51 51),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3563,(R Z6859 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4846,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u126 Z1539 126),(R (R Z5393 u109 109) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2596,(R (R Z5823 u51 51) u109 109),Z2596,Z2596⟩,⟨Z3859,Z7109,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4285,(R Z7703 u116 116),(R u1 Z44 1)⟩,⟨Z895,(R Z4976 u93 93),Z895,Z895⟩,⟨Z1833,(R Z5515 u93 93),Z1833,Z1833⟩,⟨Z3018,(R Z6228 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4535 u51 51) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R Z5208 u93 93),Z1119,Z1119⟩,⟨Z2073,Z5618,Z2073,Z2073⟩,⟨Z3375,Z6592,Z3375,Z3375⟩⟩,⟨⟨Z519,(R Z4785 u93 93),Z519,Z519⟩,⟨(R u121 Z1271 121),Z5321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2407 63),(R Z5719 u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3614,Z6918,Z3614,Z3614⟩⟩,⟨⟨(R Z701 u110 110),Z4874,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u63 Z1569 63),(R Z5424 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2683,(R Z5848 u117 117),Z2683,Z2683⟩,⟨Z3966,(R Z7246 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4356 u117 117),(R (R Z7813 u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R (R Z940 u20 20) u51 51),Z4996,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1879,(R (R Z5535 u93 93) u102 102),Z1879,Z1879⟩,⟨(R (R Z3092 u58 58) u64 64),Z6304,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4627 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5236 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5636,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3427,(R Z6704 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z555,(R Z4805 u109 109),Z555,Z555⟩,⟨Z1355,(R Z5341 u102 102),Z1355,Z1355⟩,⟨(R u46 Z2456 46),(R (R Z5738 u51 51) u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3727,Z6976,Z3727,Z3727⟩⟩,⟨⟨Z764,(R (R Z4894 u51 51) u117 117),Z764,Z764⟩,⟨Z1640,(R Z5443 u102 102),Z1640,Z1640⟩,⟨(R u63 Z2834 63),Z5976,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z4041,(R Z7328 u108 108),Z4041,Z4041⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5024 u51 51),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1937,(R (R Z5564 u93 93) u109 109),Z1937,Z1937⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6392,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4676 u51 51),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R Z5262 u102 102),Z1196,Z1196⟩,⟨(R u99 Z2232 99),(R Z5660 u102 102),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3500,Z6763,Z3500,Z3500⟩⟩,⟨⟨(R u92 Z584 92),(R Z4824 u93 93),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5364 u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u57 Z2512 57),Z5796,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3805,Z7041,Z3805,Z3805⟩⟩,⟨⟨Z802,(R Z4938 u93 93),Z802,Z802⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5473 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6056,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4115,(R Z7457 u108 108),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4244,(R Z7561 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4962 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1799 99),Z5496,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4493 u51 51),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R Z5051 u117 117),Z1079,Z1079⟩,⟨Z2031,(R Z5594 u117 117),Z2031,Z2031⟩,⟨Z3335,Z6500,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z484 106),Z4745,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1226 84),(R (R Z5303 u51 51) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2308,(R Z5693 u51 51),Z2308,Z2308⟩,⟨Z3570,(R Z6874 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u46 Z656 46),(R Z4852 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1545 126),(R Z5398 u51 51),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z5828 u51 51) u109 109) u117 117),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3863,(R (R Z7168 u108 108) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4300 u117 117),(R Z7785 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z4982,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R Z5519 u93 93),Z1837,Z1837⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6244,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4540 u102 102) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,Z5213,Z1125,Z1125⟩,⟨(R Z2077 u102 102),Z5622,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3382,Z6628,Z3382,Z3382⟩⟩,⟨⟨Z535,Z4790,Z535,Z535⟩,⟨Z1288,Z5325,Z1288,Z1288⟩,⟨(R u63 Z2415 63),(R Z5723 u102 102),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3620,Z6923,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4879 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5428 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5855 u51 51),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3987,(R Z7283 u108 108),Z3987,Z3987⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4372 u93 93),(R Z7839 u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z945 84),Z5000,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,(R (R Z5539 u93 93) u102 102),Z1893,Z1893⟩,⟨(R u92 Z3104 92),Z6328,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z387,(R (R Z4633 u109 109) u117 117),Z387,Z387⟩,⟨(R u71 Z1161 71),(R Z5243 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2171 106),Z5641,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3439,Z6731,Z3439,Z3439⟩⟩,⟨⟨Z564,Z4810,Z564,Z564⟩,⟨(R Z1365 u28 28),Z5346,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,(R (R (R Z5743 u51 51) u102 102) u117 117),Z2463,Z2463⟩,⟨Z3753,Z6984,Z3753,Z3753⟩⟩,⟨⟨Z774,Z4901,Z774,Z774⟩,⟨(R u92 Z1650 92),Z5448,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2857,Z5996,Z2857,Z2857⟩,⟨Z4060,(R Z7351 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z267,(R Z4440 u109 109),Z267,Z267⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5030 u109 109),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1986 7),(R Z5569 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3303 126),Z6408,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z443,Z4684,Z443,Z443⟩,⟨(R Z1203 u20 20),(R Z5277 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2248,Z5674,Z2248,Z2248⟩,⟨Z3517,(R Z6789 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z599,(R Z4830 u109 109),Z599,Z599⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5368 u51 51) u102 102),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2541 121),Z5800,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3826,Z7054,Z3826,Z3826⟩⟩,⟨⟨(R Z806 u79 79),Z4943,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1715,(R Z5477 u117 117),Z1715,Z1715⟩,⟨Z2908,Z6080,Z2908,Z2908⟩,⟨Z4196,Z7476,Z4196,Z4196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4208,Z7489,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4949,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R (R Z5483 u51 51) u109 109),Z1741,Z1741⟩,⟨(R Z2925 u116 116),Z6104,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z290,Z4464,Z290,Z290⟩,⟨Z1038,Z5036,Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R (R Z5577 u51 51) u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z6440,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u42 42),(R Z4716 u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1212,(R Z5286 u109 109),Z1212,Z1212⟩,⟨Z2259,(R Z5680 u109 109),Z2259,Z2259⟩,⟨Z3528,Z6830,Z3528,Z3528⟩⟩,⟨⟨Z620,Z4836,Z620,Z620⟩,⟨(R u92 Z1443 92),Z5383,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2560,(R Z5808 u51 51),Z2560,Z2560⟩,⟨Z3832,(R Z7064 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,Z7634,(R u1 Z36 1)⟩,⟨Z881,(R (R Z4968 u93 93) u102 102),Z881,Z881⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5504 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2958 121),Z6188,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4523 u102 102) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5195,Z1103,Z1103⟩,⟨Z2052,(R Z5601 u102 102),Z2052,Z2052⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨Z499,Z4772,Z499,Z499⟩,⟨(R u57 Z1239 57),(R Z5313 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5699 u51 51),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3589,Z6885,Z3589,Z3589⟩⟩,⟨⟨(R u46 Z667 46),(R Z4857 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u63 Z1557 63),(R Z5410 u51 51),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u99 Z2656 99),(R Z5835 u109 109),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3880,(R Z7200 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4319,(R (R Z7792 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z907,(R Z4987 u117 117),Z907,Z907⟩,⟨Z1857,(R Z5526 u93 93),Z1857,Z1857⟩,⟨(R u121 Z3048 121),Z6276,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4592 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5222 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u102 102),(R (R Z5628 u109 109) u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3390,Z6672,Z3390,Z3390⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4796,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u92 Z1317 92),(R Z5333 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2432,(R (R Z5729 u102 102) u109 109),Z2432,Z2432⟩,⟨Z3663,Z6947,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z4885 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5435 u109 109),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z5866 u51 51),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4008 u102 102),Z7296,(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4396 u93 93),(R (R Z7849 u108 108) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,(R (R Z5007 u51 51) u102 102),Z961,Z961⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5554 u51 51) u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3201 126),Z6348,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4643 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z5648 u117 117),Z2189,Z2189⟩,⟨Z3469,Z6750,Z3469,Z3469⟩⟩,⟨⟨Z573,(R Z4817 u93 93),Z573,Z573⟩,⟨(R u92 Z1373 92),Z5354,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2500,(R Z5750 u102 102),Z2500,Z2500⟩,⟨Z3775,Z7022,Z3775,Z3775⟩⟩,⟨⟨Z783,Z4928,Z783,Z783⟩,⟨(R u1 Z1677 1),(R Z5455 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2876 u127 127),(R Z6024 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4088,(R (R Z7393 u108 108) u116 116),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R Z7510 u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4954,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5488,Z1754,Z1754⟩,⟨(R Z2929 u116 116),Z6120,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z297 u102 102),Z4479,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5582 u93 93) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3323,Z6460,Z3323,Z3323⟩⟩,⟨⟨(R u106 Z476 106),(R Z4737 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1219 84),Z5292,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2263 u42 42),(R Z5684 u109 109),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3547,(R Z6854 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4842,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5390 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5819 u109 109) u117 117),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3841,Z7083,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4271 u102 102),Z7659,(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4973 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1830,(R Z5512 u93 93),Z1830,Z1830⟩,⟨(R u121 Z2962 121),Z6216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4528 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,Z5202,Z1109,Z1109⟩,⟨Z2061,(R Z5605 u102 102),Z2061,Z2061⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩,⟨⟨Z515,Z4778,Z515,Z515⟩,⟨(R u57 Z1254 57),Z5318,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z5705,Z2401,Z2401⟩,⟨Z3596,Z6901,Z3596,Z3596⟩⟩,⟨⟨Z689,(R Z4871 u51 51),Z689,Z689⟩,⟨Z1564,(R (R Z5420 u93 93) u102 102),Z1564,Z1564⟩,⟨Z2677,(R (R Z5843 u51 51) u117 117),Z2677,Z2677⟩,⟨Z3884,Z7232,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4344,Z7809,(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z4993,Z915,Z915⟩,⟨Z1874,(R Z5530 u93 93),Z1874,Z1874⟩,⟨(R Z3069 u127 127),Z6292,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4621 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z5633 u51 51),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3417,(R Z6692 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z550,Z4801,Z550,Z550⟩,⟨(R u92 Z1328 92),(R Z5337 u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5734 u102 102) u117 117),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3703,(R Z6967 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u7 Z725 7),(R Z4890 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1633 92),(R Z5439 u117 117),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2828,Z5964,Z2828,Z2828⟩,⟨Z4028,Z7309,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),(R Z5021 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,(R (R (R Z5561 u51 51) u93 93) u109 109),Z1928,Z1928⟩,⟨(R u63 Z3231 63),Z6368,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4665,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R Z5259 u102 102),Z1177,Z1177⟩,⟨(R Z2213 u35 35),(R Z5657 u102 102),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3473,Z6758,Z3473,Z3473⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4821 u51 51) u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5358 u51 51),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2504 u110 110),(R (R Z5792 u109 109) u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3783,(R (R Z7032 u108 108) u116 116),Z3783,Z3783⟩⟩,⟨⟨Z798,Z4934,Z798,Z798⟩,⟨(R u65 Z1694 65),(R (R Z5459 u51 51) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2885,Z6044,Z2885,Z2885⟩,⟨Z4111,(R Z7430 u108 108),Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4228,(R Z7520 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1794 99),Z5492,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u57 Z2945 57),Z6148,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4487,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5047 u51 51) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5591,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3327,Z6484,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z481 106),Z4742,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1223,(R Z5298 u51 51),Z1223,Z1223⟩,⟨(R u46 Z2297 46),(R Z5689 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3564,Z6860,Z3564,Z3564⟩⟩,⟨⟨Z652,Z4847,Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5394 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2605,(R (R Z5824 u109 109) u117 117),Z2605,Z2605⟩,⟨Z3860,(R Z7114 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4287,(R Z7719 u108 108),(R u1 Z45 1)⟩,⟨Z897,(R Z4977 u93 93),Z897,Z897⟩,⟨Z1834,(R (R Z5516 u51 51) u93 93),Z1834,Z1834⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6232,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4536 u51 51) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5209,Z1121,Z1121⟩,⟨Z2074,Z5619,Z2074,Z2074⟩,⟨Z3376,(R Z6596 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z522,Z4786,Z522,Z522⟩,⟨(R u121 Z1276 121),(R Z5322 u51 51),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2409 63),(R (R Z5720 u51 51) u102 102),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3615,Z6919,Z3615,Z3615⟩⟩,⟨⟨(R Z702 u110 110),(R Z4876 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1571 63),(R Z5425 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2732,Z5850,Z2732,Z2732⟩,⟨Z3976,(R Z7261 u108 108),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z163,Z4360,(R Z7833 u108 108),Z163⟩,⟨(R (R Z942 u20 20) u51 51),(R Z4997 u51 51),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1883,(R (R Z5536 u93 93) u102 102),Z1883,Z1883⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6308,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4628 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5238,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5638 u51 51),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3428,Z6708,Z3428,Z3428⟩⟩,⟨⟨Z557,Z4807,Z557,Z557⟩,⟨Z1358,Z5343,Z1358,Z1358⟩,⟨(R u46 Z2458 46),(R (R Z5739 u102 102) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3732,(R Z6978 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z770,(R Z4895 u51 51),Z770,Z770⟩,⟨(R u92 Z1643 92),Z5445,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u63 Z2839 63),Z5980,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4043,Z7332,Z4043,Z4043⟩⟩⟩,⟨⟨⟨Z247,(R Z4416 u93 93),Z247,Z247⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5025 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u46 Z1942 46),(R Z5566 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6396 u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4679 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5263 u51 51) u102 102),Z1197,Z1197⟩,⟨(R u99 Z2233 99),(R Z5661 u102 102),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3501,Z6765,Z3501,Z3501⟩⟩,⟨⟨(R u92 Z586 92),Z4826,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5365 u102 102) u109 109),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2515 57),(R Z5797 u51 51),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3806,Z7044,Z3806,Z3806⟩⟩,⟨⟨Z803,Z4939,Z803,Z803⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5474,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6060,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4116,Z7458,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4248,(R (R Z7562 u108 108) u116 116),(R u65 Z32 65)⟩,⟨Z859,Z4963,Z859,Z859⟩,⟨(R u99 Z1805 99),(R (R Z5499 u51 51) u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2954 121),Z6172,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4501,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5052 u117 117),Z1082,Z1082⟩,⟨Z2041,Z5595,Z2041,Z2041⟩,⟨Z3337,Z6504,Z3337,Z3337⟩⟩,⟨⟨(R u106 Z485 106),(R Z4746 u51 51),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1227 84),(R Z5304 u51 51),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R Z5694 u117 117),Z2310,Z2310⟩,⟨Z3572,Z6875,Z3572,Z3572⟩⟩,⟨⟨Z657,(R Z4853 u102 102),Z657,Z657⟩,⟨(R u126 Z1546 126),Z5400,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2611 u122 122),(R (R Z5829 u51 51) u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3864,Z7176,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4304,(R Z7787 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),(R Z4983 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1838,(R (R Z5521 u93 93) u102 102),Z1838,Z1838⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6248,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4544 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,(R Z5214 u109 109),Z1126,Z1126⟩,⟨(R Z2078 u102 102),Z5623,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3384,Z6656,Z3384,Z3384⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4791 u109 109),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5327 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2417 63),(R (R Z5725 u102 102) u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3629,(R Z6928 u108 108),Z3629,Z3629⟩⟩,⟨⟨(R u7 Z710 7),(R Z4880 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5429 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5857 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3988,Z7284,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4375 u93 93),(R Z7843 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z947 84),(R Z5003 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1895,(R (R Z5540 u93 93) u102 102),Z1895,Z1895⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6332,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4635 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5643 u51 51) u117 117),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,Z6733,Z3443,Z3443⟩⟩,⟨⟨(R Z567 u28 28),Z4811,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u92 Z1368 92),(R Z5347 u51 51),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u46 Z2467 46),(R (R Z5744 u51 51) u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3754,(R Z6988 u108 108),Z3754,Z3754⟩⟩,⟨⟨Z777,(R Z4923 u93 93),Z777,Z777⟩,⟨Z1652,(R Z5449 u51 51),Z1652,Z1652⟩,⟨Z2858,Z6008,Z2858,Z2858⟩,⟨Z4064,(R Z7366 u108 108),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z268,Z4448,Z268,Z268⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5031 u51 51) u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z5570 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3304 126),Z6416,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z446,(R (R Z4696 u51 51) u117 117),Z446,Z446⟩,⟨(R Z1205 u20 20),Z5279,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2249,(R Z5675 u51 51),Z2249,Z2249⟩,⟨Z3519,(R Z6791 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z602,Z4831,Z602,Z602⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5369 u102 102) u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2542 121),(R Z5802 u51 51),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3827,Z7056,Z3827,Z3827⟩⟩,⟨⟨(R Z807 u79 79),(R Z4944 u109 109),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1718,Z5478,Z1718,Z1718⟩,⟨Z2913,Z6084,Z2913,Z2913⟩,⟨(R Z4197 u93 93),(R Z7481 u116 116),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34876 ok34876)
