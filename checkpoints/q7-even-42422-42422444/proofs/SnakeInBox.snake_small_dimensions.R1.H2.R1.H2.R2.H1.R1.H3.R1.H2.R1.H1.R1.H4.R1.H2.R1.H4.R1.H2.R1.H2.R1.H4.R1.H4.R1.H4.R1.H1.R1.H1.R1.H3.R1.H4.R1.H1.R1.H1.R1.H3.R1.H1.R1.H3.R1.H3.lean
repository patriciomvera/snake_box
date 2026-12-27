import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053942377691824182) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 1035926877187506228) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 8634112177562782056544) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 11140726822) (lf 679987) (lf 679987))) (node (node (lf 13490135177) (lf 125351037141003) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 8043744286519220420662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882073) (lf 16845553686) (lf 66526426882073) (lf 66526426882073)) (lf 3162371)) (node (node (lf 14161207443) (lf 83568521330712) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1080990361923141690) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690018385) (lf 134701986218032) (lf 53332690018385) (lf 53332690018385)) (lf 3375413)) (node (node (lf 50031738740763) (lf 7379562415175108132908) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026930679425286276) (lf 8486529204579442917448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 74772159971336) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 1138823) (lf 126450682773515) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 8855446060660679245876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901350691461298454544) (lf 1130485978969063432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 118759067680816) (lf 1728691) (lf 1728691))) (node (node (lf 1206988890263601156) (lf 1117012562409111559) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702699) (lf 8855473083357955145782) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930391) (lf 137999044624410) (lf 136904298930391) (lf 136904298930391)) (lf 3178765)) (node (node (lf 12147925125) (lf 900803493995544600) (lf 12147925125) (lf 12147925125)) (node (lf 1414162721943142426) (lf 1008911876090396736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 16846274670) (lf 7181459523) (lf 7181459523)) (lf 3547567)) (node (node (lf 87971266199692) (lf 9150548925446248644652) (lf 87971266199692) (lf 87971266199692)) (node (lf 48933166964745) (lf 1035947767908483156) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 675621312663830548) (lf 16175177963) (lf 16175177963)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 105562445086784) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 981884780365168694) (lf 96768164659336) (lf 96768164659336)) (node (lf 5704818709) (lf 1130488178260787212) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 122060286967896) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 1117018061242564708) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1026930672914726970) (lf 11879702701) (lf 11879702701)) (node (lf 6376087627) (lf 1130534359092019232) (lf 6376087627) (lf 6376087627)) (lf 3227927)) (node (node (lf 963870386017198214) (lf 8412679151501408124952) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130525565817438282) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 53328528793625) (lf 8486322028001467220020) (lf 53328528793625) (lf 53328528793625)) (node (lf 118760746287240) (lf 1117024657037197396) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076833871) (lf 10066903062) (lf 61030076833871) (lf 61030076833871)) (lf 1116976279532273688))) (node (node (node (lf 73735) (lf 1116998269764829248) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 135804653068439) (lf 16845537300) (lf 135804653068439) (lf 135804653068439)) (lf 2105589)) (node (node (lf 10805715085) (lf 6715425574329711493144) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1080981565829988410) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 137999850012710) (lf 53332690034775) (lf 53332690034775)) (lf 3178789)) (node (node (lf 84122774184073) (lf 8634112137980363456536) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 1008916274136907848) (lf 14161584323) (lf 14161584323)) (node (lf 130857387704486) (lf 87970057289736) (lf 130857387704486) (lf 130857387704486)) (lf 3391845)) (node (node (lf 123708011454617) (lf 8412580087702768582708) (lf 123708011454617) (lf 123708011454617)) (node (lf 129206509461699) (lf 8486511200076538052698) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 10737991712) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 100059450884107)))) (node (node (node (node (lf 155659) (lf 105557411708939) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 8043744285419708792884) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 9150639026026098540640) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 972868784883367974) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 131950724382804) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 8412697182392592056374) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 137998776270870) (lf 66526426865737) (lf 66526426865737)) (lf 3260675)) (node (node (lf 1220629) (lf 1026904284635545624) (lf 1220629) (lf 1220629)) (node (lf 1098981675319459988) (lf 1117024657037197370) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 141302345490649) (lf 16443277380) (lf 141302345490649) (lf 141302345490649)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 8486367059599694495788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 972852292208951304) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249))) (node (node (node (lf 1204363) (lf 128652189450298) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 8855464075059188760628) (lf 12282290339) (lf 12282290339)) (node (lf 5704933443) (lf 1130494775062216712) (lf 5704933443) (lf 5704933443)) (node (lf 2007221) (lf 13153910852) (lf 2007221) (lf 2007221))) (node (node (lf 1155205) (lf 1026943867054456843) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 963875879145439290) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043033) (lf 1130525562596212762) (lf 136903762043033) (lf 136903762043033)) (lf 3293453)) (node (node (lf 47832447000599) (lf 8486403077401597247512) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 1080969471202066496) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1130522266879852612) (lf 15369789635) (lf 15369789635)) (lf 3342661)) (node (node (lf 103364831641740) (lf 8412724198492798189612) (lf 103364831641740) (lf 103364831641740)) (node (lf 44535120437257) (lf 1035951066443415636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 91269397528596) (lf 16175177957) (lf 16175177957)) (lf 83566776221707))) (node (node (node (lf 4630814725) (lf 1008911876090232839) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1053942375476838454) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 16442818572) (lf 52232775720983) (lf 52232775720983)) (node (lf 1117028512710705334) (lf 972885277557702724) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187857) (lf 1117019160485757030) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 117653516222522) (lf 16174686383) (lf 16174686383)) (node (lf 52232909840411) (lf 16845668388) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 13745439023113) (lf 8265123213309972791320) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197630113) (lf 8855446067257749012544) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099004218327990436) (lf 1103503968992739416) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673)) (node (node (lf 10625612834976808763408) (lf 900818886352912436) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979639883) (lf 8855419057754612645974) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090855) (lf 130851950936086) (lf 132507192090855) (lf 132507192090855)) (lf 1035922479140667403))) (node (node (node (lf 1122439) (lf 963880280480464968) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621101206) (lf 137998642053140) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2007229)) (node (node (lf 11879587985) (lf 8264952076524132401176) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 1053962166686400570) (lf 12282405043) (lf 12282405043)) (node (lf 6376054863) (lf 16845717546) (lf 6376054863) (lf 6376054863)) (lf 3227943)) (node (node (lf 119307280507017) (lf 9150666008041444212760) (lf 119307280507017) (lf 119307280507017)) (node (lf 1017928978064244931) (lf 1117002666804412488) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7584145509) (lf 91268592222216) (lf 7584145509) (lf 7584145509)) (lf 3309929)) (node (node (lf 2617548835) (lf 9150449850652492824628) (lf 2617548835) (lf 2617548835)) (node (lf 15906463885) (lf 8855464095949909688410) (lf 15906463885) (lf 15906463885)) (node (lf 62129856716849) (lf 91270471270436) (lf 62129856716849) (lf 62129856716849)) (lf 864791193341919286)))) (node (node (node (node (lf 548883) (lf 9328820282) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 9150548929844295155764) (lf 12148121765) (lf 12148121765)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 8781442906086034505770) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1008923970718318603) (lf 1269899) (lf 1269899)) (node (lf 401455) (lf 9150566945342316298294) (lf 401455) (lf 401455)) (node (lf 53332287234073) (lf 1130491477735243802) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 46732801122309) (lf 1116976278525132824) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968320663) (lf 8265042170506912530496) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668568) (lf 16845979722) (lf 140752589668568) (lf 140752589668568)) (lf 3440955)) (node (node (lf 10805797005) (lf 9150485875051465343020) (lf 10805797005) (lf 10805797005)) (node (lf 44535120453701) (lf 981902372551442516) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 90169349013516) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 1597587) (lf 136347495383051) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 9150620987438333214772) (lf 15503646887) (lf 15503646887)) (node (lf 14430134467) (lf 137997836664840) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 14496235590) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 1080987065200279648) (lf 647199) (lf 647199)) (node (lf 62125695688749) (lf 1035933474257109050) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903761928345) (lf 1130496975696117792) (lf 136903761928345) (lf 136903761928345)) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 963853888913047576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532539) (lf 8486466149786613104704) (lf 532539) (lf 532539)) (node (lf 15504007331) (lf 16844980294) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 6375612447) (lf 8855473077860397006892) (lf 6375612447) (lf 6375612447)) (node (lf 5973352521) (lf 1053967664244621396) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 122055723565076) (lf 15906676909) (lf 15906676909)) (lf 900803497418096664))) (node (node (node (lf 13221568645) (lf 1026926277485690944) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 864791189650931766) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151126) (lf 1130534357749841932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477940) (lf 130849266335814) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5435957261) (lf 1117024658043895920) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 126450682986554) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868874) (lf 1130534359360454692) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277083)) (node (node (lf 48929945346057) (lf 8412724187497681911832) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620096835744) (lf 9150611986836148224064) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751)) (lf 3539285)) (node (node (lf 10625756967207516176400) (lf 1035926877187293236) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 12175328519692063694858) (lf 8855446079352376918102) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192058031) (lf 8781415875692177211418) (lf 132507192058031) (lf 132507192058031)) (lf 864790093561856052))) (node (node (node (lf 9739988966106397196292) (lf 1035937874518523976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 8855337975369133785142) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (lf 210014640652382)) (node (node (lf 1812111379) (lf 9150395792063801491480) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1035951066443415610) (lf 12282388627) (lf 12282388627)) (node (lf 123710025162959) (lf 138000118448170) (lf 123710025162959) (lf 123710025162959)) (lf 3309867)) (node (node (lf 119307817394313) (lf 819749695819005996) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953940559313576148996) (lf 8855401035659521736776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145481) (lf 9127378952) (lf 7584145481) (lf 7584145481)) (lf 3441003)) (node (node (lf 11476967587) (lf 8412616116499787612212) (lf 11476967587) (lf 11476967587)) (node (lf 15839346828) (lf 9150621008329054142554) (lf 15839346828) (lf 15839346828)) (node (lf 140753663541484) (lf 118758262374436) (lf 140753663541484) (lf 140753663541484)) (lf 100061195714571)))) (node (node (node (node (lf 1138821) (lf 123154362794042) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 9150566944242804670516) (lf 15369412773) (lf 15369412773)) (node (lf 53331750363153) (lf 9150639029324633423974) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056403) (lf 8781532978078582079530) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 1026940571136852058) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 8855446061760190873654) (lf 7449468971) (lf 7449468971)) (node (lf 103971162662587912732344344) (lf 1130500273828397082) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227913)) (node (node (lf 12147925139) (lf 8412580072309605793816) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 8855337980866691924032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859683) (lf 16846094424) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 10805747853) (lf 1026915279752036396) (lf 10805747853) (lf 10805747853)) (node (lf 48933703852103) (lf 1080981565829988436) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234498218) (lf 96766418878476) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 900825483422728203) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 864791188308705334) (lf 11208532105) (lf 11208532105)) (node (lf 5704933445) (lf 1130525561388253192) (lf 5704933445) (lf 5704933445)) (node (lf 974903) (lf 130855440597066) (lf 974903) (lf 974903))) (node (node (lf 1433745) (lf 1080989262411497479) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 109956800512058) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1117012018962432152) (lf 137999447277600) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195157)) (node (node (lf 118209782145171) (lf 1080947480969510936) (lf 118209782145171) (lf 118209782145171)) (node (lf 483383) (lf 8265123235300205346880) (lf 483383) (lf 483383)) (node (lf 1876069) (lf 138003608223814) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 253975) (lf 7379517383576880857140) (lf 253975) (lf 253975)) (node (lf 119310502109321) (lf 1080990361923141716) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211051) (lf 87970996813846) (lf 7584211051) (lf 7584211051)) (lf 1026904284635267083))) (node (node (node (lf 11074183301) (lf 1053947875249963072) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 8412580088802280210486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804653084887) (lf 1130494775867523092) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056411) (lf 8781650096957661364312) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 774702704428941336) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 981902372551442490) (lf 16174817457) (lf 16174817457)) (node (lf 794715) (lf 16845684774) (lf 794715) (lf 794715)) (lf 3211553)) (node (node (lf 48930482233353) (lf 8486529178191163850776) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 9150639008433912496192) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 8191029983444245594120) (lf 131407143526567) (lf 131407143526567)) (lf 3211615)) (node (node (lf 12953329809) (lf 7379562419573154644020) (lf 12953329809) (lf 12953329809)) (node (lf 15772278987) (lf 9150611998930776129622) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796782) (lf 8781559990880253329434) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1053941277911760948))) (node (node (node (lf 13490004101) (lf 1117002668079775816) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059301) (lf 1026920777310175286) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769431) (lf 1130496975025029142) (lf 66526963769431) (lf 66526963769431)) (lf 17248952545)) (node (node (lf 12013707411) (lf 8486322012608304431128) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 1035953265466703930) (lf 169328347856916) (lf 169328347856916)) (node (lf 123160269373646) (lf 16845766704) (lf 123160269373646) (lf 123160269373646)) (lf 3522861)) (node (node (lf 972861642219094152) (lf 94563637608492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15369576645) (lf 9150566955237920948296) (lf 15369576645) (lf 15369576645)) (node (lf 8121000009) (lf 130851011411976) (lf 8121000009) (lf 8121000009)) (lf 3309935)) (node (node (lf 12013887651) (lf 9150485879449511854132) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 140753663541424) (lf 96768163708966) (lf 140753663541424) (lf 140753663541424)) (lf 1008906381418037302))))) (node (node (node (node (node (lf 155653) (lf 1080963975456096310) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 1053941275965423668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 118758396592166) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7379382255801213173892) (lf 125353654517844) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 8486466144289054965814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332425) (lf 134700241305622) (lf 53332287332425) (lf 53332287332425)) (lf 3187075)) (node (node (lf 12013756563) (lf 963853888912834584) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574676) (lf 1117019159478976570) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332689952801) (lf 138000521101360) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 10404224882845061103626) (lf 864785692092792876) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 56630687899719) (lf 8855464086054305038408) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 972852292208869384) (lf 61030076604459) (lf 61030076604459)) (lf 3424627))) (node (node (node (lf 1204359) (lf 126453166161978) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078722576) (lf 1130488177992351752) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9224480056518695862450) (lf 130853695766576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 1117012563684425818) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 9150666024534118629430) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509721) (lf 1130514567479771162) (lf 123709622509721) (lf 123709622509721)) (lf 3195149)) (node (node (lf 810731505810817156) (lf 7896107267041817853976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559221) (lf 1026926274868314176) (lf 12953559221) (lf 12953559221)) (node (lf 7181459491) (lf 134703328313412) (lf 7181459491) (lf 7181459491)) (lf 3178821)) (node (node (lf 103364831690900) (lf 8265123224305089069100) (lf 103364831690900) (lf 103364831690900)) (node (lf 4899528713) (lf 1080983764853276756) (lf 4899528713) (lf 4899528713)) (node (lf 15906726117) (lf 7969669061156398088212) (lf 15906726117) (lf 15906726117)) (lf 774702701744422923))) (node (node (node (lf 4630618117) (lf 963875882433953856) (lf 4630618117) (lf 4630618117)) (node (lf 11141415048) (lf 1008906378532044854) (lf 11141415048) (lf 11141415048)) (node (lf 12544182333624451366932) (lf 1130494775330652172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 130856380121176) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695879) (lf 1053968763756265483) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 1035937872303685690) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087579) (lf 1130494776941264932) (lf 6376087579) (lf 6376087579)) (lf 3277079)) (node (node (lf 963870385950048390) (lf 8486466127796380549144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362477601) (lf 8412724209487914467392) (lf 4362477601) (lf 4362477601)) (node (lf 130307497435301) (lf 1130534361910591562) (lf 130307497435301) (lf 130307497435301)) (lf 3244369)) (node (node (lf 35736342700049) (lf 8633895980591412068404) (lf 35736342700049) (lf 35736342700049)) (node (lf 14497161352) (lf 8265123247394833252438) (lf 14497161352) (lf 14497161352)) (node (lf 7449927759) (lf 10066984982) (lf 7449927759) (lf 7449927759)) (lf 1116976279800709144))) (node (node (node (lf 188423) (lf 1116998268757737483) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 900819986669961270) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568621101266) (lf 134700107087892) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105581)) (node (node (lf 11879456909) (lf 7084360455804573614104) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1117010363385823290) (lf 3959857203) (lf 3959857203)) (node (lf 6510338139) (lf 1130525563401519142) (lf 6510338139) (lf 6510338139)) (lf 3227941)) (node (node (lf 119307280507029) (lf 8855473066865280729112) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235326147) (lf 1026930672914825288) (lf 15235326147) (lf 15235326147)) (node (lf 135255434215590) (lf 7969714090555602108424) (lf 135255434215590) (lf 135255434215590)) (lf 3457381)) (node (node (lf 123708011454609) (lf 8486367063997741006900) (lf 123708011454609) (lf 123708011454609)) (node (lf 129207314800843) (lf 8634085152666482901082) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 10738073632) (lf 1974385) (lf 1974385)) (lf 100064886734902)))) (node (node (node (node (lf 286731) (lf 105562444922938) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 8265105214304626065460) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 999890383050244134) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 136348770959444) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8486484158687564480566) (lf 1433647) (lf 1433647)) (node (lf 48933972287513) (lf 1103500666028621846) (lf 48933972287513) (lf 48933972287513)) (lf 3293443)) (node (node (lf 29138736029715) (lf 1035911484024504344) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 900825484228100160) (lf 1499191) (lf 1499191)) (node (lf 123710025179297) (lf 2007110) (lf 123710025179297) (lf 123710025179297)) (lf 3359031)) (node (node (lf 14698111123) (lf 9150449846254446313516) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 8191327221019652587528) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633))) (node (node (node (lf 1335435) (lf 131948912001035) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 9150611980239078457396) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 1026943869671735392) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 981890277923356730) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 1130534358689366042) (lf 136904298930377) (lf 136904298930377)) (lf 3326221)) (node (node (lf 84022336846697872777953286) (lf 8633977029991542095896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548469) (lf 1116998268757901376) (lf 1548469) (lf 1548469)) (node (lf 15369789603) (lf 1130534361507938372) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 2214846491) (lf 8486511174787770613804) (lf 2214846491) (lf 2214846491)) (node (lf 5973286981) (lf 1080987063388209236) (lf 5973286981) (lf 5973286981)) (node (lf 1974509) (lf 96766955749396) (lf 1974509) (lf 1974509)) (lf 864774695634010119))) (node (node (node (lf 9463472261) (lf 1008911878707740736) (lf 9463472261) (lf 9463472261)) (node (lf 58826892337187) (lf 1080963973643714614) (lf 58826892337187) (lf 58826892337187)) (node (lf 48934106488855) (lf 137998105100300) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 972885277557784644) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 119852807913530) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 137999715713060) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 48929945346069) (lf 8486484142194890063896) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115489988768) (lf 9150593972437638709312) (lf 106115489988768) (lf 106115489988768)) (node (lf 9003074083391570215076) (lf 1130525566756962392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375445)) (node (node (lf 10625756950164884619280) (lf 98961684119604) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979607107) (lf 9150566962934502342742) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090831) (lf 972859988790345750) (lf 132507192090831) (lf 132507192090831)) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 981894678989979720) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 8412616117599299239990) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1108007568553951382) (lf 1130525562193559572) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1941693)) (node (node (lf 792721505079361672) (lf 8412526029114077249560) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12148170915) (lf 1080983764853276730) (lf 12148170915) (lf 12148170915)) (node (lf 105784551419033653416149022) (lf 1130511270018580522) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711)) (node (node (lf 88520954912905) (lf 819749694074175532) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 8265105225299742343240) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 93467615510536) (lf 8121016421) (lf 8121016421)) (lf 3342697)) (node (node (lf 2885984291) (lf 900818887158333492) (lf 2885984291) (lf 2885984291)) (node (lf 15906414733) (lf 9150612001129799385178) (lf 15906414733) (lf 15906414733)) (node (lf 7583965233) (lf 93469494558756) (lf 7583965233) (lf 7583965233)) (lf 900819990092513334)))) (node (node (node (node (lf 548899) (lf 117657073008698) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 8265123228703135580212) (lf 11611185285) (lf 11611185285)) (node (lf 130856783569098) (lf 8855491123045232099428) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023635) (lf 11409080362) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1035945571099918422) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 8412724203990356328502) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 1130493676758532122) (lf 66526963769369) (lf 66526963769369)) (lf 3383707)) (node (node (lf 10182981044251920580612) (lf 7379562404179991855128) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617260679318) (lf 8412616123096857378880) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709958062240) (lf 2007120) (lf 123709958062240) (lf 123709958062240)) (lf 3473723)) (node (node (lf 12684894363) (lf 963864884029325356) (lf 12684894363) (lf 12684894363)) (node (lf 48933166964805) (lf 1008923970718318676) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 91268860657676) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 1597603) (lf 136348770959418) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 8855491096656953032756) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 1130514566271811592) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 14898937926) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 1053947873035026490) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117015867454570696) (lf 1130500274231050272) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260687)) (node (node (lf 100615582834835) (lf 1008889885857841176) (lf 100615582834835) (lf 100615582834835)) (node (lf 532535) (lf 8634040102376557953088) (lf 532535) (lf 532535)) (node (lf 15772442819) (lf 134704670638150) (lf 15772442819) (lf 15772442819)) (lf 3293511)) (node (node (lf 2080595991) (lf 9150620983040286703660) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 1080989262411497556) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941677) (lf 130851816718356) (lf 1941677) (lf 1941677)) (lf 83571944095768))) (node (node (node (lf 10000375941) (lf 1035933476472012864) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 7896071254737473241142) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511405016791359471638) (lf 1130485979774369812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708437720) (lf 999917870841004102) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 1117024658312331376) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 128649974677562) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868826) (lf 1130496976098770982) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293467)) (node (node (lf 18143619751945) (lf 8486511163792654336024) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441808032) (lf 8634112159970596012096) (lf 140750441808032) (lf 140750441808032)) (node (lf 7449927719) (lf 7969660047360073564168) (lf 7449927719) (lf 7449927719)) (lf 3359063)) (node (node (lf 10805780625) (lf 1053941275965210676) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 9150593984532266614870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 118757591285786) (lf 131407411994831) (lf 131407411994831)) (lf 864790088797028363))) (node (node (node (lf 79791760533807327459983364) (lf 1035937872303685643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882133) (lf 1130491477466808342) (lf 66526426882133) (lf 66526426882133)) (lf 17249018097)) (node (node (lf 1812127763) (lf 819738698957897752) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 1053965465221333050) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245099727) (lf 1130525563669954602) (lf 122610245099727) (lf 122610245099727)) (lf 3375405)) (node (node (lf 720660063086346376) (lf 8264961094718503436332) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13490495683) (lf 9150548940839411433544) (lf 13490495683) (lf 13490495683)) (node (lf 8121016393) (lf 9127460872) (lf 8121016393) (lf 8121016393)) (lf 3457387)) (node (node (lf 12013838499) (lf 8486403092794760036404) (lf 12013838499) (lf 12013838499)) (node (lf 129755929673868) (lf 8855491117547673960538) (lf 129755929673868) (lf 129755929673868)) (node (lf 1153054011731837104) (lf 93469628776486) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 100064886947894)))) (node (node (node (node (lf 1204357) (lf 123154631229498) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 8412724202890844700724) (lf 15369281669) (lf 15369281669)) (node (lf 12396716473473078771784) (lf 9150666050922397696102) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056371) (lf 1071950177185087530) (lf 2056371) (lf 2056371))) (node (node (lf 1206973497100812292) (lf 1035947770123173978) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 385063) (lf 9150593966940080570422) (lf 385063) (lf 385063)) (node (lf 103972048137830297584074776) (lf 16442933274) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260681)) (node (node (lf 10268876933) (lf 8486367048604578218008) (lf 10268876933) (lf 10268876933)) (node (lf 135252212498582) (lf 9150485886046581620800) (lf 135252212498582) (lf 135252212498582)) (node (lf 6913040483) (lf 16443490398) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 12684894357) (lf 1035922479140995116) (lf 12684894357) (lf 12684894357)) (node (lf 5436416071) (lf 1117010363385823316) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234301610) (lf 9395814412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 900825487919087680) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 900819985864540214) (lf 11879637129) (lf 11879637129)) (node (lf 5704933397) (lf 1130534357481406472) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 14496235600) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 1080989263955099748) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 963880277192015930) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9150593986187843141784) (lf 1130514567882424352) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3227925)) (node (node (lf 819738705199775878) (lf 1116976278525345816) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 483375) (lf 8412697187890150195264) (lf 483375) (lf 483375)) (node (lf 6778806309) (lf 134706147213382) (lf 6778806309) (lf 6778806309)) (lf 3293515)) (node (node (lf 6375596055) (lf 819754093865517108) (lf 6375596055) (lf 6375596055)) (node (lf 14497161412) (lf 1117019159478976596) (lf 14497161412) (lf 14497161412)) (node (lf 7584211047) (lf 7969714098252183502870) (lf 7584211047) (lf 7584211047)) (lf 1080947482513244184))) (node (node (node (lf 13221666949) (lf 1080969472745799744) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 8486367065097252634678) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122610110881943) (lf 1130496974890811412) (lf 122610110881943) (lf 122610110881943)) (lf 2105595)) (node (node (lf 5436088337) (lf 7895981166252251250712) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 1008923970718318650) (lf 16174686353) (lf 16174686353)) (node (lf 745557) (lf 1130511269750145062) (lf 745557) (lf 745557)) (lf 3244321)) (node (node (lf 10330573015638421454868) (lf 8634103130781108699160) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033730115) (lf 9150666030031676768320) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 6125012661583527231496) (lf 135805726941351) (lf 135805726941351)) (lf 3244383)) (node (node (lf 15100813457) (lf 864790090139303988) (lf 15100813457) (lf 15100813457)) (node (lf 14698504387) (lf 8855473100950141190230) (lf 14698504387) (lf 14698504387)) (node (lf 8855513644349823500462) (lf 8781650062872800903194) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1053941278180196404))) (node (node (node (lf 10268844169) (lf 117656804573268) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 1035927976699134006) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348761) (lf 1103478675795738646) (lf 53332287348761) (lf 53332287348761)) (lf 17248952513)) (node (node (lf 14161191059) (lf 8855256894083166552088) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1080989262411497530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269340878) (lf 134701986136112) (lf 123160269340878) (lf 123160269340878)) (lf 3178801)) (node (node (lf 972865490711134344) (lf 981879282807029804) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13490495621) (lf 8486511190180933402696) (lf 13490495621) (lf 13490495621)) (node (lf 8121098313) (lf 882780298453483528) (lf 8121098313) (lf 8121098313)) (lf 3408241)) (node (node (lf 15235113123) (lf 981883680853753908) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 8634103170363527299168) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525040) (lf 107763280150566) (lf 140753663525040) (lf 140753663525040)) (lf 1026920777309929483))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1080962874132299828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 122056931524646) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 126452897726548) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 8855401025763917086774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769429) (lf 137998776188950) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 14161240211) (lf 981868287690752024) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 1080992560946430010) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510223393) (lf 1130525564072607792) (lf 6510223393) (lf 6510223393)) (lf 3424565)) (node (node (lf 10404368998033136959498) (lf 7896071249239915102252) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687883331) (lf 9150611991234194735176) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 999873890375745544) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619))) (node (node (node (lf 1335431) (lf 128651921014842) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 8486529193584326639668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 8191327243009885143088) (lf 2040053) (lf 2040053))) (node (node (lf 11611021453) (lf 1026943867054456839) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 900825483422728250) (lf 16040468655) (lf 16040468655)) (node (lf 136903762043081) (lf 137999044706330) (lf 136903762043081) (lf 136903762043081)) (lf 3244301)) (node (node (lf 1237015) (lf 8265042148516679974936) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1035933474257272896) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 138001863196740) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 103364831690892) (lf 8855419034664868462636) (lf 103364831690892) (lf 103364831690892)) (node (lf 48933703852101) (lf 1117012562409111636) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941739) (lf 87970862596116) (lf 1941739) (lf 1941739)) (lf 819738704125280280))) (node (node (node (lf 2483200005) (lf 963875882702389312) (lf 2483200005) (lf 2483200005)) (node (lf 11812520072) (lf 1026920777309962294) (lf 11812520072) (lf 11812520072)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 130856782774366) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 1080990363466727526) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 1080973869248479290) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586635) (lf 1130500274499485732) (lf 6107586635) (lf 6107586635)) (lf 3293463)) (node (node (lf 1253401) (lf 8855401009271242670104) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 8486511185782886891584) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260036) (lf 138003608223824) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260753)) (node (node (lf 53328528744465) (lf 8855256909476329340980) (lf 53328528744465) (lf 53328528744465)) (node (lf 118760746287240) (lf 8412697199984778100822) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449927727) (lf 118757322850326) (lf 7449927727) (lf 7449927727)) (lf 94561892663307))) (node (node (node (lf 319495) (lf 1116998270033264704) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7896107283534492270646) (lf 26941055131661) (lf 26941055131661)) (node (lf 999917878962176150) (lf 137998641971220) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105533)) (node (node (lf 10805715081) (lf 7379508360984463310872) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 1008926169741606970) (lf 3557187619) (lf 3557187619)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135)) (lf 3162407)) (node (node (lf 88520954929289) (lf 9150620972045170425880) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 1035937872303784008) (lf 14161633475) (lf 14161633475)) (node (lf 135255904018598) (lf 8191075019440519381000) (lf 135255904018598) (lf 135255904018598)) (lf 3539301)) (node (node (lf 1008911880453030032) (lf 8633941016587685855284) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8634058124478159274122) (lf 8855446081551400173658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211025) (lf 118757993938976) (lf 7584211025) (lf 7584211025)) (lf 864791193073483830)))) (node (node (node (node (lf 548875) (lf 9060384826) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8634040095779488186420) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 8634112179761805312100) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 8781623047872106397734) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 981902375571374166) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8634058111277509328950) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865689) (lf 1130525562327777302) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 46732801122323) (lf 1053925882802421784) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691307031) (lf 7896107289032050409536) (lf 3691307031) (lf 3691307031)) (node (lf 141302345490593) (lf 2056262) (lf 141302345490593) (lf 141302345490593)) (lf 3359035)) (node (node (lf 119857170497674) (lf 8486403088396713525292) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217821735768159698950) (lf 8855491107652069310536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245347) (lf 8781650052977196253192) (lf 131407546245347) (lf 131407546245347)) (lf 3449251))) (node (node (node (lf 1597579) (lf 131950724382778) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 8634112153373526245428) (lf 12282355879) (lf 12282355879)) (node (lf 5839151171) (lf 16442785800) (lf 5839151171) (lf 5839151171)) (node (lf 991351) (lf 130855037943876) (lf 991351) (lf 991351))) (node (node (lf 1417357) (lf 1035951068658057312) (lf 1417357) (lf 1417357)) (node (lf 1450033) (lf 1008911876090232890) (lf 1450033) (lf 1450033)) (node (lf 123709622395033) (lf 1130493677161185312) (lf 123709622395033) (lf 123709622395033)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 8855337958876459368472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548461) (lf 8043744292016778559552) (lf 1548461) (lf 1548461)) (node (lf 15772475619) (lf 138002265882694) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 2214846487) (lf 8855446056262632734764) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 1117015860944044116) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 9932767252) (lf 16175177901) (lf 16175177901)) (lf 864774700399067160))) (node (node (node (lf 10000343173) (lf 1008911878976176192) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1116992771199549494) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 1130514566540247052) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 118753162035270) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 123151745450042) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 1130514568150859812) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 18143619768329) (lf 8855419023669752184856) (lf 18143619768329) (lf 18143619768329)) (node (lf 140750441906352) (lf 8486529200181396406336) (lf 140750441906352) (lf 140750441906352)) (node (lf 1099008066820014244) (lf 1103512765085892696) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391829)) (node (node (lf 10625756967207516225552) (lf 1008905279020417076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175256455500754599946) (lf 8412724221582542372950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090799) (lf 6125039693076896153626) (lf 132507192090799) (lf 132507192090799)) (lf 819754091852234763))) (node (node (node (lf 1368199) (lf 1008916276754251848) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 8486403093894271664182) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1777753) (lf 1103512760522489876) (lf 1777753) (lf 1777753)) (lf 1153058959936815292)) (node (node (lf 1204243) (lf 8486313005409049673752) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1117012562409111610) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195735) (lf 138000118366250) (lf 123710025195735) (lf 123710025195735)) (lf 3309863)) (node (node (lf 119307817394325) (lf 7084369473998944649260) (lf 119307817394325) (lf 119307817394325)) (node (lf 55531042054213) (lf 8412679177889687191624) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040457) (lf 765686708141637640) (lf 6913040457) (lf 6913040457)) (lf 3359083)) (node (node (lf 2886000675) (lf 8043681235024925491252) (lf 2886000675) (lf 2886000675)) (node (lf 15839346884) (lf 8634112174264247173210) (lf 15839346884) (lf 15839346884)) (node (lf 1657386792661942320) (lf 8781415881189735350308) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 900819990360948790)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807700491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8634058110177997701172) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192783) (lf 9150666049822886068324) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023603) (lf 118758665027626) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 1035945568885194763) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 8486511180285328752694) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 1130494776270176282) (lf 66526426767385) (lf 66526426767385)) (lf 3178761)) (node (node (lf 10268876947) (lf 864774696976515096) (lf 10268876947) (lf 10268876947)) (node (lf 135252212596902) (lf 8486403099391829803072) (lf 135252212596902) (lf 135252212596902)) (node (lf 140752589668512) (lf 2056272) (lf 140752589668512) (lf 140752589668512)) (lf 3244351)) (node (node (lf 10403094669) (lf 981879282807242796) (lf 10403094669) (lf 10403094669)) (node (lf 4899528773) (lf 1026938369496236116) (lf 4899528773) (lf 4899528773)) (node (lf 129207851638955) (lf 93467883945996) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 900825483422728199) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9150639001836842729524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 137997836746760) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 15972810822) (lf 974951) (lf 974951))) (node (node (lf 1187979) (lf 1035953267681312868) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 1080969471201902650) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008925627905540248) (lf 16442982432) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293455)) (node (node (lf 118207768879251) (lf 1026904284635758616) (lf 118207768879251) (lf 118207768879251)) (node (lf 532527) (lf 8855401031261475225664) (lf 532527) (lf 532527)) (node (lf 15772442787) (lf 138003205521478) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 253979) (lf 9150666019036560490540) (lf 253979) (lf 253979)) (node (lf 5436416009) (lf 1117018059967332436) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 6125012669280108625942) (lf 1957999) (lf 1957999)) (lf 1008889888475185176))) (node (node (node (lf 11074117765) (lf 1035933474257109003) (lf 11074117765) (lf 11074117765)) (node (lf 129204361715875) (lf 8043645207327418089526) (lf 129204361715875) (lf 129204361715875)) (node (lf 122610110882003) (lf 1130491477332590612) (lf 122610110882003) (lf 122610110882003)) (node (lf 140754200461528) (lf 1071975465952673862) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3288473609) (lf 774702702684110872) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 131948912214074) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331803290) (lf 1130500274633703462) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326235)) (node (node (lf 48930482233365) (lf 8855446045267516456984) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620096835744) (lf 8855473088855513284672) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 6912794663) (lf 82472499068936) (lf 6912794663) (lf 6912794663)) (lf 3227993)) (node (node (lf 12953329817) (lf 1080962874132086836) (lf 12953329817) (lf 12953329817)) (node (lf 13893198019) (lf 8486529212276024311894) (lf 13893198019) (lf 13893198019)) (node (lf 131407411994799) (lf 130852219371546) (lf 131407411994799) (lf 131407411994799)) (lf 1008905281637974068))) (node (node (node (lf 9740205138888510980100) (lf 1080973870792310856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 981884780365381686) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603545) (lf 1130493676490096662) (lf 48934106603545) (lf 48934106603545)) (lf 17249018081)) (node (node (lf 10134659219) (lf 7084369463003828371480) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1080987063388209210) (lf 1482805) (lf 1482805)) (node (lf 1008928926708973774) (lf 1130534359763107882) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440941)) (node (node (lf 7969714099905612644488) (lf 864785690750566444) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907571876035) (lf 8486484168583169130568) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121098341) (lf 118756383326216) (lf 8121098341) (lf 8121098341)) (lf 3539307)) (node (node (lf 15235063971) (lf 8633977045384704884788) (lf 15235063971) (lf 15235063971)) (node (lf 15839297676) (lf 9150639022727563657306) (lf 15839297676) (lf 15839297676)) (node (lf 132507124990128) (lf 765703200816054310) (lf 132507124990128) (lf 132507124990128)) (lf 963870385144250422)))) (node (node (node (node (lf 1335429) (lf 125351036928011) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 8486511179185817124916) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396644407632502259728) (lf 9150666053121420951658) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 8781559999676346351658) (lf 1859795) (lf 1859795))) (node (node (lf 9887652990688889487364) (lf 1035947767908483083) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 103972048137830297449857048) (lf 16845586458) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293449)) (node (node (lf 12147957909) (lf 8855301930079440338968) (lf 12147957909) (lf 12147957909)) (node (lf 1107986125593821334) (lf 963875879145603136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181475939) (lf 16846143582) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 12684894349) (lf 1080958476085788716) (lf 12684894349) (lf 12684894349)) (node (lf 44535120453641) (lf 1008926169741606996) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224435015574619766954) (lf 118756651761676) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 105562176651328) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 100061195747382) (lf 11879620745) (lf 11879620745)) (node (lf 5973385237) (lf 1130484879725854732) (lf 5973385237) (lf 5973385237)) (node (lf 16712130791) (lf 14898937936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1080989262411497483) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 981894675969933370) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1117015867454455960) (lf 137999447359520) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162391)) (node (node (lf 963853893275631750) (lf 8043744270026546003992) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483359) (lf 8486484164185122619456) (lf 483359) (lf 483359)) (node (lf 6778560549) (lf 138004682096710) (lf 6778560549) (lf 6778560549)) (lf 3342667)) (node (node (lf 778271) (lf 8264961099116549947444) (lf 778271) (lf 778271)) (node (lf 118760746287240) (lf 1080992560946430036) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856897071) (lf 8191075027137100775446) (lf 62129856897071) (lf 62129856897071)) (lf 1080947480969019403))) (node (node (node (lf 13221798021) (lf 1080969473014235200) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 8633941017687197483062) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 135804250415255) (lf 1130500273425743892) (lf 135804250415255) (lf 135804250415255)) (lf 2056429)) (node (node (lf 5436219409) (lf 8855211858086892765208) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 1026938369496236090) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794709) (lf 137999849930790) (lf 794709) (lf 794709)) (lf 3277089)) (node (node (lf 10330573011789929414664) (lf 8855464059666025971736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5033746499) (lf 963880277192114248) (lf 5033746499) (lf 5033746499)) (node (lf 135255904018658) (lf 8191047997842755108872) (lf 135255904018658) (lf 135255904018658)) (lf 3277151)) (node (node (lf 15101075617) (lf 7896071253637961613364) (lf 15101075617) (lf 15101075617)) (node (lf 15772246211) (lf 9150666042126304673878) (lf 15772246211) (lf 15772246211)) (node (lf 1080995317913600174) (lf 91270202834976) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1116991672963498036))) (node (node (node (lf 110511187435657) (lf 123154362794068) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 1080963973643927606) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (lf 17248821441)) (node (node (lf 10403111059) (lf 864774695634288664) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 1117018059967332410) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610177982670) (lf 138000521019440) (lf 122610177982670) (lf 122610177982670)) (lf 3260721)) (node (node (lf 972865490711117960) (lf 1008900880973905964) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125907571875973) (lf 8855446071655795523656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621357445350457416) (lf 882780299124572168) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 1008905279020630068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 8855464099248444571744) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 11140644902) (lf 811091) (lf 811091)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 548869) (lf 105562176487482) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1116991671688134708) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 8855491120846208843872) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 130853024677926) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 126450682986507) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 8265123229802647207990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 1130514567211335702) (lf 53332287332377) (lf 53332287332377)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 1008889885857628184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1117021358502264890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287299617) (lf 1130534360165761072) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 10404369013426501148682) (lf 8265006130714777223212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 98530627489893313900199942) (lf 8634112164368642523208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 8191264170624869285896) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375481))) (node (node (node (lf 1597575) (lf 128649974464523) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8634103146174271488052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8781650074967428808752) (lf 2007269) (lf 2007269))) (node (node (lf 11610988677) (lf 1026943869403299936) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 105558753935418) (lf 11745452199) (lf 11745452199)) (node (lf 119311441666201) (lf 1130522264061280282) (lf 119311441666201) (lf 119311441666201)) (lf 3260685)) (node (node (lf 30238650343447) (lf 8412616101106624823320) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581245) (lf 1053947873035190336) (lf 1581245) (lf 1581245)) (node (lf 15772459235) (lf 138001863278660) (lf 15772459235) (lf 15772459235)) (lf 3227973)) (node (node (lf 103364428988556) (lf 9150566939844758159404) (lf 103364428988556) (lf 103364428988556)) (node (lf 5436416069) (lf 1026943867054456916) (lf 5436416069) (lf 5436416069)) (node (lf 15906726061) (lf 7969714097152671875092) (lf 15906726061) (lf 15906726061)) (lf 819738704393715736))) (node (node (node (lf 4630683653) (lf 981890281211904064) (lf 4630683653) (lf 4630683653)) (node (lf 11812503688) (lf 1035927976698921014) (lf 11812503688) (lf 11812503688)) (node (lf 52232775721031) (lf 1130500272888872972) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 107757508804676) (lf 16577650871) (lf 16577650871))) (node (node (lf 927837190414745734) (lf 1080990361923141643) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953460911) (lf 1117002666804314170) (lf 12953460911) (lf 12953460911)) (node (lf 6107521051) (lf 16443015204) (lf 6107521051) (lf 6107521051)) (lf 3326231)) (node (node (lf 18143619768341) (lf 9150548914451132366872) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557105825) (lf 8634085138372831739968) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260004) (lf 138004682096720) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293521)) (node (node (lf 53330676293657) (lf 864790088797077556) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 8486484176279750525014) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 122055857782806) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567328596012))) (node (node (node (lf 581639) (lf 109960223162440) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 8043681236124437119030) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108004270019068054) (lf 1130514567077117972) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2007277)) (node (node (lf 11879456905) (lf 810731501447970840) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 1035947767908483130) (lf 3557187603) (lf 3557187603)) (node (lf 6376087639) (lf 1130500274902138922) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 119307817394327) (lf 9150638986443679940632) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235375299) (lf 1080973869248577608) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 6272640657369000624136) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178857)) (node (node (lf 1335331) (lf 8855301945472603127860) (lf 1335331) (lf 1335331)) (node (lf 13624713357) (lf 9150593986731289870426) (lf 13624713357) (lf 13624713357)) (node (lf 7584210993) (lf 122056528871456) (lf 7584210993) (lf 7584210993)) (lf 864791188308672523)))) (node (node (node (node (lf 286739) (lf 5637619723) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 8855401024664405458996) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714443) (lf 8855473108646722584676) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 96768432144426) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 1008923973335646294) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 8855419040162426601526) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 1130534358420930582) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 46732801155093) (lf 1080947480969297944) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 8043681241621995257920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345441441) (lf 16443326538) (lf 141302345441441) (lf 141302345441441)) (lf 3391803)) (node (node (lf 10805797013) (lf 8855337969871575646252) (lf 10805797013) (lf 10805797013)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 130307900137643) (lf 8781343810401557757964) (lf 130307900137643) (lf 130307900137643)) (lf 3506553))) (node (node (node (lf 1335443) (lf 136347495383047) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8855473082258443518004) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 16845438984) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 655430) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 1035951066443415563) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 1026926274868150330) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930329) (lf 1130494776672829472) (lf 136904298930329) (lf 136904298930329)) (lf 3211535)) (node (node (lf 84023517546404981246148614) (lf 9150485864056349065240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362559543) (lf 8412679173491640680512) (lf 4362559543) (lf 4362559543)) (node (lf 15504007363) (lf 16442327110) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 270367) (lf 9150593961442522431532) (lf 270367) (lf 270367)) (node (lf 4899512329) (lf 1035953265466703956) (lf 4899512329) (lf 4899512329)) (node (lf 1941733) (lf 118757188632596) (lf 1941733) (lf 1941733)) (lf 864774695634010123))) (node (node (node (lf 11074084997) (lf 1026926274868150283) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 7379562420672666271798) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151174) (lf 137998105182220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 122052099571782) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 125351037141050) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 1130525563267301412) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 48930482233367) (lf 9150566928849641881624) (lf 48930482233367) (lf 48930482233367)) (node (lf 140750441906336) (lf 8855464081656258527296) (lf 140750441906336) (lf 140750441906336)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 87046201075363972919787536) (lf 1026919677798334516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175328513094792527882) (lf 8486511197877514797142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192058063) (lf 91269800181786) (lf 132507192058063) (lf 132507192058063)) (lf 98959939239947))) (node (node (node (lf 1122313) (lf 1026930675263766600) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 8633977046484216512566) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (lf 909407)) (node (node (lf 1543675923) (lf 8855247886883911794712) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1026943867054456890) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195727) (lf 1130514568553513002) (lf 123710025195727) (lf 123710025195727)) (lf 3195179)) (node (node (lf 119307280490633) (lf 7379517379178834346028) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953868501719538221060) (lf 8486466154184659615816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121098343) (lf 8781415865796572561416) (lf 8121098343) (lf 8121098343)) (lf 3391851)) (node (node (lf 11208532131) (lf 8265042163909842763828) (lf 11208532131) (lf 11208532131)) (node (lf 13557596300) (lf 8855473103149164445786) (lf 13557596300) (lf 13557596300)) (node (lf 141303419363505) (lf 96768029491236) (lf 141303419363505) (lf 141303419363505)) (lf 100064618512438)))) (node (node (node (node (lf 1106053) (lf 119856096297018) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 8855419039062914973748) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192777) (lf 8855491124144743727206) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 130853293113386) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 1008926172627337306) (lf 1155085) (lf 1155085)) (node (lf 385067) (lf 8634085132875273601078) (lf 385067) (lf 385067)) (node (lf 103972048137830297584173128) (lf 1130496975293464602) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3211529)) (node (node (lf 99516071190675) (lf 7896071238244798824472) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252212596886) (lf 8633977051981774651456) (lf 135252212596886) (lf 135252212596886)) (node (lf 140752589619360) (lf 16443441240) (lf 140752589619360) (lf 140752589619360)) (lf 3350935)) (node (node (lf 12684845197) (lf 1008900880974118956) (lf 12684845197) (lf 12684845197)) (node (lf 40136939708425) (lf 1035945568885194836) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498250) (lf 8781415867995595816972) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479))) (node (node (node (lf 872488965) (lf 900825487650652224) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 9150666023434607001652) (lf 11879637157) (lf 11879637157)) (node (lf 14698569875) (lf 1130522262853320712) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 118760812511306) (lf 974935) (lf 974935))) (node (node (lf 1187975) (lf 1035953265466703883) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1116998268757737530) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454570648) (lf 16845635616) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326223)) (node (node (lf 118209782161559) (lf 1035911484024717336) (lf 118209782161559) (lf 118209782161559)) (node (lf 532511) (lf 9150548936441364922432) (lf 532511) (lf 532511)) (node (lf 8634112179769926238370) (lf 134705073340486) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443)) (node (node (lf 6375596059) (lf 7084369478396991160372) (lf 6375596059) (lf 6375596059)) (node (lf 5973286921) (lf 1053968763756265556) (lf 5973286921) (lf 5973286921)) (node (lf 62129856929895) (lf 6125039690877872898070) (lf 62129856929895) (lf 62129856929895)) (lf 1026904286984699928))) (node (node (node (lf 13221601413) (lf 1035933476740448320) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 8265006136212335362102) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311441748119) (lf 1130493676355878932) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 1071978764487606342) (lf 2056427) (lf 2056427))) (node (node (lf 5435957257) (lf 7379472332187444281368) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 136347495596090) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 16443031590) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178785)) (node (node (lf 48929945329673) (lf 9150593950447406153752) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)) (node (node (lf 15100813465) (lf 1116991671687921716) (lf 15100813465) (lf 15100813465)) (node (lf 14698537163) (lf 8855464093750886432854) (lf 14698537163) (lf 14698537163)) (node (lf 1080995317913796814) (lf 1071941381092065306) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1035926877187244043))) (node (node (node (lf 9740205143287027277830) (lf 1117002667811340360) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577771) (lf 1008906378532257846) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (lf 17249018049)) (node (node (lf 10403094675) (lf 7379517368183718068248) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 1117015860944044090) (lf 169328347856932) (lf 169328347856932)) (node (lf 123160269373654) (lf 16443113520) (lf 123160269373654) (lf 123160269373654)) (lf 3457325)) (node (node (lf 972865490711134356) (lf 900814488306401324) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15369543875) (lf 8855419050058031251528) (lf 15369543875) (lf 15369543875)) (node (lf 7584129097) (lf 122054918258696) (lf 7584129097) (lf 7584129097)) (lf 3285391)) (node (node (lf 11476983971) (lf 8855337974269622157364) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 8781415882289246978086) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1008906381149601846)))) (node (node (node (node (lf 1597573) (lf 125353654517818) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 8634085131775761973300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396716465226540187664) (lf 1130480481410842632) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 11811733552) (lf 1859763) (lf 1859763))) (node (node (lf 1206988890464952330) (lf 1080983766665396314) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 909359) (lf 8855464076158700388406) (lf 909359) (lf 909359)) (node (lf 123709622509769) (lf 1130511268944838682) (lf 123709622509769) (lf 123709622509769)) (lf 3326217)) (node (node (lf 99516071190661) (lf 9150449835259330035736) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959775259) (lf 981890277923520576) (lf 3959775259) (lf 3959775259)) (node (lf 7181492323) (lf 16443621486) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 12684796045) (lf 1116987273641623596) (lf 12684796045) (lf 12684796045)) (node (lf 5973286983) (lf 1026940568519524436) (lf 5973286983) (lf 5973286983)) (node (lf 9224444022773874507946) (lf 82473304375316) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 105558753935371) (lf 1409392645) (lf 1409392645)) (node (lf 11812520100) (lf 963870381587251254) (lf 11812520100) (lf 11812520100)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 15972810832) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695883) (lf 1117018060974129252) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333661712) (lf 1008916274136809530) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1794139) (lf 1130525562998865952) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 7896026202252887867526) (lf 8265105198911463276568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11732417493144888000542) (lf 8855419045659984740416) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1603336999258325028) (lf 138002265931850) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 1318945) (lf 8412535051706494795828) (lf 1318945) (lf 1318945)) (node (lf 13490487432) (lf 1117021358502264916) (lf 13490487432) (lf 13490487432)) (node (lf 7449960551) (lf 91269531746326) (lf 7449960551) (lf 7449960551)) (lf 1116976278524854279))) (node (node (node (lf 7231862348606289805445) (lf 1116998268757737479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053937981793255562) (lf 8855301946572114755638) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122609976631447) (lf 16442884116) (lf 122609976631447) (lf 122609976631447)) (lf 2056381)) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1035945568885194810) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1130514568285077542) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 88520954929301) (lf 9150611964845915668504) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 981894675970031688) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 6125039683181291503624) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163)) (node (node (lf 123705863905425) (lf 8265006135112823734324) (lf 123705863905425) (lf 123705863905425)) (node (lf 15772377291) (lf 8412724223781565628506) (lf 15772377291) (lf 15772377291)) (node (lf 1080995317645164718) (lf 747685504442744864) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064618299446))) (node (node (node (lf 13490069641) (lf 125351037140999) (lf 13490069641) (lf 13490069641)) (node (lf 6936768500368374268044) (lf 1116992771199762486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106505241) (lf 16442900502) (lf 48934106505241) (lf 48934106505241)) (lf 1157561459784024256)) (node (node (lf 12013723795) (lf 900803493190123544) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 1053968763756265530) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 1269787) (lf 1116987273641410604) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 9150593976835685220424) (lf 15369543813) (lf 15369543813)) (node (lf 1621361844068073544) (lf 7969876220142187741192) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3359091)) (node (node (lf 1351717) (lf 1026919677798547508) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 111061815083046) (lf 811059) (lf 811059)) (lf 1035927979182309430))))))
set_option maxRecDepth 524288 in
private def p29895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e7e22284ff09ed3e7601d80709f37153c2f04f9999ea3dcc66848918c1e196c30c808b196233b4226846b0a2a33c42818890988700dc01c8c43032a31627cbc29f19e93e561a182bc9f270e8c1c44f9187460e1a782c50308413b4e0308f050ebe1bb4110800f000a3b4a782c0610d3a1b147824ebb88163aea77fceff04493e3e32c8f8d8662290276dc0b31db6073a7c5c30d18f917060d6865f0cb202440c680f7037e06a407180ed052a07b4045812b0d7a1b0c3c987770dae1acc37581cb0166089c27f86590122063401183f70b82031c27c82a51d76353a7b5c0f30366022c18f830d03063dac78186ce9dcb195c6628ce701263b927c4c2a50bc13e167c28caa9ee707c47b94f8780d6116c09e4f85863e33d2393c7850e4d3e0e0f882848e6b1c5c39a4f81811e195c13a825a9e4f3c9c0594f7f8d5e02ca7bec31f1dbf02cc76f81829ef702cc2108e6d0d593de615285f09eef0c7c6734f7581263d827b1cf6306893dce32b809304e609727b8c6170c1e158a7b7c061019602640398f6d8d321a927b5c0f30255274e4e9833113c93da6150825e9ec3195c7b0470f8f2e1c3a7b3c65f1d6603dc0d480971d8230f4629815318e53d963a487170d553d8e3c5871c9ec307dc153825e9ebf1d7c3454f5d991a19bc6474f5b873a3af60598ebd00e52ace02581a88f171e343c5474d8f2e1d32546c2e305f11c6603286571d8608847878c968e1b1c6438648259eb62a3464e861b0c1e195c7608317149220941998ab2904b195c41288290cb22ba432f865b0cba0d3c16382d70322031c0ee8af309c6347420683f09eb72a347ad8c9c9d533aa417b4f5b9d82197c30d860f0cb6195c1a6831715660ccc5244f5985c60bda7abc0910cae097454bc02f1d652a3664e833906623b0432f86590c36183c32d8657062e2a3452e834f03ba136454b41c181b602cc0e0841c987b05340a48c55032230f27aacc970b06328a61ccc3918453d4e32d865d0cae10447a8c5fb0bb93d3e30b860f0cae3d362b185e09e97104427c4efb880e337262bcc57028e31d22e1cefb00ca1acc37580b30b86089a7a4c7850dd13d1e63c8c5b18563d160a4812a9e871b6c34cc7850d313cde0328f369e83160c66f4f3f80c602cc78081309e7b1964222844d09fa338a79dc79b0e193ce60438269013905ae026816a9e6f00e40384f3599be155c6964f338f2a1a8a75fcebf05713cc61858ec29e5f154c64a4eff9dfe1ba2796c1dd06a93cae0328f0c9e5302cc04d8f278d5a1e4c3504f25873a33c2791c6570b722bfa790c06b0cbe3c84041816502c2068a790c65f1e3f012c02681a68d0700dc346807504461a5400986830e560e2277cc405081234b2347c73501661a3c35b468d8dca1bb4341868d0d2a1ccc77c4ef18d6202ca0c0cef1052619647798c9719da33c461584090bd22fbc58081810d0f02cc35686b10d061a1c34a872f1df33be403a4f1d81660e243588f1b8f0a1cba78cc27b04b53c5e06284f908c53c56032806719b93c4e20684fc9e23088c787c1e704bd3c360f682229e170d74226838c9e1300bc12f4f07832232ca760c0911d813c16038800302553bf677e80b29e071e143604f018d823bfe3c286b09dfb1acc77dce8502551bfe34686fe9df3001c1c44ef780ce321277ac583190d3bce044808b192d3bc606e80d518693bbe664826319d13bb63c986bc9dd701c4774c0b31d7b3af434a46d18eee1b42773c7950d993b960f8825e9dc71e4c3954ee181663b7e36687950d5d3b7636b81ca9db73af436b4ed981ea04ea76bc2211dab1b0c3bb86ea9da704ac0388ed18d7a1e4c34a4ecf8db21ae63ca86b89d0302547404ecd8d8a07b4110868d0dd93b2e0ee85149d931e743b7c7970edd3b1e37680b30d1a1ad2760c6591d813b160488ec09d8707b41104ec181fa063215bc2b71d7f02cc37d8ebd8f261ab275dc4071a793ae632d860f0c0e194275bc4df0a293ad610c8e8c9d67196474dc091031926a616c85fa8f333a6c38647838f0626a2349c6930f313ac609b83189d5f028c1fa4ead85c63aae32682f91d531e24381c7970e053a963148ea48d271a4c3c3864c9d4f0cac3364ea585d20c0a751c6250ce61942750c6250ce6193a74fc62d0c993a760fa80348e331a4c38c470b8f361c2a74dc79b0e013a6617082f8933302041e1478389ba2662364c7830c051a4634886c89d2f189432747538f361d4a382c78d0e093a5605181db03493a4e0fd82a904b10ad630b86091ccd070e15a81c306893a4615382589d1f16941ef83ec84f307c413c82569cfb0fec2f58e7c9d1b18a419183009d173a2c6c4839b1b05195633a86549d170ec41cf8d8082d701a4072816b01053a26003800300020fec1cc844b070e04b4743c7311d0b1ddc3614e83817e030c01a41f583e607d43114e81881a0f9273fc5f10bf60a9420880c69cfb001c000839b070e39bc20f4e7b8cee195273cc0e500d205c41dc80829cef12ac32a4e758c4a1952739c0e905b939c620e8e6f8e5639b63c9873e88d30a942ef446588d2184c2324c399866132461c420f843a083c01a4e6b865a19b2734c6190c16399e193866c9ccb07dc12b47618f2e1d82731c79b0f31398631884810c99397e72f8bab08e62f4272fc479090a2e6272ec6330c99396e0fb82a70469) (ReplayFast.packedGroup 6 0x3d420e7c0771e86073a788cf111f393d4e32c84f909fe0aac7a98fb18546195c69885dd0bc63ec2800c1b50112402a7d7c4111a793e7e1ce8d3e9e23332c14b8f11098e3e7c69f4fad8bd2107a7cfc39d011206d403080b30d621e1439786ad0f261a548028f9180c2001c03a4f4d89fe1082792cf351f5d3c46261865b0cba195c7928f4d1e22350c2088f1985563d42788cccb052e02240da806101661ac43c2872f0d5e1e5437786cd098619647dc8f11018a0aac27e84451e320e1a7a6cccb052e02240da806101661ac43c286e91e9a337c7b0c5551e193d366658297011206d403080b30d621e1439786af0f2a1bbc36686ad0f261cfc26186591f72336c67584fd088a3e42792cccb052e02240da806101661ab43c9873f0986196432b8f2505463c446a184110bba13e42f18d3f09fe3eb2788cccb052e02240da806101661ac43c2872f0d5e1e5437786cd0d5a1e4c39f84c31f72336c7884f258986185c30786571e4a350c2088f4c9e4b332c14b8089036a018405986b10f0a1cbc35787950dde1b3435687930e7e130c7dc8cdb1e220a946a34f1180c2196432b8ceb09fa11141c6854f0bc2351a675c4111a8d336e0308659073a0e1c7cf841c999706d426180891e22332c66d8fe319d634f41ff8d3099d710241fd8d4699b733b41fd8cf09997196420684fd088a025432b83e506be0d5c013803300c233ac7b08fe304be3ea415080b30d5a1ac43c987850d2a1cbc6958cdb1996337266dc061070e0e341cb855719b533ae32c840d09f213fc04a865707ca0d7c1ab8ced19d63c941cb872b0f261cfc20e8cf09e23130c7888ef920220a7c0da808900c202cc35887850e5e40047ba8cef203a33b2792c0610cb213f42228f25070d40767ba8cf10aa23f3a800d011098640648008f9d898e34b2665c0930d621e1437486ad0f261bec34a829f00c2195c67e901d04c2097401781e703e20884665830b061a3e7464281450275407614f82b90bd234c2800c093053e02240da806101661ac43c286e90e5e1ab43c986950cae330c66f8f35044608940f38013000a0c2c186825f071a01c464380c1088a4002661c08900c202cc35887850e5e19641ae901b1986031427e8445070e0e746704cc381261abc3ca86850d5a1e4c37086950112018432b825b04be098400e802f03ce07c4661803b002a01c410180f1028a0bd40918c58a0370d74049806101661ac43c2872f0cb2195c2ab838d088a13f4062825f03ce3b1a801c0612005406614f8089036a018405986b10f0a1cbc6778cd319da155c7e78cf0a023130c7888d431df233d40498f611f5206d4044806101661ab435887930f0a1a543978d3d19a30d746688f19873a351a668c09300c2196432b838700ea111401b803b09fa314466880c51e313e6635887850dd21ab43c9869519ea024c7b08ce51f52018432b8f99054207a47ce825f04420514012802f06160c3409d8c8e9e2306d404486590cae104427c84ff1e223dd415585dd19da40642f190110e560e8c3c9873f084233c2788d00f20263c4480cd0151a5a405e1fc8d30a02b10041fd8d3ea0270a4414d8cd49e2310440da808900c2195c05986b10f0a1cbc374901119da3c441548f9a9e23018432b8cdd19da024c1548f10a023196420884fd088a018432b8ccd06ba0e341c3854f073a17841548cf0a01f1044806c6170c1e195c7a6c2a51e99402e0799009861a3cfa261c4c31a39401e0f690038aae3b1a14cd003011206d418f8298a007035c6a24fff8cb6197432b85e90bee16fc58242999ffe353c69c84090532018405986ad0f261ac43c2872f0d5e1e54377873f1a8a400c802c5511fd5400e14c8013049e16e420f5001828a05027ffcd39073a35127fecce31a9e185c30786571a723fee2b38aff8aae2bfa7c0c2a11f013fe61ce8ff70b6e107a7fbc39d00c20e2c270841c9feb0d7c7e2c0e307e934ae0308d3d1f8a34aa7f9c03701391a1e2ab86869fe303542008fb69fdf130c2638d409f9f0fe4030835d1f9d3fb632b85e10a9e0fe406b808900c20a5c05986af0d621e543c286cd0dde1cbc7dc8d391fd701847e7c39d0711333e03086571ec2097c67181f105363f3c6674c4781aa032c6234fe981aa101c2aa8fb69fcf0e1c0398fe5888a051409e4fe38126195c154825f0066196420783e4999b018432b8cef1a7e024c7b082a901ae097c1ce8cdf03e20a6c6668fcf816600ec7e74fe19a9e11346474fdf99e63f763378cf49fb70c7c2268ad89fb30c7c0c44fd79eea33a235bc6b701653f5664684c9190d3f4e14b8f7519d93d767798fd3031203cc7ae4fd39f0a0c7c3378cf29fa302cc7e7c6ad0f261a5403a4fcd873a05240394fcb829204b27e4c061029a04b27e3c8251eaa32aa7cbc2971f2d3f1601e839700e93f0e32c86570e861d243c287170e5e1adc1c480b306ae0d7414b83e519dd3f062818f7a9f7f1e4c7dec73f083d3eee34c87429f730a5c18f8011002606241e5824e9f6f0e8c343c0610d0d3ed62268f3e9df33be469e84011a853ece35680b29f630ed42104faf83da3b1a7d6c39d08413eae18f8ae49f530a7c14d8ce49d8f3b1c11147978c2e183c32b856715fd1e063cb87810c053e3e1998f8e9f4f19647d2ca5506722aaa7cec0611f390cfe18f833e9f47034c7d0c06100ed)) (q (ReplayFast.packedGroup 6 0x1b3435687930d2a34d41ce84c31f260c7c7ccc189000601d27c9cf7519e610347c8c6b10f0a1cbc7ba8f99203a33ba69acf5d0112018405986af0f2a1b342618d350cde3e627aec3d11eea130c0448061081e06d47ae8ced1a5a0a5c05986af0f2a1b34377873919b53d7604480611eba02cc14b8fd707a13d761ce840f08220f4415186570d5a33343c9854f0e7e17642f184211a3a103c1ce84e520593bfe14b8cb0999b1ac43c2872f0d5e1e543668ccd1fd52fb677f80b291370a5476143d187a2226c1fb900d1a6210246a3489b91360f445f681b5011201848068fa901661ac43c2872f1a8e40146984c4b82b2072a5f6c4c30cb2185c3078657017e0314208840d19d634c46708d3f0ace155c5f68ae70b060cc42dc9019167a2fbc169825a91370f4467081b501120184625900d1f5202cc26186590c2e183c32b85671eba3e442ab889b17da2b9c18f866f0b7233cc8128bee9f231abc3ca86cd036a130c0448f991a6b0c7c0c34c4b87a2312c7d48f5d0c2e183c2b38d3519c63c3e3378ce49a6b06d4044806101661ac43c286e9018a02fc26186590cae351c2ab8ae7063e0ce43378cf31e1e089a66dcfb90799312e0da83d1011201842078d3f19c234c41ae829b01661ac43c2872f0aaa3e4a1e9c7950e710f461e883f707f60ffc8068d3c87a30f4c1e8900d1f52312a667c0930542031a625c65909fa11148068089036a018405986b10f0a1cbc34386ad0f261cfc27c84ff19ba4004642845b1a691a1e030839d204d0f460da83d301120184208840d1f5202cc35686b10f261e1439f872f07a2337466f835d19b50f4604481b500c202cc35787950e721ab43c986a1081a031405f84c30cae1a1c1ce8faf1a5a0f441e68583000e312a343c089036a018405986af0f2a1ce435687930d2a183c20886170ace103406184c30d0e34b47c883cc8d0f02240da806101661ac43c2872f0d5e1e5436686ad0f261a5426186590d0e0c7c0c48ae701da004400180f30aae0e1c0398fe5191d1a1e04481b500c202cc3438f9887a7333c1e9900d1eb940ce07480c6a04b0a84812503180c202cc35687930d2a01d40028ec6a04b195c049825b05ab0b540634ccf87a6130c0308ccf1ebb34e43378d3c999f06d41fb80c5017e022432b840f1a5a337414d80b30d5a1abc3c987950d421b343778739079a001c7dc8c4b99da3e0412d8c4b04c202721e9cccf201a3ea41ce83fb098602240bf80610cb2186c3078657036a02cc35786b10f2a1e14366872f204e11141e980e9206202541f280270062031c15090251eb940c635887850e5e1abc3ca873907f6130c04490311fd640cc1e68f34a0670fec26190310d5e1e5439c8089079a350a818c35d1a8219bc6a143d387f60e7480686b10f0a1cbc35787950e721b3435687930e7e06d432c86571f560f4c04a83e506ae107c2dd8fea87a70e741fd84c3011240c47f58f350aae0f4c6718caf0b6e3c127d5c65b0a2a130c32c8d4f19823e642818faaa063130c0449030a04f0e1c1c5835706ba405479a8d42a0471e5439c83cc999f0e741fd808900c206d48118fa901661abc3ca86cd2066111466780c30986409a667c089036a018405986af0f2a1b3406280bf098605fc32b8f5d1fc2333c12f844d03ce400c63b50338d621e1439786af0f2a1b340da839d07f6130c0448061070e40c60088184a05f186c3078315028140b603086af0d621e543c286cd0e5e33341c35023881e06d41fd808900c2197481180b3052e0a6c6698f8107e1408e20780c3073a0fec26180610c36183c35786b10f2a1e14366872f199a0e1c7f58445204640ae2aa8ce3089a31da814c0c3204f186c3079023a046409618a8142a04706d404480ed030933360da84c3011200441ae8189063e3332810c0b31e0204b280fc08f07e13c6632d865d0cae3c62737c2ab1cdd405e32b872b0e661e4c3af873f0dda108411185e30a9e175a737c3fb0cae17742f085e30a9e39ba802c4090cb213f42228061200a0d5c1ae90151e6a3e7c1c550158cb2195c808c09507c94016204865909fa1114030838d0aae3382737c38b1cde10827a6c73f08393c4666185bb1609332e35887850e5e1ab43c9873f073a018432c835d1f9e0e1c2ab844519aa13dc2f48f4c99873c8c5804c4f853a02240308cc319fe17a475f429d85260a7466a418180c201bc6738cd30aae0602351c03706ba026c35286a30f0a1e54397874119b5130e66580d71a62130c66580d30196035c627808f01aa340c7fd831f019201bc32c86170c1e3c4427c900b201a40146a38567197a33841f3850b0aae349c1de8ac2a01701b415180c69e23130c2068f10a00b4034692cd3f1a8e160c6924ffb989e3e046784f119996035c2638d3e9a4b185c30786571ff63382665cf1119963492694c65b0cba195c1ff8f191a79349604a86590cae130c20683e506be34941ab8d31007a01841d480750d2e1e5439284db06dd332e66583fb1a29349e1d083971a51332e32c84c31e22103427c84ff09fa111404a865707ca0d7c1ab8ccb052e06d4044806101661ab435887930f0a1cfc3978d271a4a34c47e2c3a908393e7604a86590cae0f941af80270cba0a8c7e280c69a6b34d41d9841c9a4f018466d8387072e349a788cf11202a34b47889015202d3d4632d865d0cae) (ReplayFast.packedGroup 6 0x2cc35687930d2a3d02772c0770822332c20783f7017e341414e82a50cb2183c30c8ee519a2328c6a0808b052e3b040c68c8708d603b42268ad91dff0ce479f4ee59dca3dd403b841119960fdc06180bf053a0a9403086591dfe3b040c6802f01da03dc784854f1f9e2bac39882970eee33cc63c8c5b0d863e662268fca9e13186c307831704693bfe7728f7500ee104466583f7053a0a9464b8297189d3b9603b84111996103c1fb80bf053a0a9432c8eff19be33446518d410536022c7724eff80ee104466583f7017e0a9432c86571dfe3b040c6802f04be3c247c8c2970536334a784c35d011a0e7414e806115d602cc35887850e5e40ac1c34eff80ee104466583f7053a325414d855515d5341614e82a500ee197c32c8eff1a0a3294737c091031a008c07b8f09018d341614e8eff00ee197c32c8d051cde3284048818d201603dc7844e6f853a3bfc8064d058cae0a9414e8eff0bba178c6828297011601dc03083fb073a40347378ccb1f1f02cc7df86ac9dff01dc2088ccb081e0fdc05f8d05052e022c15280610cb202cc35686b10f261e1434a86c11e823bfc6528d351d82063464480ed01ee3dde2268fcb18d13d0603b80610cb23284760818d190a03dc6328f0f80723c2e0a480709dff01dc0308659189e328c6a08ec1031a321c07680f7089a3f2c6334ee59d82063464380ed1a530c347da4d05854a01dc32f86591a5234147ba8cf1192e3bfc048818d01ee3b948058f0981c603a40d44ee580ee325c7608c790cb202440c680f718b6052401c882500c2103c2088cd119e633341e5839d089a01cc695c3871a1b3b8c34a4d05a01a34a41528077017e103c2088d05199a3344665829b1a1934a606580d71ff5343604683f7054a01dc03080b30d621e143978c4f194a34d42aa8ec11e163222666c0770cb2195c6508ccd19d9341603b86590cae32546668cd299a301dc32c8657194633bc666cf090319332e0dc81bd191a3b046544c4f811a0e74030865715d602cc2a786ad0bb21e4c2f18fbc95d70184046868f1f9d130e2aa8ce487a30d3414c407780ee0a7606b8d1480ef01dc68a42999f1e3e9a0c0cf4119c901de14c865b0cba01dc1fb83fb1a5217ec0c04189863e0c34520418187f60ffc69e865707ee3dc42eb40779a1a06d40c480771eea3e5c26182990cb619742fb8ccb15d501de14c81890302130c04480611f5201dc0da80b280ef183c30b85671f52196c32e85f7073a196435686b10f261e1434a872f0dd21a1c22284fd057a0a747f0806b00ed0a762f4829c80ef11140308ce51fc201d403b8005028a08841858140857b341c3378d0483130a640c08f19036a0e74044806103120a5c05986ad0d5e1e4c3ca86950d9a0c7c62741898532404c1e88181073a02240308657016606247f182a91f3633320c4c08900c202cc35887850dd21abc3ca86cd0d5a1e4c37d86950986195c669903100ea153c00180050bae062411085e3065e0af21e8c29919ce3f8c1548f90830306d4261829903023dd41e8865b0cba17dc5758f9719970e74044806101661ab43c9873f1f5a3482627c4c3011201847cc4aeb8cb2195c7bb8d0715d216e457543d1836a0f425f9cd05089a31f21e8c40f018a0e7404480610cae0f4420781811eea0a64261808900c2339c677829106ba205a0c0c1b503010a7632c865717e616fc5f7418185323e7414e818101120184059860f0c2e159c32d865d0bee0e746688c4f19c63394206831f19963cd46614cd185320a747878c4f811240c42ab8d20853b0a7469041818cba197c14c8657018a02fc0bf839d1f3a060412d825f03e20a24130808900c202cc35686b10f261e1434a873f0e5e3b946958413189e33446a14d2b873a0f9c20f85e91a55060630786170ace196c32e85f7030233d2772ccd51dca341c0f490029f3b06d420780c51f230a6404480610cb6197432b9013016633342a78f858bf617621e8c29701661ab466687930a9e1cfc2ec85e3083d0a661e882991dfe34c477f83f708023e7469f4eff87ee0fec1fc8f9d1a590a6614c8d149a6b10446a248178166408c3574299836a34d41e8808900c20a647e980b30d5a1e4c39f88171dfe3dd426186590cae34f47ce8ced063e2ba47a9c5831a593bfe7a98d38902f022403083d105323f4c05986ad0f261cfc7c28d3507a20a8c7ba806d098619647d88ced0a060c7c65c881720650a6669a83d11eea0224030839d1dfe3eac7cb80b30d621e1439786af0f2a1b341e88f75098602240308659053213f42228f9d070e3e440088fd885330a646794fab873a0f441518f751f5639be1ce80610cb213f427c844509fe39ba7d5c4c300de196432b8cf31fda0c7c7e18d409dff0f447ba808900c23bfc7cb80b31f0b34d41e882a31eea01b4261817f0cb23eac07480c7102e19bc7c24fab89be19bc7d54f93811e02541f84eff87a20a8c69a86570bc2153c2ee85e31eea01b4261808900c2196477f80e9018e025440b8ccd067602ca77fc4df073a130c044806100de196432d86570a2a3e4c77f8cb101660c7c6668fc3902e2af41f28fb986e60efa7c9c6590a063c1444b8fc29ebb196457284e515b134d61e88f751eba34d426186590cb6197432b8d3d19da0c7c57485b90be22baa69ac1b507a23dd47ae8f970112018405986af0f2a))) (q (q (ReplayFast.packedGroup 6 0x1acc05983f90b813b4e097829d06763c240488ec1188e19640c680f71ea20aa480980611cde334c6218c7718b2338c04581491df63baa737c12f06763c240488ec1188e19640c680f7202631966428e6f18c90cee14e812f1e320a7419d8ec1194e04bc62386590122063407b90131e9e0aa42708ebd99be321c6338e6f861a05247694ca780ee19643078619037206bc6658c7309fa13e4627c50b08cd311e06980d51e0e311a270c35d0802023480986590122063407b80ed1d82018405986ad0d5e1ac43c987950f0a1a5434286c10dd213846278c5398ee316479e8fca989f1964048818d01ee03b4760806103da005401c8c53061a3b0a270c6590122063407b8ec118b631e42708cd286770a74097807719463c641ae8401025e01dc64c829101aa197c32c861b0c1e196c64a8f4f0552325c0f6833b09fa13e46278ca708b6127c2858c71063a32941a88c91061a0e741a18a4e989f196427c84ff09fa111403b806107420e1c80b8ca4867701dc64a808d0522332c7f48ca8853b04bc03b80610cb2195c05f80c507ee104414e8ccb06763b040c6802f01ee097c75d8c4f1a5a3214632808d007205247754c4f825e031432b80bf0cb20cec0c6802f04be3aec07b8ec100ee10446658c4f0a9e39ba75dc2970522339a737cebd19e234fc681808b1fe1313e32d865d0cae3e12375c29d00c2316c63c8cf100723f322e0c29d19c2322463484e182923cda19dc0770822332c14e83f7018a32646518ca519420a44627412f8676196432e865709c204bc7ba82a31cde3bf404a83e51fea402a097c4e100ee196432b85c1025e02541f28ca100620632097c5c106763ea42708077104a018432c8f0901223b040c68e6f01da03dc1508ebb09fa11147668ef50b06337c6438c6703da0c340a4812f0d861ddc3758553044d3bd67608cef18f206e45754ecd80c2323c67a8ce503720c347668f449d770a843438c938cde34e2575c6590122063407b80ed1d8201dc4128061011a10142c18cd318b631e40a4830d02561b0c3bb86b30166034c0658cb103223112343c07719961964048818d01ee03b4760806119ea353c7a2808b1d761b0c3bb86b315d602ca2e0c33b1f52138403b80610cb2195c34384fd088a170404a83e5006600c41ab8eb3195632547978409071a1ccc3af86ed1ed201dc0308f0d192d170627086590d0e13f422284f906763ea403b88250c36183c30c8c931d8239bc18e84670542128c24f850b053a3d9c2e08ccd073a3e7c2c18cf0999b23dc19c88fe8b833d9c7608077104a01846478cf519ca330418685c099273be403b8061195632546518efd0aae0d747b9838d19261ccc0f4875f0dda088a343c33b09c201dc32c86570d0e02541f280311d663d02343c33b1f52138403b88251df21a1c6668e6f05423f7c0458c410b0619bc6a04c418cb202440c680ed1d8201dc6658c8f1fc233941868f3f15d7034c0658c508d0f0cec77c807719963ea4270882500c2196406b8aeb01223b040c68e6f01da03dc1508fdf1882022c05986b10f0a1cbc36086871e8a113477a4aeb81ae3be403b8cab192a328c2ab8aea9cdf197c32c8e6e9dfb01dc7e34ccd80ee3292270c4e1199a33ae06280bf00ee209432c865719d610346528d3f031a160c017825f19e1333619d84e10d07351c3378d4489c3031406180bf0676196430b860f0d0633347848ec1031a00bc2704ccd80ee1a0c6668ccb06763ea477e4ccd818a02fc03b88251f5e10347a98ccc9dfb035c1fb80c5017e018432c86571e123b040c6802f01da03dc12f8ced19ba3214632808b061a052477e4cd187ee01dc412806119a2022c05986b10f0a1b047a2858319be321c6358c669e8b01846478c6f18d63392668c3f7018a02fc030806f19a2334c63c808d061a02cc7808f469e1301dc6504ebd873a035c1fb80c5017e01845758cd1190e319c045803902923af2341c60f06761a0c76081810186196405f818d005e185c06284e18aba3c220c0c0c50cae02fc32c818d005e097c07b80ed1d8201dc41284e1081a060477fc1b9191e321c2e1c58318f106067cb80d707ee01dc41280610b86341404580b30d621e14360818100c2155c6478c6f18d70c347a245c381ae0fdc06280bf00c22bac6a18cdf19a2321c2e18c6689c33b0430786170ace031432b80bf0cb20634017825f1f2e03dc076839d01ae0fdc03b882500c21864665846b188213847ef808b01661ab43c986a10e7e107c20e84ff0a063d74126809f18d616dc628ccc103223142635c65909ca2f1a620c07719963e5c0308d4f19e6338c6468c6b0b87022c0f6830d0292170a270cf97073a035c03b882500c23104682808b01661ab435887930f0a1cfc397841d1ff21384647900919c9341667a855719a531067cb80d700c23f740458d048d0701dc4128cab0d063dd4620468380ee32ac14f839d01ae0fdc4128c950aae1a0c620cf55081a3bfa341c07700c23e043418c409f3701dc7a0ccab1dff19bc6544d0581661ab435887930f0a1cfc3978ff686770cec7728657054a1774682900c9dcb19747c94d0585b6402a19dcd05053a01dc32c860f0c3202fc1fb840f0822332c7a08ee5194a34d469f8ec1031a0234644846b01da113456c833b1dfd3d0603b841119960fdc05f829d054a0184666808b052e) (ReplayFast.packedGroup 6 0x159c32b831f1a42160c788418799d201dc1fb8f911de63c540c38cdf1a5a0a748038d42830f01dc7798ce91f223c541fb86590cae0c7c15c84c715d2160c66080db01661abc3ca86cd030d0ae66928d308303196418f866f09862b9a097c0050c2e183c32b8c29186630ec18f85830ace2bfc6184077a01a01dc07482a5000a185c30786570c3210440978c23038a118c15c8180825f1044688812f1a3906060b281e5093e3c82097cf1507ee01dc07482a519d23e4477986170c1e195c264812f0f2a1abc39686e70eb202cc0c08165038a111427584ff03ca0ae616c85630bb107160b2806b205d06062648f1508220fdc03580050cb2196c6148c3518620c7c1ae818115ca13ac288844502ce3cc40a0418189ca0602097c3f7025d01de152806b1f2200140e28c23194a324407380db00ee3b9406341c5a01a33a47c88ef307ee104403b829d038a32fc06d8d34853b34fc06d8cba838b0c7c0588f150cb6145432c860f0c3213240978ae51eba1e5427284630e5a05a448281c5197232f41ae818188320e1a097c7390dde1b342648cda8163001461280db186901de78a841107ee3bcc0598077016204bc64e841106163fbc14c412f87ee3c5405986b10f0a1ba405f82a5025e1c6464a412f87ee3c5405986b10f0a1ba4208861b0c1e0c547618cdf19c6132414c40b1854a195c16c8f710bb101de35987770eba1abc3ca86cd07ee33bc64b8cf119e632c4264850309d61114814400b88223c62002c12f00ee018432c8005001601b47ba8ebb03020a7405780b11996103427e9015194e11141ab835f1d82116c64c8ca11956349c1c38ca50e5639b42e0429d8cae196404a8077053a34f4650818d00620f942068c92853b195c32c809500c20a7415c818d188e00c407680f707ca0fdc20682bd06761a0c059808b010e31e46798c4503222242341c0610d5a1ac43c987850e7e1b042e08c891eee35122e0c39d1f590cee0308cf5191e31bc6a3808b007205247ad42b980ee018432c8c9918e23bcc65580d5081202cc35887850e5e0ae480a835706be327c1cb8387088a113427e8ca8853b01dc0308ec119323bcc65580d5081202cc35686b10f261e1434a872f05724054018835706be327c01e83971fcd06062078f1880171964002807700c2002c05780b11996103427e9015194e11141ab835f1d82116c64f8ca11a4e00f46958074801704bc8098659000a025403b800b19fa328466e80d51d82063407b8c64801704bc0029013053a195c32c80950016063401883e503021034341400ba0260a7403b80611956326464a8f2f0812035415c901506be327c1cb90310d1a002c11142b9881a3e6a14ec07700c2103c7f1901500620d7c7598c9f1932328464a8c97007a0e5c06a80750d2a1e4c3728f60800b01dc412829d000a3dd477e8ec11dfe0cec696829d000a3dd477e86590122063407b812f188e3b047cb8061011a0ae477c80b2857301dc4128f750b86018435687930d2a0ae42c18f0f18b50ae635687930d2a01847878c6e800b0cec32e8f091d8200140dc81af18e608960c883f0800b04bc14e833b1f523c2432c8091031a03dc6238ec11d7a0a747d4812f06763c242e08005080a3482002cf57011a1964048818d01ee03b46238ec100c202cc35686b10f261e1434a86c11e8a1a8c0028c4318ee3c2c62c4005811a018405986b10f0a1ba435687930df61a841308077104a0ae42db8ec7044a00140f4830d013a31d413d8c3e8d47018463e8c5d18d633522e0c6590122063407b80ed1d822bac766433b853a04bc03b882506763dd477e8ec1188e138477f8efd0cb202440c680f71d823e5c77c80610b821a8c6778c8718ce022c01c814901661ab43c986951f3e01ca351c659012206340768ec11f2e01dc41280610c1e186404685c301661ac43c286c10d4613f427c844508ce142c7b3812c8d473e5c030808d01661ab43c986d70d2a01dc4128ec10b861964048818d01ee33ac37586a30b0630f46288687868607222e0cefd0cb202440c680f701da3b0477c8077104a01842e0808d01661ac43c286c10b861a1c2c18fe11f9631ba343c06118b63e6467945c38b86323a2e0c06119de321c6338d4101160524226902089c333fc67385831a0d0cee14e812f00ee3ea419d8ec109c2332c653818119d51386097829d1f520cec32c8091031a03dc076802f0c36183c760831d188e3be430c85c109c213f427c84670a16127c2518f67199a0e747cf8d4719c2023480d8aea89c30a747d4812f067602447608c470cb2063401780ed01ee170477c80610d8602cc35887850d82314c14e812f1f520cec76086c30cb202440c680ed188e3be427086871eae098435e46c38c32183c23586170ace02346a18c871a823cd422688948d7b183c30b856700c2310415b8ebf0aae3c8c1978bec8d0f33fc7c58c7d17e6023479f44e1867602447608c470cb2063401780ed01ee170477c806109c23f7c343808b1e49170632b80c504be334219dc60f0c2e159c77c80770cb619746558ca3192a155c19d85f7067a330a19dc557011a01dc64c80d51f6d0a76097829d1e320cec14e8f091d82329c097829d06763c240488ec1188e19640c680f71ea20aa4076901300c23b4c27e84451cde334c63b8c5919be022c0a4812d0d7a1b0c3c987770d2a)) (q (ReplayFast.packedGroup 6 0x1e143aa46c18f0a1b8a35dc7850d751af63c98fb28c0f1e4c30346b58f261cda359c7210e3d1ac639087088d5f1c8437c46ad8efa1dca351c77d0ec5180e3cd86028d1b1e6c3b6468b8e2e1daa344c7170e911a1638b87288d071d7c3bc46818ebe1da232ac7770ead194e3bb86dc8c9f1e5432746518f2a1c92301c77f0c05005634480148c9f1a1400a46078d0200522e1c065113517060498e928b3f024c748459d8c4a195213cc09304f1166e3128e7a8a8f189c2a343058c520c12183c629060d166632b8598846b01b411a425f8126097a12bc09304ad0966049825884b7024c12d45978126399212ec09304b9134e32c84d28a9b195c2ce44d58cb2135226bc65909ad134632c84d0828301ac0a0414380d6050a041c069010504fe035813e827b01ac09e45458c4e15122a5c6270a991526313854889c3189c2a544c78cae166a261c6570b3d106e32b8596860718a418143098c520c22180c62906011066312865087cb189432943d18c7a3a821e5c0511cf10f260368e5a86a7001461b4351800a30aa1a5c5af0cd90cfe07a8122856f01ac0af8ed8839f141c1d981ce853314cc01a428181ea04ee035813a849f1c1c113c77d0ded088633c85fa8383129431f864e831b02240da831f01e60a6c0f6824f0de21d7c3698182831313e427d842f09ad04be14d8065036a0cfc76186e90f0a1c52059c3530cca0d2a058c7170e7901de3c986ca80173444005812f001601dc15c808d02fe186c3078ec1062e209432d865f069a0a641e480b11eea08e475d80b31d7633e465b81b900c603641a18eef056d02ce0468ec11dee0f42058c00b0c36183c76083170cb601dc32f834d057202cc760817f104a404c0e080b105320f2414080690122197c30386590c36185c32e818d005e03b407b81a90606037c056821f0a8a0de40418145190206e40958f01031102ce32d865f06a23b0430d860f063a02340bf882505320f241e58ec10162404c1e880910cb2063407680f7016632bc6568c55061a07a40228221002a3d7c37640b38cb202440c680f70372404c76080b1044e03641a180b3056e1ab413087931eae1b5c0e4814718ae098c62d42278162335462e8cc51f1607a476b822687a33b046398c7d18ea06bc06c8343056e09841318f5718f1062604681890166340c06c8cbc844f03bc0a3812a80ef001403b823b185d01de0058077025f064409741c1844e320203bc00b0122195c03b82a1152e097a03bc00b00ee08f407381c08503013432f8ab28383197c32d834f00163b0430d860f063a3e4468886170c3607f414c80691d8202c40bf88250122197404683c9079633a464081b9044e0fc41f68195009633640f68ec30dda1d7c35a868b0e8e0a040a28083071e0dcc01a80ed002a070462a8045195907060e08d1485031ad436280b3025603bc62a80db18d1089e1868cd88163018c0328c7680ef05fc4128ec1012200146148c33184a3084032829b011a06bc1868077187610142c18c2b1eae3dcc7c08261184e307c0668041013901de0468065000a195c1528c3501620fe405986b10f0a1ba403b822703ce07b412f8c2a80ef00142aa8c308017327403b8f750cbe196c32e83d107ca0c7c15c82390502344420c85fb0016106c32d865d0bf6183c30b855d1a4234547ff8cc28837195c2708d071a0617945824419863e196467c8d1d099225ec1318cc887cb3f5c03b43d180ee08ec15cc005185d01de03b8c9c83c30aa42f040779a2201dc26381e08447019411141c580d2071214ec5eb083d078632f861b0c1e196c18a83d0838b128c24f808283130fe405980dd01b632ca0c3c0651ed50606256851680ef01dc7c0812f8cba0fc204ecf27013901de03b812f036a3f1a097c1b5201e332a03bc60f025e185c2b381811f8e186c03b831d063e061c66f8c871a863cd41868a46830f06040978fc70c36183c03b831d063e196432b84c715d229042c18ce5061a321464785c30aae1e5a0c0c12f1f8e186c3078077063a33bc6698c79061a196430b860f19da159c68284c7151504be30d860f00ee0c740978ca3192a31c418686590c1e18648078ca108d632a422684c1150104be03b812f0c36183c18e8f911de6403c0c086190c1e403c235900d063e061c0c48fd5038a337c6968d41061a113451f41898cb20a645208ad90312078448281291901071630c860f08d619747ea84c919c634e41868a3f0896352c1f883ed009639e20c3c6190c1e11ac1fb8f150cb614540c48fd5030e03cc66f8d2d1a820a7469441898cb229047ae8ce3061a32320c3c3f709923f5465f8d3501e6036c76f41818c36183c18e80050cb230a46108c39031104be30d860f063a33bc6698c79061a31e432c860f0c32403c676846b19e611342648a8080ef3bcc67480771f8e061c09780e700d6186c307818102ca071422283e503ca13fc790838f062a04ec076831f1df23c5415c81830d9e1b343c287950e5e1d04813841b0bca34f21f2c16501ce01ac30d860f062a04ec014833b858e031a0c0c12f0c1e185c2b380e700d60c7c0c08cdf1a5a350c2ab8cc310460af616480c68303196432d818109f213f422d851683030c7c0c085830cde3ff20c0c60f0c2e159c69e8d4f099206020c3c07719d2061c09781c502ca02ec20984f103ca0b64688860f0c2e) (ReplayFast.packedGroup 6 0x24426a47f386721fca6a0c63d0831225e27384e5112d34fe0948dc69a7b19dc20c47f39a0e1fca69cc08102f534d604a808f0b4a0fc2698c5a90cd9341604780911a0934b62a684c30b42177a695c2190a8d34a62d084c69a4f12340878eaa9a4b16ac7c94d218d461c1a68ec21504fd33f6192808f01260b4c67e4d15811e02440d34d07864e023c0488d068ff302fc04a809119e213ec26a47f38ff213743f94d118e0a3d62686c7890e063d62683c1dd034933f62d6828499f3093419085870d5a1c4a615c401185532463148c9099e302540488841885e135a3f1c7e3005204ec047809119e233f4420866519f1341619381d503492106420832703aa0d3a67cccf90349340e3148ea699ff023c04881d70349210667f8d05065e21042428d03109934163f984850ff2340e0eb851699ff024c0488dd3063e385267ec029027633c43f1814319fa19941938cf3100a0cbc4324cfd811e024467a8cf9856e069a67ac08f012206923f1ccf5056e023c04881a50fc60c9c199880a99eb00a409d8811011e02440d081d709ba206a679c63f1d2d33c6047809102c6059c0d04cef901633b619987e282573b440954ceb83f207ec3114ce78a1613ea672c11f0611338e150827319c307c412b4cdf809e020a66ec5790aea2e225c1c56f0ae615ac5c14cdb89b62fda66ac4db16f1334e035846499a3147429f44a18c7e1282612cc25070d332e1fd839d18520e2a664c4c907993156353809a8943128462a4cc58b5e151239bc0470e6d330e2d28598998303540384cbf8c9e1a5a65ec063204132e602e803498ab19d474b4c4781ca05c40414c438a5e19143114c3d817602e42ee4c39881215441c448cb81fa050a463c2e906560c0a461c7050e3922de05681a8915f10442344855895e1672410c11d06051f5e10883008f9319dc33642d5885e134a136cc4705aa232c31286590fae09b462a866c84db16cc3e48c3d0cc6208446387d7010e022c3ba86af04da32e461c82ad10aa3cb445748218fae196416a88cb0f0b189433987848faf02240468087011619ac196832b0f921f5c41082e306421c4c11386ad04de07fc10088b71886151c46185190b1509e61548278997716843364c778822177a62ac67518a92276339866c85f70bec2ffc5ff0a7d225674b86110a8d221e35882f690e7187c27042d5910e0b5446184dd09b622bc44e8873187611cc44a4c3b87be2c12439cc770f123a7a16ac873116e15d446385ab110e30ec3ba86af010e022c26e88af0cf217ec15682cf05a921ce439878918ef1c3c61c8c77115d32e6043808b18a132de247864c996704dc658c64708d532be3238316995b19ec16c85f299530c8c10c8308994f03a4652ce7f0a21327e33c866c993b02040be4c998cf2145a439ce9f193221cc244888699333a7c2368c9386f20eea648c3230cd9323e1748304991b0c8c1814c898d1a1bca63bcc771041321e1ef84d6990b075c2894c818e221c145464c7d89be134a2c4c5b90b1131e6293841a98ef0224045832105c60cc43eb8855065619f463ac1dd069d31ce1ef84d098e314ac01a4c6f8cd619942f84c6b81020f12634c67b05b20d52633c37907e93196328874098bb1e243264c5b8c4e0d2a62cc67b0cd9315e29585290069315661c88ae85ab09b43e442c5858a0b52629c1db018d3146159826c988f227426d88869887149c2a34c4185c60c8261fc1f104b130f62d285af118622dc61dc08d011630d261cc4dd110d30de165834c986b14742c54c33811a101435e4c31811e03840634c2f9e661cb2615c35d07460e24614cd0d00e9309e296841a984b34340394c2389e6308621784d0983f16cc1f94bf38a5a17725f6c4ad0a252c1621784ed09a11da62d1876895ff02b40d247638bbe1d8c2ee42998a6a0a62575c66b07e12ba604582971ef92b6619583008b870c3407785c31daa04aa559c349068e19b2540c611083125ee174830091370ff435e4891806e026a412c03707521bbc039479b854a0b742d585ef0cd91e5e2d2854c8f2b149c2a2479380d6031a3c6c51b0a7d060e18f81b503051e162d5866c8eff177c2ee877d8a5a15323bcc50708391dde1ac83868ee7172c063476d8396026c36ccf330db11dae38a83808027088c00983888ed3149c2a647638a5a158a3afc3b30a0e3e843aecf4303951d5e37780708eab0e042d783f08e93141c0e5473d8d7a3b7239cc119041200d239bc43f02251cbe22d81408e5715342938535043d1ca634c80748e1303541d987088e4b180c3804721805e04f2141c359071109fe141866b04fd1c7e2d2866c8e330de42d782b50a891c5e34c8fa08e2b0d8c1b086228e1317a41ff841e8df719cc73a46f98b5e1bde1bc83ec8de3016409146ef8d2e3ccc04d46ed827a0c6e323831486270c4c30a831a839f01840e7409d810e0272032c0651d8d1bae06b8fc48dd30ff478246e585223e52371c0871edd1b7606e8e7c8da706b47e446cd87f63faa365c0871fe51b263128e7680eb018403a407180c201c2039c06100e5060e04481828143021c0504185811206121c4c067071102660438098879f02341e7438780ce0e1a1c6c06707190e2e033838a8263018c098412d80c604b2095c06302550f3604683cc8137021c04d409f810e027a0e0c62503811b163c686c88d87)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba60da8ae88ebf035c3af41cf81ae073a77dc0cd1e0d3af606b8ebc9897034c6254ccb81ae332a2e1c1b90b85114e318845299bb010479c43b787460eda13cc66b04f132ae2b58cdc9947034404d4ca18b5617ea412c0d110491ba606d86e88dcb036437246e3806e1b8a64bc3f91e3120861958820992b00fc77d46cb81961b2a364c6750d91155e044808d194632840458c971eea32547f18cab0c2e183c2ab40278cae009c32c80c32022002a63cc5a318f13d0608e88c68b8316442e04597854e165a79fc055043d3cf6044808b1881159e20882a9018d155e2ab856704d93cde100826e9e6b006c01883809e63191418c8f2f8c3e158a795c5270b46151a792c5750ade2be2606c5750ade3032229c473084e114a791c5770ae215ec6084e8b8b7616e45c34d85925e15bc4944b8b9b0a3a2a5c1c5690aee15d45c54b81970a2e0c5c044cb820a132a790c53100693c661ad83cc8b3f07dc2cf4f1580920e9c29e83709e23103426684f89e1f169429983dd08353b7619686791db9330601c8cc09e1b007c74882e9024517660f782348baf175c06285d89d770a4406e85eb1ef531961d2804301a20fec1ac8c651d761cb478d86510e860dbc243841c98cb0e9402180d108ea11ec1b78c6508393c2e23a847b09022eb2784c60b0c0a11aa349c6930ce13c1e01f876c9e0b06ec226812c9e030acc1a24eff833a19b277ec4cd07e101c60d680d300e13bee066809a8ebb16ac2a34071829a1d740384ef98e9a110a77bc06b0c3a184423547518ea21ac417e4ef58c6219321dbc3af076e392214ac2951e553b762d6866c9da33b446c14ed9864a0a226acced91dba3562779c023002e18a40914edd80d20e6c6b94ed9876a3592769c027002e16bc1c04ed1872a35fa6acce2f00d2356270fc7890e063a62004c7311e363a1477880090259384e29285469bc701b403482429b9b187430884668acb1c0c17e45618aca18442b04dbd835a37326c2c3b7074638c26b2c3a31c5d357e1cd8d59876a35c2449ce1304ca387a442c62d0ce121ee1ef841a8ffb16cc05683f48f670d741e6474b816e05140f28de6838f224c3fe81c7094a378c1da8069073635c20e3c1c71dba21ec0948885016e05140f28023002e1d2c26e8ed90fdd1d2e0a28023002e3b643fb41c79ab2361444280b71dba05140f2889308da01a40e38d5f1da6054c1df87b306d63b4431d84270e96110a6afc0c300d6357a0e3c885016e3b740a281e5018601ac0e38d5f89f636f20e3c0b7038d3566061806b00d2357c27d8d589abf221405b8edd028a079403680691aca04a4768830d1abd359644280b71dba05140f280c300d23bcc27d8d649de7221405b8edd038f05140f28023002e071c76cced90246379a6c2c7fd018613ec6c24edd8ffa3bcc6c2889301863b7433984fb0952105a779c88511263b5477a8edf1de53bd6442889309621eb419987a49de71e9425887ea9ddf16a42a24eeb86e2194434b4de780d601a46f34ed789ba219a763c6951dc60e1a617cc2f0135221633b84190c7a3b5c7198ec70aaa2212772c6411a793616034839b076a361276ec7fd08323b5c1cd8e32882f1ed420b87ba9db319047664ed7818618fc27d4bf38ac62fcc2b247fd8ffa224e76b806b08ca01b47208e331b8e381422583e50c7a15544494ed7818601ac27d84f90c7e10bc2334ec39aea053c6aa4de79b4a379c6a8806b00d2382e0a38d549bcf01ac6d280691ac1370e01180170656048a6d2cda5029a054c6cf4da59b4a05246dc4d3f829a379a3fec7fd1d86051425a863f028a02dc69e81e51b851ff676180c3094a13ec76a8ed91c16030c27d806b0ffa34fc4494ec780da3812705c06d1c9e15547054ec39d8e3b547618ed9018612a427d84b11c663b5c76e8edf070621ea76fc333106d3b7619988529db3030c060806d0c7a10642b185650ce62fca76bc0c3095213ec7198d3d0c7a21ec76b8383110b22b426e88849daf12c46f1487b911e137443d4ed580da01ac18948b7865a22da0e3c7f7038e1f9217cc70305f13b4e43687b1038e20da768c88f038e210a3d9c7b310fa071c41e4de180d601a46e08d71029a3782439c87306013b36036806b05d20c626f1c86709ba21b26e1c06b00d2370c6b9814d1bc53b1e3da84dd0f653b0e3fb84dd0fdd3b060368ebf8a4a158a75ec69b0e620e741c3800700e516562c985950ab93aee1ac8393070d1ca620e87290e853a9e02580df010534a604a80930b6a160c6948829104614b42614ea18ba614b42ae4e93817602e42f044cb89963a6a39dc3cf0b8e1a0c39d4e91886217e61b3862282bf057c09e45f58bea198c2fc4131837204c273ec3d7184539ee24f85109cf3028c1f8474f8d1a1c022fec3c70b0914fe323862285f70db417d84430bfa180429f8d2105f10bee3a787510d461ac417d42798a4e1da413c841a9cef0f7c1f94e6f8a4a1512736c64708c5399633183d907e1396e19685b3015a0a121bec37506fa00d23bec09501261df26cace2d1af20e5c71a4d4f9ad237ec1cb8dfc9a0f18f469e4887910e1d92408c21106111fce3f988111a0e206a408c4dd102134a604a80930b7616fc4168d2910511d2e3a5875308a11d5604a808f005a00643aa83ee9a8f02fc05e80950126184431e8d2c9a8b09a46ca4d43812a) (ReplayFast.packedGroup 6 0x4ec23350e19196068a86fc56b0aea28ba4fcca370aee27e286ec51d0b09436e1228cdf047d43662b68c1aa1af04a46e24eb7837e3ada4d2c4db1349435626d8a16a1a719142af50d1a1720c02867c4ad1931433600c81231a29432e04083c5895a0f1274bc63d0cea12ac74b50c98cea12ac28b50c7817613f2862c4931269430e23c8b94a1830f9c0d350bf8c86188c790c52f1e4141ce2989072a05340a401a50bd89b625225d0c4dd174142ee2d589a89feb19ec7fa4887910e3342392c20105c21c9285cc209042e00d285bc645046242d62978562a167191c75850b18b560fd2857c431188542b65ff84dd176942ae7b2841ca15306541f74bc389b62f0a62ec63318b9429e16d85f4a14b1234239893ea147341c60049a393462f9217dc10f05f5268e26d8baa932f268c26d89968e4b18ec39285f8a14302a40d4509f89ba2ec284ecfe31339426e170863b0d8942660ff8306a12f12941f24bc989c613945e4499589b213744ca493d89c6139449e4b2d89c62cb2713c5b90566389a84ac51d0b0d3e461008f9104dd424e5f484db17652d7e26e8b5e973f13745cf505989ba4162848c0e50351423e26e8a0293f713744fd4b9f89b22e7a846c5fb08f708f41df447788ee2d7423d8920a107420c5b584751249422e05d84fa892312445b45089882213d2843c2190a9142162188622a10711c4245893e88ef11dc2488930a103106473a863f096941fe1dc8242a0fb12c42cd507b80ae069a83cc37d0a8941de08782fca0eb16e431c8670a06b137c81a50738456158a838c56320df08e41e0506d83e20962835c6450ac541a62d48e12a0cf16a42a550658da20052831c4df200d418610d854a9e0f3c1c82b5005890a12242468924950f136c26e8a86974b40145d2505f86f2151282ec5af1ebb02a47ae4b5f89b22d7a783c48709162dfa590ca9b090629ca585cb0b164127f64fe89f91446120c50349fd93fa3c1c24789ea93fb27bc24489fc9617123c5854a7794ee1224534505b89ba136c59c505792ae24bc241893aa0ab0f5c1f65053881a13ea801d057200627ee26c89fa9efb35643d84f47a0aa3d1c7be9052a0b313645d15041a0aa3d1c820893b1e162e6a82ad05b20b2415282dcb93175a11f45b0505988e612245b55057a00627f282acb7f08e22f4a829cb9b08ee2da2828c94f09b624ea827c13d062541367e484dd10cd412e28f85b70b0d41262b1855d045e1772504c4e509c6282277bc4f91ded411e2bd89f2a08b28cc2bd89f4a08727bc2bd8a20a083124c23c848f124533d605a81e519e940fe319863114a540f60d181a701c2079212cc2a104b140ee10d8548a073044c76781caa06f18b475550358b722212818c645046214942af4b2d89ca2cb2817c5a9113939be2d78e6e9f233e4437a502d827611aa5e2c4e3178940ae11d8560a05319142988622a04f139c2718bd2a04b020c123502385c23aaa810c5b50ac208ec2fa4bcd89ce2f3280ec52b0416151a80dc19907e9406632186229a43348466841fd845614c40fe5017881e17d27d6c5a91f59404e2d48fe0935319ec4d44a7594ea136453b4ec98b0a3b244424fe78bea158411d83c29f7b0ab47f34b1f9f7a2c7a5d2cba509b22eb2806cb9f09b22e9a804c4db16812f8e26d84dd17c5401e2df86350ce13176170878118b9401626e84db17cd400e26d84dd1425400623683c29fff1814304855c85f7122c17d4ffd8d021cca7fdc4270c053fe616c85f49fef0b6c2fd4c718a96151c1bf8c709feb0b641a64d219a420bf27bccf790bf53e267c485fa99e7191418c44a9895233ca7f9c5251fe319147ea4fef89ba2d2a604c4dd18113fb63b0870305fa0bdc22085fe9fd70804754cea91cb93fa63398fe49fcf06fc1a242bd85b60af27f2c64108313f8e10085f985c20bda1b2c3650bf13f8633985f09fbf11cc2428bcc9fbb080417e4fd98a3e16fc2c24fd7881e031a169c2d30bf53f5611885629fa716fc4f14fcf86ce14da7e6c6430ab93f2e1dd805107853f266ac886c9d530b847544f67864a3d9a2b2c5650c993f1e2ba857913ed2f162728bc490ef356443b48379ab220da7e2c02f0062097c06290109f8705fc6204fbf805e3a6a7dec4d916413ede31286750cd93ed621880349ec73d8c3264fb38cf214427d8c2cf05113e6e7cd8a229f5f0d9c8084fad86ce0d7c2a24fab886600d27d4c4a308c53e9e242848916f93e7e30e861108c539be1bc8e6e9f3b103c2ee4f9b89b228627ccc6350b7619c27cacf9517793e5e31e855c9b5b36cc2f48dac9f2b16ec5db4f918e0a0bf27c5c5b90b7e2e227c2c5b90b7e300a7c0c5b90b7e2ee25c8c4e309ca2e427a2c4871e893df623c848f16b915962b287889ef710cc3114f7788d6118c09a84bc9eeb139c5e74cb1886604e465848c391860d127b9c0dd1f1d3dc626d8bde913b189444e4f6f8cf214527b5c6050cd91f2631287c88f3331043cc8f589ed30cc457e4f6785960a22745ce8b17193d8625585109c3f387c72e4f5f86f20efa7aec37f07e93d6e2b98bf89eab120c2428b849ea708542a34f5182ee0ee40b948679ab2219a7a7c08102e90a9e0fb82a704bd3d1e241848508de2dca7a2c48308de248a79cc47912613c6616682889e0f120c24289f88e53035c394473b880a1cea39cc2170e71)) (q (ReplayFast.packedGroup 6 0xf9c1eb8f7900f526de0768187136e12cc7a384f7138e29767208e371ba6100c0db84c9030a1b5405883cd06ba38c24e3c11501fa064c0bb49b7830e199408a83f1033a17ec11e8dd4844b065c1f84187a022103c63741799eba16a480e8377006a04540bc84370316430426b41799eba16a480e8377006a151c8a2825d030e12cc7a389b709ee04540768225034605e40b28d751c2a390471b8dd31c76018406b85c388062ba20bcc14502f238546e28daf0472170c7014225822a03f41128176936f04541f38a39034e08f407e8178830f3d742d4901d06ee00d42a391451352189c09a89b7030e26446574187830e00d20e9ca5d067244720c3c00b07e2271c05181350866045412e8145037e0644083861508ce11b41e581870f36091415581d308223dda0c3c1ff0bea0ab411b855f030e2f2c71fd10f1fde136c8894bcb8c5a19343c886b3068a29747548fd2938f04d408a81ff1baa05dc11e846d0bea16d44e38bac936f04d42198445022a07fc1bb914513520f9c51c90111d0206a4156823d046e103c7bb911b196206fc5e5862b1c7e26dc66accd5221d26de3268f63136e1e2271fcd5f1c7d3d762d48f5ca28b26a42d485270a8a151c82b83e707b2450c03d8b219daa2c8203dc095018e074c16d807aa2870b242e685f4935316a44d4441385b60b242095091864e0774634447188e22caa588cb8b01063a9c84849c78d262c4452a8339138d45061898237227f151c30f8611062d104e2f78412a27b020c121513b9dce1a5a89cc55b0c4541de19888f298472524199852a965b308c0634b21906e356419987ea94ef3a7c3498789127a2cb449f870320ed01ee03d80ea8a5729dc590420d8a5608342a351378c3e184418a50278b92174412f46f18352069407b86f097cf016c0914b91a04e2e445f34a4186622902842c43106d108763239084841f087410751359e221192238cb1b08e22cda7dfc32b0352069408c8fbea2670ba46214e0b849a09aa16ac4ed05a936966d28d611c1635423a7c74f0b0d44c62e485989ef7190c7bd4fbf812200d27d6c5270b5217242cc8e0f8b2e15824d7c4dd135d37ae33281a880bf046c02f4d459c1e35146f54ef79f7e095a6d1c0951b452d2e30e86110a562d2c23587e31ded28e67d690172021261e32c898692d70ccc198896a930f264429f4983930613744c349b78e06271c19c8f59136d271e4e38ea9147144be08e81e4a25b0cac08c818b034d43a60c590e8a2570a8412d453f885e14fa5a5cb4b1cd944a615082a50b31449e1508256a24b01742a251238086328a884c0fd027536ee488896711e2237c12687989b4f354c3d84da386be00d26abcd57157e12245664d57890a44226a9cd571b4e354c0a68da29ac703bc0964d579ac6355c0a98dba9ac7051c0a48d62a02b40540055121827a0c62889c33115d929de53b848f2225083e195820ea23f0cac30f8dcd10420c0c08c813aa0a7414c26b511d956215cc5524aab955a138c555511b88da11947a34ef78c2218747bb8ef6a2333a6c0d14a418666290426c8a42a0af149c2d48c790a9a07c482b511787b60fb2376c6ed0625295652a84e314ad3bde7418ef700694456720866f1c85444e5318a69090a29ca887cb2b06622b5a107c20f1b62443a888c6451322188a5d6ca4d1759443e08c8302a21b0cc451d4fef9fde2caa588c62d0c9a1a4c3c384df1cc6308487d473b807201ca2c1ce431c2a38c471b835d0aa2160c39d4abd96220cc455e510b8d1a161a884c48f1571441e18c91058202188a881c6471ef544062a3861f0601415e2a685cd04ad0c1e2a3861f0a5214ac1838f8f823200d22e0c5f50b5217ec33c865b0bc6151c638861d0c2217047838f771e8e12cc71b8e151aea388471d8e41171606f414b808d0806018406a8f8e9e0f3c1c208818b09f136c617582ed006926461778db0890726444d78483133d38f66ea8e9a88bb117422b86229bab04d40b94db185e200d25e5ce051c6638f46bb8bcb1b6137260058c9e924b2494490849316c12496246848512492cb650489ee96232cb458841879baa385c70381871b913c1e20881888d2718b43494bcb8aaa00e4665475f82b21d7a5d6cab7067229825c8c4e5179524fe5c8893e89233c1c82b84911759104e01a80c7082613dc0c584d694bb29742df8a5a9fa73f4c4f24e3f8cde38fa87fc64708660bc431150eb8ce20ce487550fba1f619c287ece9b034d43ee19983311486138c5204f45815a0fc2659c11d06112e763108314969712f465984b2957b2af42738aba947f0cc41998a3e96432c8453f4b0b890a28f24a4c94916362cac2418b4a92932c2c2448485162124fe5c984e7173924f649e894909ce24fa23bcf4508ed43e6553833914a129361998331149943de32090eea1eb03e407d8622a1e70694878c0bb03c943be178831483a7074c063416d834a05b40d350ed83ca0682875cb2d15593d4e29385a71ea543a621b84d29447281c26e8a22a1cf0854143448b891611cc245848d122d34e60eb81371a7143960eb8bec922b120449c448b963a120448a4475a1ce4394245847516e5264e5e0896908ea2f72498c489092a24c246dc0292199236646c8473091a236a46cc99309022362873cb9b127611fc5b450e5925e11c44a349a1933e268423a88dea1c7) (ReplayFast.packedGroup 6 0x356443684498bde223c226844902521ed42588e308bdf129466940b7816e1ed476a87f71f9241f4199884a816f01b4034874b0faa090c108806d00d2091406080b700d637042aa88ad0c7a29dc68384190bde0b723a5c2f50faa0514011801710fa048c087806b1b4215544568d070e952aae036806b1e6129de036856094bb33ac12f46d3828e1b4a52ac5a1226129060568c1e94730cac65949c7864631a24dbc67d1d95230e0678cdc8faf169473b420d8b6208320afc0f502bd002603180088da706b46b146cf875200f40394685829a3af41ce8e850da600440018c24809f013c74e465f91862a32168c4a707850b0e16882c3018d174602680828b870ca43eb45c18a8a40741be455b854a40ca1dbcf890be10ebe2928d2a831b0bc417786451d82149485b837d207626420c3cdaf1aea05246e240658b5201941958219220101962d48065065a02b410a8fb080cb26a459085a900ca349433c85fb05b6063431383af030e12e21d7c5a90cf217ec16d81d71cfe3dba0c6c6791949061e33c85fb05b63de42f88d25018e13c4207851507e206746e4407b811e02541f9406580f626a47ae84bd00ca008c034806b016e048c0f2886710ee35648028da680cb01ec4d48f5d0b52407429c80650a8a1874294852704ba061c0c682c9006a43a482a84fa8593024404a84d6831b12f46788dcd006a03d409c80fd01da308c7158e151c62374c6d78359072a060c02382c8830f16a4032807b097a26a47ae83f51d4e061c0c642c986e21a1436a41d3876e3b420c6cf4709ee38ac6ba8e41075e2af20c3c5450a52149c5a58e8107d9019603d84bd13523d742d4901d06ee074c032861d0a4e14942a0818d030e43a40c584d707ae13ec14ac1391b99061e0c686110c3a074c25e82950592061c27b8f4701da12f452e418787ce3ebc0c390f28593184430f80fd062d06360c680b90592409214acf17031a04e4233418d846a44f416d823e80cb16a480e8f5d135201ec1bb81d300ca10dc0c584d707be09742d4901d1eba26a41bb81d3086e062c26b83d707ce43a407680290c4e06344c384fa831b12f46118e3b1ba638546ce8e3107f602240da8183052e03440338ee0826304e418c41059ca60e8c6c5406580f626a408285a9203a063412e80650a8e3d744d4807b06ee074c07684bd0c4e04c42a7855b09ee374c70a8e4103061b3c7a482951c0608dc11c8a391c4235d471b806101aa170a2adc4330c860c4407f89c6862310cc23341318b5240740c6825d00ca3d744d4807b06ee074c25e86270ab613dc098810101ea03fc5208a55207a197c31183111ba638547208e311c6e380c18f84c90aaa2b9a098c3770ab613dc2d4901d031a01942a38f5d135201ec0e980ed097a04c425e85a9203a097427b91411472374c70a8dc51c8238c471b84c91fb504c60988dc51c821134718455b8b5240740c6825d00ca3d744d4807b06ee074c07684bd0c4e10cc2ad80f501fe29040058e371ba63854311818308c21b547208e310162160e20184c90f65156e21984450b52151c07681310c8e119a098c5a9203a09742f18dd31c2a371414b81830d9e3c0c098830d1c0608dc11a8a390556160a0c6c0650b52151c80e8f5d135201ec1bb81d30052189c2c086571f5a415c1ec914304ae06347a38c2303db2644881418d8b5240747ae89a906ee074c25e818d09ee390471d8e3107362af20c6c0290866063407a903d018e19947fb418d88ce191c11a8dd31c2a37140c68e0280cb01ec4d48065020b252424883311aad01962d4901d0b8209747ae89a900f60ddc0e980f7020a040c07e80290bc626dc25e84f70b52407412e862714ee153c70a8dc51c82346488a808b052e06e431185d10ab6173c7188e03018e101c0f680c900c929de27b85a902fe151c88a81ff0b6a3a4c66f81e51aa624f43498dba94ab19244e3cd190c4526de08280fd097a119c30791351c2a0a5c2328f070b0517062d4901d1eba26a403d837703a603dc07e854703fe00a425e905707b23c4489a91432236095c063859905b616d42fd8665162229dc66a441386622b1a0e9c03517ce024404780b521d901ee8268f5d0b52407403d85450c3a185c30f852903a62aac01a8e83012202540c48d4283a716a403d85450a52187c30e901d228a26a47ae83f5011e00d408a841303a6041c0998135096613dc4db862d1d3e1e1c73191150b6a1a4c87d90eb14a9074e08a85a90a8a0fd407e8191138e14a4308861d0b5217041f6407b9eba16a480e837700f6187430f81d31556368c01a809109ad2aae08a90e90316041c26b813507ae13ea0e9c07b0a4a0ddc8a28f5d03a602f405f85e109f22d2c2598f472229074e03d854106ee16a4638841303a51706740846a8827184430e846d1e8e04d423341d38b5201ec2a0837718e20454292861f0c2e18748a289a903a6041c09981351482104c63785b5136e18b474f86930f0e24fc55e85731cc6136c87d8b3c882716a46388135022a3d7480e8627034619b40b284130b8129061f38187034d074e2d4807b0a820ddc63885250c22187c8a289a901fa0c5c0e949c7896605da0e9ce3f1482271c0e98692938f295419c8aaa80f716a47c9807a936f29347f74179859217442fa407b9eba16a480e8377006a151c8a281790cca26dc21b818b09ae))) (q (q (ReplayFast.packedGroup 6 0xce43f448a390ca361c402488b811e024c68e47ff8ffe222c4514d87865e20ca451c8a322653576199886498df185479748a3914619cc0478019012231bc0408e75188e05bc0d04c6f9146006405a80830ce602fc05e84190d9218f46a385e118de3fe467a48a39146357404a808f1cea198c1f84d5d817a00ac31e82350c2a02d400c87f31aba12bc36480829abb02f405a801900563e4c33585b305ba08fc10f830302de33d2451c8a30831222e4458d2d9fca228e3318f929117230469288d30ad22334322823117e5211633d8c90903f228c26d888a8fff1ffc422881f119a208c772833110ad207e3ff881f0ad234b488d4d5b90660cc44324d2d9dca3fa442e8cef866220b240fc8c1103e3b9419888508fff21146b887ff017a00ac11a80930122359c6ad87f3063f0c7c6774d29817e02f404a80931a591ffe2aa87ff0672208a5f9c0bf017a2fca422c8452275225e39a86b6908b44f431e80bf005a405405e80950126024420c8d3d0cc619d4339877f03123e5c26a87e30c3a11ac8a280950122211444b8d871aba363418f8d28908b28fc4225145812635aa8a1c0bd016a023c0498247050e0b7289ec63d226144ee89991358c8a44c2899c80506661fcc4324c37864a30da898c2310ac6187c18a511d918215a488dcd2511a50f4605f80bd0bba0f442f04c718b5e31c2887c03300620bca881c211147144061eb84ef09a143ce04980950ed143162538c9ca0fb039466f505787b2106a82ac6610cce17ea81cc56b12c53f6e3138629144b437c512856f14513f4e26684f49a03035c06a8d009f631034208841a9eab41f40ed84f18cc213c40634c2f87f610725dacee30e452c767388ae693fb03446178ae68d9f06e46b144f381ae1b3a24cc43d0931120e314862513fa189c2418201176a3d545ff446388da2c7423184f3021219a433086670bf60b6c68a8b638cc2199c7e986050c163ec2279cb63087a189c31284f296c7189c21e8b630af215ec5d94b638c4e25965b1857516cd13ce5da8bc10aee2da2231c46d163a3f4c31386250c523f6c82b84f31f36118c73d903912c939ee31386252181118e82a846289e313c473d507d8cc2145a7cdc46d0c4e41f424690c5194e3e6c4ac90ed8ade2572862c48d090a3f242b58950a0fb11b43139025194e417c2b590c5174d417e5d48493126d40e683e8a2b0ad228da800c8f10402257a7e4c485091a254a7cdd0250aea15ac82f446388c613ce08486691a29118e305860508da118c82b8fd3200201fc06384f109e63f247cd9025207243ae242848d12a93e6e31386250c523e6c83e90c1976a2f0484bc569177541f6313862512ca043c4b4856912bd417e2468962a0af3f4c30486050c1615742b1846708c608c415584110fc6031c03f83c2a0ab19843338f78a07707540be50398c4e18942b785751821409631390250ade15d45d750258c4e3fde5d9856b17713f6e23689989fa71814305806b08cd2c763128b1d087a2e6a58ec43d0c4e19843338b950aea2e642fd82d9163a0cc45644ca78cc2199c6534fd18ab617c2653c221194e32624a0c48d12813f2630286610cce182c05d8fb19cfe118a4b2c6250c5225940878a30957b011c55e4faf85c609341904fada1ea00d276cc2150b623b625a9c2150b62151a0f6c1ed0069156e208855a956310442068c26931326245a9824d15613e261f58efe9eef00dc5904f438a060732798c66b03493c5e32c866c9e2303bc0d690389e0f40541af800a94ab14b452a4eeb8b5e152a770c5c9184d3b461ed8368973b184c5ce4ecd8c8641cc85a803494b72ac419c8a5a9d9700f41ad8eeb1d87032c03a46b7835e036c35b46d98552097a0e8c0cd192a1b640e84ec186460d5237ec1cd0ca61bf275ecec302b205346e24e9381e604b273bc0f30309394e19381a49c7f33ac12b4e3786ba10041c44e31806e01ca715c64107c9375619685a71f6d1d2606d87489b9303f409e4dc1809a048a6ddc0e503c930465fc8baf090a30423bcc3990ef1369e2d48cac9b4303d409f42f9821e0be22ecc2ab0bb131a60ea832718d1362e1fc841e9aef017410f4d538c7e425a69fc2191a7e0c0433586651502151a69fc6150c3e106433185469a5736c401a811706050b4604082d09343086429283010cd6151a44ec6591139236646c89a099bb18a4899475989d60614773875899ab195c2d287c899a72bbc19c8a92997f08c43228cb38a5a157a652c32312f530961918c23843225ea60fc1d501650b162d582c51cb61ff4056832d06f60a240f8803497973a042314b4b80ba368a59ec4dd16452c860308fd09623061489d807295cf10041ae838683f7096c12b81fb08352af61ac8393087e0dba459c30d1c0522b610f8240914f18c4756488f89ca071a403c0b709ba20f23f2c7e50672201a3efc33306621f7a434cdc71a7e35da406cd5910d11fbe05b8ed509ba1fbc19c880c911b034c0e48f4300e521f603483be90db02dc27284e311191f566ac87b589ca21a205bc0b711661ed43ea88ac9097191c76648198a4e168c82f47f78c3e184418c47d59ab221b4034856b1ebe229a3dacaab0fee0ce440c474b80761ca22f7c3fb0e51112665f8074816f1124036806b016e36fa224cfc91daa1fdc0e384df089102de05b8ed50fed02de05b81c709be) (ReplayFast.packedGroup 6 0x33be17082f90f123982676c3df0f2d32f62d98f4499572e44338416d8b6e147c0b64c598b62085470941bd87fa06f435e4805864e316236ac80506660ce447e40b187fa034426481850daa1b4405886a7079a001c04d489b81b6226a5c1c3231d492e065c08cab17062e3a65cc0571b4532ce2eb85df081e1532627c3d912d52fce34f829d8d120a72585c74308392bae01e83a900e9296e0b3813c851f0e7403a4013851e0fec1cd855510f21d0c78d8f490025291e20782a50f950a0e1fd8391050525d62068fd292db164c36c496b8b4a309a2acc559227122ae0d888aa924b0ffc14f8ef08ef30fec3bc48f581a60564039400980120e1a46dc3910eed1b1e36387350715234e226838a919f035c59048cd87f20d6c1e748c19ffa15fa458c5e91ee522b607f910491570ff47e047cb80d21f2a451c1af05221af244fc08b052e3bc244cc1671f0d222e38a8cb8911305a4441c45b1b9101d606b80748afb15f41c4487981ba17ac210457d9ffa15f237ec343035e1bf2436cc4f08d5125624a8d7f073a392a24ac391072e3622248c491091f24948028495091e24ca432c48d09262e9a42ecf6916a121661988ace90af2eb4428c7e30ad621364268a5906722aba426c333066229123f1ca5b06661f8a423c96b12da0ce44ba483b9bca35840a88db8905b20b4198880306662c2a416d0f9090a295c19c8aac905310bc639482386b230e240fcf65083d206e2e48cb2902732f4004880b80220e1a402d07711e9200e19883331485200627c87f9018d1ffe199910c8feb168489485cd0be51fa65b284db16e91f8e1988a468f97039c0634347800a168433985fb068e0b6c73f47c7803a00cc1c047b580b60cfa1a3cd590b421ed432b8fb70b4219cc2fd87b500d601a473a84af0f62370c76a8da50fd60d1c76f47b58f8e071c26f80b700d635643da84e308d610bc43547c7838e137c309863f18e621b23d3c2d9048d1e7e0eb90ce891708c41224021823a3452002cd2500423e4c33585af0916137467f8005116215d445543af8b5e0eba245c005111215d444140218916023c04880210341122e692848b000a359c3cf8575113e136c444479f9132136c441448b812a023c014848b15d64332245c0050ff207746a1850d0122025426b861d0c16137c6788659065619b43e38d25012a024c24585b5098616bc3cf8333100216e4401479f90a215d442e478b8f163982245c8850f3e1e2c24587a71cc21fd2245c6930666122a3e3c091012a135c3108613005233c409e831680430084047802d005200640158fbf02451dfe2d585f08eab199467a40858b6639aa002cd87000a34b4466911d010a361c0c4c2e904322b62002c0850ffe001403780bf017a0254048913b1ad618f45f984190462198c33286750ce61f8c3be8189228617748248211046e1874235875510520cc442c47558eaa202c409881b105a1f1c2728e268eab33b43f445db8c2a187c2ae416d9c16093488586f2810b1ffc03780bf017a02140b6875510ca20142ed864504621dfc2b082d90ec5176e3ff8085100a1d54432806f017e02f400c802b0bb60b64123821f21e6369a2edc7ff010a233440287cb012620cc05f80bd012a023c46985690ae2230443c90f3119e176c2db824d1c3a365c76583791c3120160b687ff010a1d54432806f011e0b2c67e8ed9048a234c46082310ad223323aacd25068205b43ff808500de02fc05e80b50126234c3aa87cb05ba0acc3bf88cd0ad2230487988cf0bb616dc88d8e108eff0064015864504623afc45647558ffe0214469834102da1d544608569119a08c440f906a8eab16c410a888b1c263fe20b6c7ff010a228c682816c863f1dfc263416d8ffe02144028d5d064e236a042c0851ad63474676808582da35ac00280bf017a025404980910c823f947f491310cc619d43bf818909aa0c7c67788230ae202540478085012602442dd8dd11bae363c6ec8297066e10040658f76863f024442e8857109a211c2dd84e31bb505b66b5875502da34743208fe91c5644c442e84b110ae15c441d416d8eaa34b405e8d6b017e024c015816d0c7a351c11a85e110460c7c6ad48238662208a0b6c08f01220f9420c866502d91d560478029003202443aa812303411d566b580b503ca167405a81e509561d526b5cee50fe52fce31e8ea317e5359e2d78f928fff361c69687fe9ab735bc2a985511be91ffe6ad87ff1ace222c3e590f3119e024c419824d1ad61ffc6b3888b0f9643cc4678833049a35b446680bf017a023c0498df7047226a42ed88d30b6e38446cb82691bd937de3ff8d6711161f2c87988cf106609346b680bf017a37dc6d3c5e11b4d37de6b688cd0ffe43cc46780bf017a024c2ed88d30b6e35be6fb8e1a9acf35b46c387ff21e602fc05e80931ace3b9416c82cb119e233441985db11a61f2c12685b71ade386c11d8df78aaa37da6b3d0e70ffe361c7978d6d1ff20b3c3e588cd21e6233c0498237047a359c88dc24d1065439e3ff8d871e5e35b47fc85a90a8e207e30e82c9103d3fe679788cd017a02d416e88d30b6208542b8854b06f221e2797c0bd016a023c0498fe51fd2198c33290e705b935b66c38ff30ffd359e6b685551acd366e30f85489127224c6cd4d8d8b5e384a6c3cd8719db0cc46768d878fe6347640587f30fd3)) (q (ReplayFast.packedGroup 6 0x33126e6c1ff1c3136460188023118e1ce44bd4be18352284e33583f49417199c33085f094132c242bb8ac6928f024406348139412282c509426384c63642006cbe109b62ea2004c813001a0022363c6c702591026204838a8c33191c2338dcd0c3218840f6421d8b5a08820f6c21d03d9121e24389469dc3019c2048f1c9dbf19643118ed9886e3b626bdcd7b08623eaa76cc43500692a8e5518b5b065e2c2276ac5b307e93b3e1ff85e9084136f629381df9c622482075c1df01d536de57d8331169d36d66da81ab036636da6dacdbd1b693b2e2d3853504a61662761c5e512ba40e44b4481187921662194c32910213a767c28c06922b11cc48a4e93886e041a2b3c0930acd282e2738a0a936b01a40268fac936726d42b489b29d03033c04d4e7b86e6445a726c08b051a3bc2724c3df12d5391e09c81069c6317546134dd5878620da6ddc207042600d20f5c35903d5367e57a856f15e1362656a856f15a127e67e389f89b03187c17890789aff16d415685f2852f0a6c14b8df29afb1854306861b0c422972227c0ff028510ae21584e7089d35ee3218d9e9ab708646bf48d3880e234a633c5af18cd1ece20087b291b70fec46d4d318c86356a523c095148d30762d583ec9837195c6ea4b93a04a39ea51ac0cb1c6128ce01b8ec2945b05946dd4a278c8642d250fc5ab1fc11e562d18794942b168477049f58cae183c30b85630bad27963238f0c809f01a4027430786560c1a29fc2f1220d073e0ac81ce88fb196429f447588fa11d24e9c0591d39208e0d98e92892b0cb489343b3899a3a021d4c39510450e4e1d4849507420e641c98d7c87530ea41d983ad074a36021d9ce47076635ea1d4c3a91c91270e3138d30907707c436c47d98fb2423c50f47d993a620ec51a86750fb23f9468389c3066627923ecc9f50fb228cc2b88a2c93a7274c41d90c91469283633e851690771f6441d8a32940710442ee483ba08a20ec2ba8e6f144d274e0ee89d28fb7120486b47d9940628d43ec89f50c9601942bc8a268fb3306c51a85ab172619e43ec87db183a08842f88f7908da127c2da8a0d1b12285427386929b13196428a80e9018e103c26a84d10c16064c3364c1d97263eca60dcb930cf23d8260cc20b1b112e4e33c85ab0be2280c51a84df0b6a2e4c2368692940716ac50184db142a19647db832713a52e4e2d586790fb21f6c23f85168dcb036437243a9875239325b0cb61183616fc60e4b618b7216ec60c4b2d8dda04ea1f1cb2d07c6031a499c52d0a62097a498c52700ca248e1bc8eee9243153420d82a90bbd11f6490847d126124864908481091a2d72490c92108e6248a23fcfd10bf511de23b908316c224cc23f8b929d8f016c1c04ebf8a4a406275ec0e903c93ac623380f521c53a966ee8dbf029a35a273fc3fb083d12a625481c111fd39d62498e9e9a1b343474f46fd9a221dc2347c0670d1d1b9637e86e49cd70b5c1aa4af795ae137457b4e4b9782389e26e8c0a8d0b0fec3424e1d835a072a70dc61f05e20bbc1be8eee9c330de47754e11812e09946a24df7805e00cc63883809beb016c3b5405780ae1daa6f6c5b9212907ae04481eb20ca060a39bc1550e923b3c39b4397872e3762664c4031991376e14783fb1d8d014e0d28053034537666148ae69baf09348254dd181f63ed266ec2e919ba40a26e1c679197536e63148db1202a188a6d3c64304623ac409b862108cd367e25384669b3728fc5294d978a9a0f9c1434b8197023c8c6cb85790ae6303a6cbcf231b2e305243dc5a510f5365e29c8f2321b1363e019825704ba0aa4787468f904610243474d8998ae1522635c4a718d5361e2d58c9e9977195c65d45c18b82407462b837d20c1360e2588e2a85a719ec2d682d28ee717343b94d7f9b363ad26b7c323194a01647524d6d85d2047c1824d6b846215826adc52f0ab935562a3866b12f5354617490b29a5b0ca4108897a890f3c2c243848d09262e4a692c09500da0aac7eb4d159f92417a67ec095081a031a5e9c6630cd60d32243cf0b17a63c2c2438b9a99df2f1c2728be092af2f245f2494799de255c49d846f128d061e0c38cfd1b3e055c6aa4cfd82a2052c6a84cef99de42944994cef890a3ce2669c6130c420c5a63ac67d17870c9c63a43a9892a0ea46c1483b945a15bc519462b9d7a20ea127c24f05ed0b163228d15058a334c31e83391cde019455f857b15e90b1668a8643058a1e24692862b0c9a11cc6ad42c59a2a0ce468a8d5b058a2f0c26d8ae497873454321861515b611cc2138cfd15e6147462e882113990b163218d151a5a356c3b78bc315b625f421387f90c86429474f87870ea6345405b862b0c26241c0568cfd025233bc5798451139a15e426f912d157e13441e383d707b6437416285b915e92f0e3218bc30c86429474f8d151ad6139c5724d6b884e1e1c3a9862b08a204a485e4d61a0a6134a6aec615104134b668a8d2d1ab70ce45664d2d9a2a1c0c7f18d2d1a2a0ce44e64d2d9a5a11cc74f87870ea6109c68a86430c8a18f431586151ab60ce441084b7120e04a422884df21d204fc6e24d5b89b60ce45724d2d9a2a190c692c33915b5347608a88b69a2b191468a8a930aea2a6485d880314ad3456322863d1cde29a4032857b153133f62d286430c2633f46394d05a1c205ca67ecab109f5) (ReplayFast.packedGroup 6 0x2784597810f114e2aba024ce5d0462191424683311d3e1e44359878f0d221e1c3a987890e9a18b42bd881d139e2b7408782f9084e070c2b2844305be0cd419b8049063a0494228815d09d22c82609c43118ea15ec2188e931626304c48c4e939d260cc44844e938af610c46098e1b86622b02609c1d70462191400290b7095a02040be811b10a60c52218ce1b17fa15bc89a8bf8818310c431786290c9a136c3c38be91cc619640608e911826418c2684233846641aa735c18b1d2539763228e559e820cac1748005118e36444bd82311caa1ce270dce1b09ba2eca72aca272241386e89a856f09ba2eba706caaf13c224644228b229c1313745674df7919230c26f3c53f224135b610b8d6c89cb139423c86929bc7212c6524de196fa375626e8b669ba310c446241e383c639aa6e5c2ad10d1371e0a38f1096ff2dfc26e8b689b770b646504c9186463fd21c9cdbb06720e4a55fc5ab19210e4e1c98abf09ba2ae26ddc39314d3298c26e8a6887271ffc84883929b730cb457f4845891a21126d8c24d1bd910a62368a0c872710a419c83929b4b3b140d14da388da14ac506c1dd14190e4e1c98a6a9b03075c0d18ec502ed35ee5318d5989b6299a6abc5d30baa031a3ffc7ff1aad01c601d80708fff1ffc19c8aa49aaf44345274ceb99d6097261ac24d186934ae16082cd018d30ae06b8c2a99fb2d2c20b48439d5218cc0ff88431ec533762fc8e9903fe042466ac8b71f7a20f2667cb7b09b22dd220bc32d082d32e61218c71047d329e121823f00a231c6073808298af442481e442988522b1a629c23f0f96090a19dc2d70675159e2d58fb308fe145a00bc0170acd251e00b89468c33005c30c4c31802e3b7a60cc0171db107b600b81ec96bf005c6bd49d3802e274a5a5c0171b752aae00b8d8087c7005c1f1447f802e11fa15ec017057929de00b8e1a9323005c67e4987802e37da468c0171ba1232600b8f20918b005c85f48bf802e36e245dc01719b91dce00b8772916b005c65c488b802e222a459c017169513c600b84f0915b005c888488f802e315a400c017100121f600b8f548677005c19d4877802e3b3243ac017194d21c600b8f9a8587005c161486f802e34aa2adc0170ab5170600b85c0860f005c183486b802e368a433c017130d083e00b820e90b7005c6d84853802e2642425c0172171203600b8c7086fb005c1be47ef802e333a3f5c01720651f9600b8c308fab005c6294739802e1ce2063c017018d00d600b80348fa30f7476347c18c520cac65d47bb89ba2df23dbc3270f091ec67f4896e8f5b355c563448f864e3352234c2cb107910a656085751589105e2d980ad050d0e4e538857514e50c3605681a68533137c4db41c7a252038c16e4127802e0a62061c01721a1030600b8209217214cc76f40b78b4e19b2036c017183101ae00b81211f1d01a633c85f0804f08cc869402581ea04f2011c8ad0279005e0128023002e01ac40684a10c7e02dc0e384df08d610bc6ac8b5e804b1f4400b4023804a008c00b888f016d008e00b84ab004500963d68017004e00946ac8d0710e2424469f88750ad221ba012c4450049009e3f787e4804b005c0e387d5016d008e2ce8017802e049c45987ef004a009c53b8de300460e4c0914027882e009c45987ad002e1fbc011802502460b6406180c100da01ac034830d0c5611a43b18643096d105e63a87ac804f22cc6f187ef004a3bcc09380170f5a009c55985a50046048c16c80c30182177453b8392824f105c1bc8126804b1eb419388b300da00946548309191a31bc1c94025882e049c1bc8024882f21f4093439390b61eea186c7ef0f6e1f02093c8b30f5a1fbc013806b00d2049c05b84bd061a18ac0c383491de6399c76983931dad0c363f78127097a21dc24788b30f5a0b64036806b0f62105c704830d1b95049e3f78f7d10ee1eb40ee87ef00d601a401180171bce18ac084812308da12e442584451ab2378443387eb1cba136c3c4878f10d61d3434884ed024e10a23ddc8b30f5a0b644688853117d1ede3f788b30f5a0b643dd806d00d215d412182190f6d009645987ad00da01a400b80250596087c12147ef8fde1eb4035806903aa05ea42dc2190f5a0b6445d88b510b622ee2b58575118922d63d682d9043222ea3f7c7ad18ea413425687ee916701b4034824490d319f41938f2c908b043c756415b8b562112093c1271b8e06c40ad442989fe1eb40358069085207744344429880e10a23f2c7ad0046005c09187ef03ba1f923adc1ff1e5513ae1fd83868853136c275875b1e361ddc1c384290885218626f869290b715bc45a48538ad22322421c2ad107b0cb405685b3051120de05780728f4b034c06a8f62861b01b4035830d06261e923efc1d702f51eb63d6806d00d60c4c3ef4807916637123f2c06b00d205cc6d28f7c8fa31b243f747ad900e1f443d6883710c215bc4298aab0fc920de2f18837018603040368e970956214c2ef85bb1caa155470647d188da3c723d6c85b100e3c8c430862d1baa210c3e8846d090232640eb87ac8fa337544218f2310c219343c4874d1e3a20dc03484ad0f5a20f42138f2f0fa2043c1df836b08853cbe01386290656361a6eac83700d2127c6ea4f23906e01a42558dd49e3b01a46ea4f0d80b641ea785c41b0a9a0aa471f4eef86f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b42468c9316c9180648e84c10af615bc56e804915ca18043178b648c030124087862d1d3e40dc2b287890c021d360ff874d1ad524760248ae5098215ec56e8c130c963614317c49f1925130656e80491826013c57280051a3215cc260846d0c5e12346498b668c5f24e449684db129a16bc27690e90b811306027804915ca304c56e8d190c5e15cc26081ff123a19342b28789021e1c0c7ac8d88923b2474198890e89832b7402489431826013c5728d190ae634e4260848d1c322d9a260c62f0c9a1e243c3876f1cc6369c5de8fd9200e0f1c2608ba29b4f19343c4874d021e3aac3008d6b88860dac7754d399c3224b268ccbb912c6043c316848d1d5a2c025d1cb0517452476496891d19e7127c5064add809233cc1058add0c8e00142d78aab0b8204e418b4953926e13744a9495592aa137449c4cf395ba38640244cafa1d62eac24989388a7714ec5dc49438c8e189c00286570a4e168c795879512862d4c80e835111660d847854c13826e012431380051826086c1058caf094e1862657c0491826082c10d81370c4e001456e84a30c31327e2b98a2f17722c042448d0c95bb013c0248ae5193e15bc2bd8add16f5327e34885731bc1304e02485af026e44fc0244ae58c8e27e21a8c21b041600d2027c0490b52013c1a8822106f211ee23d9066955f0cac64f4a77956614524fcc5251fa9013e1a880490c96013a4c4c06b118d250e31386570a4e43fa4a0c9cd0662277a027c37907763864002891b14ee12dc0278cae923702047af404f896e248c29486110c2e18743138139009e3d7a453c64b00c91e7e002854b06ee20321a8c64b00ca012217ccff3009301245728aaf19e618b43cf82f90cf227e4002844919420d446098e0c86a316ac33c835082fb05f44a08b948f83250c5cb8481126d0be60248ae518260be21a8c2e90656364456c8d03046e403c45342f980922b942b3846d0b5619e46509135155e33cc3cf856b043a27e4592891b16620be44f182e915b21f04681823d19c626241a84943891a11cc4a14cf3893e159a557caaf15ca44d44fc8bcd0092304e6098c9988da159a609ce9f0f0e398c3168679089232842da82ad0ce23adc7b14bcd969a15cc5894ba18af23d6a5a1c4d917412cf64a8848512692b9657289f9167a2bbc1988b42967b2b9459e83311c112cf64fc8b3c95cb44d42b58ae5179a0cc45784bcd8ad60cc426e8ad0969f287426e8a00968b13745cb4ae593f215ac570d135168a13745924aafa26a15e42b58aaf15852b7626e8b64955f15e42b5913513f20cc458a49f9a17601224f8cbcd17bd27960af831283f707ec26349cf8f1e0c624b2c5a10b9217c2493d0c3174d22e67e588c8914f14542888a5b06251e3e174813d01ea0c0a3c0c0a3018d015e1f6805707e11dfe26d84dd15c9159e00286790acd112633c877e870b19e4650421d859e087219bc7d519310b9603f80c682f708c432290ef209d0126325804902f60b945c0878f0ad615d45dc849f0aea15ac002838512c61234316878121be3f6c174832b118e2b646c88d190e72279426d8b0517dd0c7626e8c0285cb05ec0248579063a0b942ba8337125a2d9c316864b091a1e0472e89f8863b01242ba8579063a2df42248048863b05ec72e80490aea0c74236842b009215d4118817b18de42cc7f8852d114e24e45d58bbd20b239d46b585b5046231bc3c4876f21ba0f1c6108cf308b60c72453c0490c5a15d43c0888589ba255229dc4db17dd05ee89a8049110a437c17485750ad62f6c29d89631cc21e243a68481000a0cac4638ad91b22030c08481211772082426d842717de110c60c817a910b01242ba91350ad62f6c29d896309020be45dc453b809215d489a856b177244d402485750ad62c04024856b0aea44d45ed862d0a763d0486f453b884e11cc77a853b0f111e06087864d0aca3aac3c4853d0c023be229dc70305c63d6429d878085f3109c08786311dea1e243a682f90ac91a463488c028f1f01242b58575226a1e3c601485988221e9615280c68f1f15d42b5869189ba2ee2229c4d917dd11262ba85791ba910c65cc8a0f128a2114570442b8386281217cc53d08850b9e1988ad48387137451040c1965213745a44049809210c432582f917020b9c6078005070a25745d9848d0c5e191c0e18a2905d20cac463811912f6048406080c2870b127c69c42f985ce01242188e5d14522ecc172895d0c5a070a173c0490862192c1738b81093e283417c82e78c9610c4024857b05ce0e14493862d1cba27c44b2884515810e160248431066f127c18ec647000a08c485b8ff11ad641cc29682951f3e00d45018079054a0f0402e824085cf128c09b82e5170202043ef42e58946369a16fc4e70c62398c3a988850aa210aa0bec48108e624d2092c61d20d50126024864b170210c4316831d17ae303c63a8431000a424c5a7812512ba120473087890e9a0b7c51482e90656231c6c880c3021210d45d98427088605ee1b583db2152135a092c8b9117a0e3c7a081d7095a0204514817d02f62ecc084812508e63a7c2b28eab1aea1e1c17382e50f4a00ec2248753070a114a18ecc7505f315bc5a683311e4901262188c7500910b7e5d981c3908a2bea024c0491b6d05762568a0c809310c463a804916462164024c431182631d42468e5d0092) (ReplayFast.packedGroup 6 0x25242b785bf009e2e324a4cb87009e2632453c52b132917f62fe856f15851eb60248a6d0ade29c23c8cac30acf0cbc58a452b8a3210a42bd85730a5611b42448567177114ae29585730a3210a4024818913a2270433c832f1b76278a295c5730af61464214852b0c661e442fe89b1182e0cbc5aa81dd064e013a3c8c52b0c96424403285730af210a457c832f179914ae2b9857b0af210a4024864b153a019455045198852012432587910a3214ac3d68491065e252463489971f4e12142b78b7a8a331e4428c89eb09ba27ba28cc791114e012432583930852387c75481ff132a16bc2a3851918ba10ec4cbcb650ade2d9a4cac0490c9601941c948a7809229a23c8c4290f2215cc2bd8429114e1a424a6ca7b09ba2a523c8c5730af22ebc38cc4dd1741013e756864d02121e240d1870f009d1ac610c8a388a87357c6b28d72885310a42a18049129a298a214c719075e150c4a9857b009229f42148333165110a64a985430af628140248a7d0c661c646c681ff0bf21ac43c8899508523aa24caccb71755150e2a18719043226522a1c543132e01243ff49978a86265c02489530a8615ec4e2833313cd265e244857b12a6265c38c49f396922a641978af4932f27cc4cb8ea893e701244f6ca5f13ab0cc452549a189ba2a624cbc1ff1b19150e2a18997091211b4506864b06721eb24cbc0490c96368a2a1c99512a61c642928627132e2684662854309b627b432c888509ba410a4d0c1ff0c4e01247548cc50a86136c5338659110a29a24cbc9530af601244ca81ff0e32189c4d084db142e196426e8997144126863138ea909b62a3c32c84dd1532265e2d78884932b363438c498f92c226ec19c89ca92c33aa452883311479254e4538718929b0ce455c494b8c660b846934937976613745fe492d8c9615e41c9479f8c960e4a38cc0490c960e4c2bc80490e3242ec426478b948a0cc452c47198af615e40248a9f06722bea2fecb010ae62b12260c529098116fe2b9856f131d13964ca899689830ddc662405980aa01640d442f99a2a15bc65742e78b5e1e7a10dc9d50662279a0c4c1890ade411a0c4c9f70ae628ba027c17f1f5d012602481890f2a086c02782f906f22532027c04903121e547958219009e086c17c8a2f0ae60de44fb418984360124173856f098206247f98a0089830b9c024821b09820ba410c89a11c322532260c21b05ce15bc17c84c113c60cc44e844c185ce15bc10d82f909ba2874024894d078b19f438c42e780920624024804f0982086c1738ff3145e283c2b989f706f228bc3ec85bf0bfa1e2c3b842e78436013c02482f9078a13942b78a0105ce24da272ca0505ce24e21e2c2f90092086c1e2856f09ca062447644e580920b9c024821b05f20f142b7857b09ca13743ef8a1c89cb24a44f982e79ada001410c82e6878b086c02782f9009213942b98b7d000a27dc1e2892c89cb00145178963078b08646b682e7991e355408b888e84370124173856f0af6086c1e28f2b0f2a07fc17c862d0e9a252a1e2c21b05ce15ec2b784c1009e012417c83c5176e2e5c2dc84e5175236242b7833118ea2c922feccc50df214642fe43c5828a1f04316810f108a15940ff8e191585086e10d82e70af615bc02483c50f2a3fcc4a5c37916c90f1610d82e70ade0be42bd8b65176e16e4260804906f215bc49b857b16ca02045cb84e5078a2ea210dc2e704360be402487950a4e2d4c1bc8f2b0a4e15ec2b784db16ea33b443d82a919c11f7e1bc90ca84370b9c17c804904361f7c1bc856f0092001486589610b72136c4a585af0df233142e083c70a3243a426f8ec88fbf0b9c17c821b0092254c1bc87de92a715bc4a947df85ce0be410d87bb81020efa300c4dd179d086e2b7857b0092001449484db16ea16bc10d901d06fe0ddc42986010069086e02480051dd6331410d861f09b6223c5ba86018266045473542e78982013c024862d05ce3cac0ff86010e9a2e642408d0d15a91d36087848d0ac9180602482e70f2a013c17c8601177215cc1bc8b668c03012417385a30982013c00286010e9a11b4239848916e225142e0808102661f7a3a6c2e70e9a15cc024879506f2012479581ff009e3434562474d8c020b9c17c80490f2a3cac0ff85a3009e18b417a800512c6159408481d70e9a3d4409985c08e9b013c64f8b888c030124173879505f22b742b9804f06f21eea173c601009e0be42608bbd1f022e642728bab18ea0b9c594460185f21804260804f0c5a0124087848d15ca1d345f78b76982712340878bef9b9a15923a6c48d021e18b45ed8e61084e15943a6878895cb180426e804f05f218b44228d9e8c03013c17c80490c022b945dc857316fa2d9a335c66b0b812b96572804916ee2df670c8379198a0efc11c913696ef15cc02780490c4e16bc26d8b770cb2221458c833115892b9602485af009e189c26d8bef0cb222145aa83311601221633e8e668c030be402784c1110a2eac5de8f810c012216027888509820be456e8b7d15c92e8e60c84d096fb02047af804895cb15cc0278b7d16e22e342df84e495bb013c348460189ca2e62260c04915ca2b7426086010c5e25362bd856f009227cc612891d962a0cc456146018092013c56e84c115ca18042b9862f031227da300c189145d13060248ae5098215bc2bd891d0c02)) (q (ReplayFast.packedGroup 6 0x2ebc4a58958860b0df41bf41e1858a07840e181170aea013c0028375174e0c145cf43758aea013c00284db09ba2f7c182c2e505f314bc1b984351da10b1608b81c3009215d463a884c83c3070c08b856f0aea2ebc0f084dd17f1078608b81c3181a01a42b7857503c212344ac85d70b7210f408e8db283c3045c0e1856f0aea013c1628bd503c2256425681d7023a3272162c04f093e283421441e18c6619343c387530ade15d4094842708a2137c4db8b4d065e3c920e1c04f1cde013c1628081022e15bc0e1886503c20de423683c0858b21940278069022e15bc0e182f903c338640ff8ea9169d070e0278e6f009e1f7c027800506f21be42d78cc50b82187430885290386127c16f8bca8387219431385af009e0de46628617110a38640ff81170ade1f04754833313c5045e0348049022e0dd40cfca9909ba29f209ac1e10c621d842428ff6822f013c034819f06ea045c09a837d00d2070c218804f033e0dd408b81350c66193418287890f0e06fc3188703058a13745028b291766210c84e4431833e0754027806906ea045c09a830506fb18c40f04305809e01a40cf8375022e070c09a86330c9a1e243c386310e060b1426e8a051766408c7f18109116e2672162cc0717fa2eac5108bd10a3a0b847fd41c386ea01a4024804f033e045c09a81c3000a0b94410861f0c4227cc82c83731da1070e410811d01020754318844f02e504d63b084dd1fed045e027819f06ea01a4002811708da397c1bc85af198a170430e861f022a04d47a7810703220fd208bc117009e0dd40348e1903fe201475481c2818721bc01780c2822f013c0cf800504320df41828301022e19aa0cfc069033e0dd465782c508922ecc5d5856b177241642188a051c3e3aa47f5810903fe267441e832d015a105c45b82cb05420b340d390f1128d10c665780490862190c2b3852a8863192c49c84b71732012400282e50fb600c409f42c586ea01a4024853b033e0dd42188069000a0b9426e84db0ec20b145f2852f1cfa4122218c37500d20124218853b934225544a581c288630dd4024806912aa268403483750c9612dc024800505ca00c409f84dd0fb62f421bac06900920dd463a8a5f009201a44ea437598ea01a419c83331569067e2188069033e32bc027804906ea38640ff853b11f63aa4477453b80d2012426e8a9912962882218c069033e32bc027804914fa21945028dcd1d510dd6034804f009200141ba84dd13e5067e0278e6f009e18bc0cf42df83160b520cfc865009201a43168627009e00143c089070c9a1e1c1bc8cc51c3216bc82e8c670c3a185c30f888f03fe0eec0cf850921d214ec21886d505be285c6098960833f19b40cb819f0282041a483c3c5009d0df630f82eb05da0df4843437599523ad46ad812106e9229e07b812290cb013c430c2191c3121465eb856b17b520b681c895c900b0ce456a47bb809e12b44cc437586ea216a3d6ce6f009d1e461998b228f0324545cc848d12891d865fe856b18051bde0248a9f0ad62a82318c643000a31ac839837306f600d409a8b5e8b9f18c43198a848b7f184c30e904888f70b845254449809229f42ba8a7883c3397c2ba844880d301a423d8cbd059e396c2fa901703c111ee03480ad065a0b3c2fa82cf0b5a0a241428207204d05e60bc8ace88933f7c493417994f20cbc5914069889216a40bc804f08f619e403483b7081e1be2271ccef09c63dd223dc449009e01241bc87bb0776248c29486110b521bdc1bc864b08da12dc23d90170bea40442b3c5b510c21c62224c179217610a6024885086ff219459e4179809e39bc0bc43378b52189c4024179809e00140bc846d066e05e402490bb105905e60bc8679000a11241bf8ca085cb17f410b82090acd05e6002804f0f0210a402490bb0c9621342df84b71fce173c0bc800505ca0f0a2dfce9f0f0e398c3c4876f0ec2001402784290c5a0124321852b0b6a1a4c26f85bf0e3243ec5f190f88f03012485d862d0c9a1e243b7870302f216ac00287910b6a173c423884d0f5a14742c283c70f020fc23d6c7d904023aa47ac8a488f23012402790bb0c5a19343c48703108e21343c887ad04023d643bf898e8f5b27ec4a047918bea00142b0902b04560efc1b9837b006a306415e818b07ae135a38cc42f21d240b219bc179066e173c7f346918c420bb487145fd86562b64184812110b514ae32190730a55159e19585668a570cac0028d310bb614aa2dfc32b000a190c83985bf06d60dcc1bd8cd110b601ac84c45bf8b560fb41df83c7204243722b3c85b0a5701ac18144298102208451c82eb05da085c7dc803486ff173c15e430795b61204483404f8852254c027864b1702086400285af1dd60dfc18341898c6218cc541404f88520124325804f031214ac1c987ad042a20f416585670ade15ce1998b188acf10a43c887ac8a5726540c4c04f085201242bc857b0ae606246078aa10c4e16c45a986170d2222141998b548313013c10e804f085206242b98579175e0b3c28cc21510790626325806508521c62027c5190a56013c236842919321eb42fe8a0d0ace15bc1978b18809f14ac02485190852013c0c489b913920cbc33c8dbb13b1013e29585190852229c4cb84290f5a18cc2fe804f0f22408c21d856f18ba147c5c6404f88521eb431981dd064e) (ReplayFast.packedGroup 6 0x35440418c23016a088c5c0417782b6015402e87f305ca05dc4218a390d6208e422841778fe60b9400f80550646074c0bb415b938e0154191816b10ca0c2202acc7500aa3d040ad8ee5041d056e0ad8055184a015402e864705d235bc314876b06ee0e7a23bc5a510fd0e7e02a805d194a088c7728b80872f22fc7118e351af238b471c80d5072d015663a805d00aa186c410839f041f12f40f140558fe6015410783230432203202ac055104201741cf84bd09cd015623b87f300ba0c8c31581d5023a28e447c817306aa37ac22d80550346216c71e83db184118ae17686150c4201741cf869088d7187c30a8621210a11ac1ed84f88987165c46282ab098511de16c87f308ee0c8c18181210232017431482e51ba20e7c5c044778fe618ac17f82ed0c2a017419182c705ae34f423b81d5018e39f488c462b95b21854191805d14720c2408c8d3d08ef1854310869088a3289c5c043ef856e21b21cfc63f1a790dde047809507dd0d4e0598bd320350d3e746824305d608d20f1c49106a5041632b852d1ef6374401a405d86460174082884303c5074e83e886e820b01740828a0d10d208f451c84b8820b01742598105023a04840b5817781060b5c059410580ba0c8c5c18309060608f4176810506aa37ac0a181771d4d04160ea907c80bb01740828677069e31d425a410580ba12cc33e834f097101762cd81d300ba0ddc6b3820e80bb074c47c8a0d20820d4c47d805d08ee0e04016803106c204142288b80820b23e409f839f020a061a1cfc8f91716226a082c8fb03a623e45069041027e01741c0835f06c211dc315818f09ae0e4c27b8105073e15ec3d648fb86460c2408c82e7194a139e5c5839283a7356c273867d1e8e11dc0e988fb1cba2e0247dc79f16fd23e608e903a900f201c3efca7f09ba2a6a273c34f08ea11dc0e983930fbe2e0223bc4770cf60d3c84884b488ef19ec1a78a0d08ee0d4c55f434f83aa0d3a1cfc4e7020a0e7c71948c599c22f4c2a6439d873a35a23efc2310fbd22fe7c58e8a917708ec63748ad8b4a3c2a454c09507ba030a452c61306d1054670181511b7d228e2d28f0f0a6621cc2a6489b8f3e24ba2a9c89b0aa6155471a489b9bfa1544703488f97a60f82440c67b19750f866ab822f184e0f84063439d9bfa0e74700487f9966166243ec3e1083521ce1548256898f16642638095024d21c6191867706a921be0b5830890cb19ec191823d06990d3e191834e90c3033476d484b9bd2364c1338df283c719dc69e90810c2a078c66f830090870c8c2cd8d3d02de1854181480d8b5e0ddc439480587aa031a139c27320d91f7e19182e90c8a273a273c7df0aee2f642738bea8fbf2f742738bf683c719f40f147ad97921eb23edc61f06d11f06536856914d51eee126899e8f5b2f4427389568c0f2d843034791980e13745de478b988623244564787907a105c1508a5c8ef320f472d87fd197a07c445990e91f891d664b884dd12e51d4e1b58ed48e1f416c58f470b81b6107237cd00d173e3dc2373c0d700e51a764e584dd139917de15e85f6857f1a7437f82be8dc3133478946d989ba276a368c8a703491a4625e90e28d0b1ff44358cbc8cd7295c26e8a508c672b4c26e8af28c5f0d6421e46078bae390a2b3c6150d21159615182348a77036c6e3452b8c522aba291c32b1b21148606e8ece886300ac218448581b61de21bac0db06e91206069868488ff130440640278a62009a239c677186d114631488ba889f06dc3ac443d873a376a1cbc03d072d10ee1568e10886300744c3442d81b2228a214c1b1113502c60db80b086ff127c43e437d800a21c21bac1b11e85083e10785fc8633368462b413f9b4204fc1768c8c861f2d1c26e8b26850f0a1c239848d12050a1e4808481159102962d980a51e31097e144825f050d0c1620b883d04bf0b0412f42df8db21582162c47f1f650a6e1b9837b117d07a604081e885331964678842f1189088e174864504620c643148139215e212a02dc21700b60c220f0c081023a07a20e1cacb09b22b320c4ca8714e905e61b983c08187216c061411787aa4122034c22f009f280c8164015809e01a400a87df0385005602781170ade01a400a8049000a070c0f0817914f6270447c810f091a136c5458e190b5e07fc2e0856505be06220f0c04f10c201a20e1c1170ade0054024894d02f31eb4034410b9526137453c40698092045c2ba801500d231d43c540698092045c2ba801500d22a4c26e8448802b070c08b856f0aea01a4027864b002a0b141828c10802b07840e181170ade15d402780490446042c040801513fe2ebc70f81090c6205e40f4c32703aa341200ac63309b6137450d88a511522fec7548e1f0c9a011421d810d0f12317438785230a42005430386d10dc208145778faf036a0612085c22303c2070c31981170ade15d4034804906ea19343c38e63053222044ff8ba7126a21fc5d882e11d52387c5cf8045021607a45ca8643206a1c6214cc4dd1436252c4a842238f7607840e18633022e15bc2ba804f0c9a1e1c14c888113fe24d443f8bb105c23aa470f8045021607a45ca8cf30f2107a63858129061e07a414d82230dce193c290842d0c050a6608b857503860df44ad85b906661a4c14c891886fb045c0e1857512961f642dc83330d260a644f04375944a))) (q (q (ReplayFast.packedGroup 6 0xbb408f83290066045c0168104823f176c63782ab06aa3e7408f8c3d05d60bfc0f0837302b5078602a8c3d048e0c141f2417d8f0215d40be41178cea3502082c05507e500b600f802d00d1013e0198629009e2b6441083030412085c08c8299020a0b947418e9b011e069432183ef1a6a16fa082c02d0209013e32180330c42078408b804f05db0014172404f8c8618841768d31144e0aac0278355803e00b403483dd197907862768fa90e31045e08e84a31b01016e1b184510aea425a019c05500b6045c0198a1f06aa0dcc01981171e1e00542d581e086ab015408b835500663c3c1f943558df63a8c6ae835483c3445c5d2411780aa045c26081e106e60dda0f0c0331e1e045c19180550066045c7878015175a13040f087ff1aa6074c1ed843509ae047c854830283a7074c27b8e4486470d8426e8e9d1f0a0c8a1b3cbbf0f762b5a1b0cf811f290c161088304822f00cc297836706e60d847cb811686cf00cc1d78f0f002a0d9c1c98e4b0aee42b21b3c52f1f2d0d8e5d785bb17650d8629788a50ab9047e31087da822f0d7c1b385610bb63f3456c8821096e41ba03dc4450879016e1728021804233d2019c055022e002c02d85ab0f0a0fc41f6808f01520b9401983f280b7045c02a84b11a7e01ec2eb8d410c7a198c1f6805b06c20b941c0811f0ea90d8608b84b100f6175c31e8d410cc60fb402a836106c6412420884d10612137426d8803167101ee69f80550c520e7c03d805b00660b941c087551a8e047a019c03300620d8c342845c80f7169403d8a4109870b9425ac533027f363c09f44b180aa18a433f839f07e700545d64117822e0fcc04a82e507ba00541ed8ba4822f015404a82e507ba0f6c018840f0bba175c61e82ab096212d431e8116896b015433f89f51a0512c674d83e91e6244bc87e446b807630aa232c0b90176177a17cc5d7024e16442c680bd05f10f9615282dc8603366c19c8a3f1551047e25883e481870c044548d35023e030c10488a288a33fdc5e04309a1f20cc41998a3c8603085c67241178a5e045a121c2470aca090a08fc65706120c0408f86210c2a187c228445d8b4a1e5c439841a88a318a445488ac87e73a8c307878487c315a44b443d58aea20b21e0c015073f195c38f437783c21ffa1b4c0b904690d5625a84bd0c7e3a8a034c85b1b1e01a20f0c7e30ada2132034c61f027e216a02ac0691e8201a402a808103c223e2191c5bb180107860348055094e078402a41d383a61eb214dcd570ac1088e299813e82ef338c09f406b84ae21fa034cc75217601ac5c1806900aa0c8c18186151a7a05dc3f9821710b612dc1aa406980aa0c8c0bb82090422085c0358b8306061fcc42d82ed0ace185430f862100d2031409d829b08d501a60348235044602cc1b481d9100a42121b2c257027d01a62b1836500d23f321b2c563056f165c09f406ba176046402a806b1dca0adc25b800506aa378a1a9c4f706a50d561b983ba869f279405941ed9a5207b215bc06b0c8e04640bb82ff06460c5411b8239069a196c1a78005056d0d3e191817700d6191c17f8315046e0d3432d8bd3042208c41168597062e046410b8219041218a422e82f90a6e1c541aa42f98a66131c74185de856f082402a862911160f0209fc3dd0f2d01ae85d82b702ee1fcc104806b027e0d3c17f8055064618a417c859b0c920dcc1aac34d06aa196c1b2435597a602cc0cc83f285f30adc1a78323096e19dc1a642b7856e05dc3f9820900d601541a78355223e0f6c17c43558cb2085c3f9820911a201ac17f83230c520f6c42084d1032a063c22c83550e2a198c1f942b786ee166c15b8ba486ef015415b84a517490ade15b801486d30ee412242f986e6421215bc177042e1fcc10488d10232049c39c8055069e08440598bd3056e0be423284f91e9621f217cc369077222cc2618244827f05dc3f9873900aa0be402a8d070c5205dc10b820905fe1fcc08c8739020a121c25b813f11920d3c27b839f002a392c5c88d4b1c4a0ddc2f386131cb21564403436987ba0da21cfc0b317a607646ab83e10ac10dde38a9070820b234443b8643020a01a46984353972239021a7c17700aa1fcc39c8223847a3ee2107c3491ca5074e0e984e30ad22f120e9c4e30ad227c20bcccdb178105de6488177041e20f20bbc20f0c520c8c1848e8d0c36185430f82eb194a1fcc0bb89b500aa1884111823f02f20be411a80c5016613ec0c784d282f3083c11f859700aa3a3430a8d3d044632940bb807905d60bb40bc823503a60aac5e984c682f308fc314832306123a3430d86150c3e0bac65287f3136a015403f8621045e176c4478f9d02f1088e02a8e8d194a083c191830902ee159c1dc8352841f3a340bb8615117634f41078223096e121c00a860683a7121c25b85d709ee074a111c0551d1a05dc31483230612186c30a861f05d632943f989b5058e08ec310856707720da41ea8c52841f3a340bb861f05d622ec16382cb04ae11da0e9c01516c22e4472c41778f4e091c02a8e8d194a1fcc17682c70bfa05dc1a7417986e60da20bbc2d7058e185469e86210bb605dc25b817882ef355c027405d934a267202ac05500b9056e66f8083009a0c2202ac61b0cb601541918e8d060608f40b58ec080bb015402e832302b605dc6528b831ade08f411c816b10e2) (ReplayFast.packedGroup 6 0x69407b80c317ce0ca2061c0ad065a12b4061421f997a0f640cfc7d51a56094472d40c38b4a0fc41fa87d1035101760b6831d003e00542d2853900ba0f7c74783f106f605cc0cf852d19da071c0614173843e07c4395405d80aa005469a819f00ba05cc0ed8d57048625ac1ec84fd222905ce2ba80551c76153c1c784ff0a26379426f80db08461d1c34180150b021a4c1ff829f0b8d017600a819f00aa34d402e81db02e5017602a849f033e00542d2805d0cca0bb202ec19f063a005402e853905fe007c2d2837b07720c0c36881a8860714b400f81c7086a091a17fc015033e34d42d28eaf02e714b46ab817285db145455884fc833f007c0cf41818b4a0fc420d87970146005a0b6c5391259017629c892d00aa075c00f8015030243943328d35023608fc2ba862d0c9a1e24381805d02da0804181423f8b4a0f7c27783f10146031c0ef861d024e062c643413585fe106a02ac5390af21e7c2ba8055026a32ba02ac23f002a112418e801f087a15d402a81ff03123aa410d4055802a0bb411f841700aa190c2ca8cbc80ab192c18e801f0aea08fc19684b70b9e0c646e2842b05be25544228054887b08fc00a843d08930f7c65e443d8a72005400f85790f3e08fc2ba800505da18c42e7864d0f121c0c215843d03fe0c0a21ec83d197a0f6469542ed8ad615d429c84530ec108fe2ba82ed195e08fa176c5390af21e7c2ba8135047f14e418e80150b4a007c176852d087a0f7c67680330b2e08fc0e383f0887b15d40c4833905bd10d629681c71e7e08ac122430386060bda1d7cf6d14650c7600f815c833f14e4176415d98ea057400a8005033e07a605685a51ece0c9c1d786f0833f42ec0ae8575195e05742ba842b0aea14e40cf89a10891067e2ba8feb1c3e267408788dc82bb15e429c819f02ba1e7a0cfcc690ad615e42ba85390f3e067c72f8631063a3fda0cfc5750a7215e43cf81d503d204240cf8e1f08550fbe2d283d907d907a686281e8842f169410b43dd81ee2f9a1d7c1d90596396c12880c707b232f21cbcf9d19790e0e2d5867b05690d8e3078f6a8237046c850435587be169473c432b8b4a13e47a5905686531f5c74d432392fa13744bc431183ba02b472985b31df904661038118860f0ab41c2430385c611ea17cc52d1fe10bb62b58575144a1bdc7f589b085cb0124176406d803a01b2062c5a3018909e633e8a7684a73d5c71f4221872a1a3a108c0db115508263c7814080db00ac03640c5818a36f20f1c2ef155503ae44b838680fb01f407541d3864e3c5a0bcc86b174504e632381390621017e053805e80af0b6402b416da1aa2812090c3010ffe0e0c3f1411984a6365a02bc5a9044101565cc812914f900b6183849308f2240a010c3df04f1007e010802d0c86395400f40318bce382a016c01f1e82008400f864505d208c489080290a450086016801f1c5600b402b863f1d46128400f8d2d05f2015469f832b12f6231c01082e51e820ba401884450c5212941d781191fca1bb432d82371d22175c1cb85d70646365208ccdf50cb6106202bc02d1a7e0154195801f1a5a3fa4463897b024208241bb802105f20b947f285d70cc6084419181d2805b0154314832b0232007c1748f41184625ec3238209005a16ac0b6802113120d8c25e83af03c6015a0b6c32b12f60ba41f78314805b0cac00f8c230606430401684dd18162ffc2b48c04805b0154181802d0656007c4bd81ff1a5a308c860820905d20464314835502d900b600f8d2d02320ca4016411986560c0c02a801f118e308c4bd8121041205e42d5811900420b945d2821198320f6c26b819507e104662d588c702320cac4bd8f4105d214ac1f7860f224105e60bc8b5b06622c220bcc21106620f720b6d00902f2136c5f88aed134e2fd4159816c86530ca409f43ef846e0e121eecb0315fa15a458443af84720c521c9c0b501050dde320867508310dce114822d00d50da67958014851f00ec14743658c8a08c440d43638b560dcc1f6908d0cb63a4202bce9100ad0d865a28bce86ab11f47e78b0486530ca411b838505f10ca6174831a827f0ba456c402d85d22b6410488c7024204642d28d35005a04fc4c443059aae330a181c049003d0bfe208892085f30cac02a802109850bb654f856f15390bae26e8aee85bf2bd426e8ad4856f2ab426e8aa6801b2d0c0064299a0b2268a121c52d1f9908661ef8e7907c5085e73e83df124108465ab856916a1078615382de834702b41b98ed482ef26b426e899c82e7383c661415b8b4a028c74a83f107be3bda08fc781132504763b985f6820b0144041401f8656007a061c597047d01a629a802c806714b47188ce10a9900b609382f90126131a00fc055006618a400f8dc3002a361c3078ea31759007e02a801f002a00cc01686c9175900b601680691a7e01541bb4069820a007e0198657003e16947db401f803e34d4172401f809e007c56c8219005a2e0200fc01f2206030a00fc02d0c3e34a4172801f00d200b430f8d2905ca0bac00f804f023901a61088068823b090c65c836902b501fe03f8d56809f0dcc2d283dd07d900b61768055005a00cc08b83f2805b14bc01685c315b2082402782390ac217541b2404f805a14bc2e18ad9056e14bc0bb8244805b00cc027802d023a28e40eb81a3119605cc11c8c6e805b)) (q (ReplayFast.packedGroup 6 0xbcc0c590f5061911ee31e907288f3112423c847b054e08dc72d447b840e084c87b868488f3190432c8625082e1e1c1538b9c83871c3c19881c2872f11e4152839688f320f441d8e5a83871dfc0e1447789ca16ac78b4475935613744cd44658bf207fc1b4445389820d4423f443d8c7a190c25c431b90a60c6a10ac3d71a5508367a980ad065a16c410a820d04bd10ce58183ef87de0cc45ab43ef98ea301426e8bba877b3fd41a7c5d71c2d0ba632c8c5a84e70a9c1748b83194a09cc08d8647069d0cae3be8d5685af175c15583c910fd041e30e861f020d0b460b78be683b7076c51542298db2277a0fdc5e5187215442be8733063a1a042bf41ed83da08ec2a941ed8aa235e20d4c581079d04e62f2841e822b12fc27b406b9ea643cc00f865700d6250c02b406b80d6168c80e406b93523fcc2d1852700d644a460f407985960b6419d8079027206a40f68cb1115e103408a41ed824e11da0d4cce30b2e41fc1f7413985ae0f8c00d8e9b06760c9c78683ee80f30b5c1f1832705a204e474d81a900f23c341de41a985ae0f8c63a81390cae049c1958e6d0c1618840f682290dd904562d281fa8067168c3ca8c5909820d4408a81a907ce00ca215c42b171e01243cf80150c4e168c32b8a711bc222142b9442b885629c419c8ac488570ddc6f0441b88362c342198b6d1352106c586842b15760ce47728a6488572dc45b9842b0ade2dba21ac24d0e9e2a32219c42b16de10cc2b58b7288672aec2158b6f0ad22dc47f4833914c910ae2158b6d086629941998b0d063a341c5b9443380922dcc1bb8b6b09ba2d72215cff314ca0ce455d44238a5a3e5a20dc33115750e4e4dc820112dd006600c83928827104c58d4407937a13744dd43e58c4607d408188b287bb019c04684011de104fe09f8be6870306a40d280f71b8102a61f883ed01520e021e2c049009d0d4e1268e0b191242520c0c7df07be169432b8a4d14c222144db860903010c4e1bc8064818b1da40628ce0847f08043c6422b87f21baa0f4c3911cfd07667768ee3089a101c4058f04831b00f403984f301a6377a0bdcdad1b5504be0878a1081ab06e4590405781aa04bc0bd804900ae06340ec417ba1763b9402484b7090e06340bd412f809204bc06a862702563b940f484b9141907a677284bb208226a47728ff306a6181c293819e825f08c406a812f009207661e28ee5090e12dc4d4817b9032181a097c0d500923b9423a84b9046208b411480650c0e149c2d1806b01f70b2c28c40d598ea3b9406a8487096e04bc6e080fb01ee01246b08352825f05ec77284b7090e36bc06a807903b23b9424384b7025e345c32290b70462030c429823f1861076685d8ee50092121c25b81e90c0d04be27b83dd1c81035677280d50462122c165812e81ab3b9406a82cb03b204be24384b70682380c18583131b92374c0978e150e42449a0ecc0d505b20b2c7728237090e12dc6f88049215a26cc10081da830f400446f412b8c2608aa06ac245016605ec772838f045a0f9424384b71c4235d46e280d5052206e409581d9031e374c063819901120fdc7bb8d9c825737146ba830b030e36bc66080ef02550f960598ee51b92057c09e81011ac213dc24384b71c8236bc1eec93d1026043c49f43d59bfa101c702417b9dca0c9c0bd8ff5170104c6323813085e3075c68e411d85e204720c6c62703190dee2dc851f1bae33e43b886ad02fe1b143d084251f3231f4655418d8c8a06341188525206227d46f343678b5240747ae84c100690ca632089f8863316843b985f0860730245df42ff865a227210cc5a504310be61b38bc11bda2efa098c2f102610bb629f803484870c9c1898bd301660a9c0c88284847f18743fb82179b9235820f4c01f174a07a412190bb052a0be410b8613085e030c60c42178b4a085c11f819e852b0dec05487d6848712d412083811d1d09062d283df01520fc210bc5a5042e08fe643818b00d108ae30e86211bcd087e24f8ff1052a22e20edca370ad228c20e3c46507c905b6296816c833f31cc43d8ced2116005a0bec87b18e6172c2e6908b100105d62d28c7307be04d20b9c4dd11d105b632282311aae157a08ec4331c8d02de32b80b6815702ac1bd8ed482370a9c18a41198b66081c459901f1695030e01782ef0452448202ac1db00a9013e18e864b0a720054027885700bb29542e48a15214e17d41ec87ee80ab1694332819d07e202541ec811c809f013c02a801500ba34d400f87fd197a0f640cf807f815a0cb445b83dd0349017602a80151a6a013c19681d7023622dc08a8118809f05b400a8d35009e0174236853902fa01fc2ba864b0a720f54246845080ff14b47e6807f078501c6066876c809f14e4496801500aa017423681d70a2e199467f8c85023608fc00f85a50a720204038804f02e6432c1f38174809f01742368055063a00540eb85170cca046c0278cff190a08fc0408071006a049c86580c302eb3a6c0d240c38b4a071c1f38241045604d2038c1151b4a05d202ec0c300ba02b400f805509fe005432b8d35043e345c04280711cca067a038c0ad065a22dc0d286f11bca03dc6e091091be235d40388dc4843f0174056832d00aa00540eb811b116e069407b8119824e0cb42d287fd02321a12061c05d015a0cb400f8055002a14e469a821f116e) (ReplayFast.packedGroup 6 0x1f940748d691b2637e4085c06b1c0203245f98a32818701ac1d786ca806b38146fe81751b2600d46ee80e5018500d604380671c020ff403580c902fa00d470083fd00d604fc6b480e71bf20a346f9810b0e861d0478d83d31e6605dc6ff835d15ce33241e6844d1b9e12fc7628dbe82ef230c6f481f112d904fe70083fd00d603245858033806e01bc0df806b1c0202d466b8cd91e361a6451a88f5028a3a940a980331c0636a407a8025088a191c22b88db09d637ec1ab89d3027d00d670381771bf2039c6b480e91bba019c0358e010302062c37487430b8a00d20c5c1771bf203a46ee80e71ad238041fe806b019216f4585803580d63c6c34c840911a628d42228dbf028a054c01a41819bba021c70083fd00d603240bec4291e9905de04380671c0201ac06482930bd2148410887411bba3ccc07288911ad105d607180df048904766b4828f1bd1042e0358e0101921072061cd69006e38041fe806b0e5103061d88e028153018c6df406b9c020e6c6fe40699b9e22246df405f82d236fa02cc1451d4a054c22d8035804a36a2019cddd1ad23a940a982811b51003601983390066003402f4033806600d4006866a806700d41988032806b0034085803501820cc416f403582fa01ac2d283df006a39e472485a5065500d60be806b014a016413084b50ff2049c034864101520a546c18d53018600d2054c3df00b2098425a85a5015101a605285a5001a19fc07d8069052a2e0207dc3df0b4a05d409a860b09aa08941cf406b801a0474570800d00b209840be811d056e007c03582e302ee16e412686590a9e18d428f8dd70ade175c07d87710c4a19043628e17084a33aa08ec17d0ff2016415983310c6600542dc8af7227a175c0fa8e230ad207f42d784532282062c21b813301ea047410b417d801a070a0bbc00d061d042e7f4804901f70034179406b84520036006810b00d61fe407d410b80d605dc024810a82ef003402c826100d60054093c3df014a0314173410b80d60c74085833903f903ee2d5867b1cd205f400a406b80d60854772806b003e101c19c830d00d7003432c832701f6189c035812715ed01ae006865901f60cdc0bb8e4b033e0c0c19c806b0301067e02c824d0b0203ec0bb800d0ff20b8c19382610b720ce43ef8ff307de0ef431a825d0b3e363c1bd801d063505de00686590c4e0c9c093c677069503ee07d90ad001a016413081fd091e049c12686590f6e24dc33b83270b720d348958e171a0e175a093d09f17f503ee0068659064e03ec3e48177024e2bdc02c82010dfa0c0c57b805904c236c471382f8824f03ec002800d064e19643e4805904c212d41aa80a50482049c676803504aa0f8c0fb81f915ee067c19c8613062a06020bbc0fb00b208040bb417d870619ec0be4177801a19ec73482c9070605dc0bec17d0fea08620bbc327001a19643e4867b195a016457b8303064e16d41a982ad069903ee0ea85a50b56083c07d817703c103ee3c8856901f5083e16f85691a0e07d656884dd15e1078617180590402093c70541d580b208042d28af7060605dc0c4ce0b1a221bd20bbc2ad17a503ee07d84dd214503ee6838bb6806728f426e8a42801b00cc2d285ab0b5e0a6437c8015174a341c2b4800c8067007c019811b174a05dc0068d8d01f505de08d8ba50ad61be44d4856f053105762c0801482370c9c08d4033864e00cc5d2811b8cee0d8c69e4033803e00cc07dc6f900920572019c64b03fe007c8018327000a005402489310f2a062414c83791d5215ec2b78491199e0754019405985d605dc02c80491749016602981e10ff201643308327069a0c8c16140598ff20c8417580530cb2078405685b301f60c9c78b82430c3a187c308878703ea046c72d820f156632f40c580590f163f3a121c1e104860c8e1eb8cbc8487014c0f082eb0cb21fe4190832307b61124121864710ce084c3c342438ff216cc12182c30165090e32c81d51566085c1218d6088930c9c056842f099e2bfc0d3815f19a50c8e65e81e0864311240f042eb83c20c8422482ea8643014c0f080fb02ee2e9418e86f885d705dc02982eb063a1f7c19c8af685d7014c0f080fb02ee005485641fd85d62b3a0f0c32303c20ce43ac41e182ee01240f0417783fa014c31283270cee11dc0bb832108ea139432c834b0ad21e0a190cd0700a507f62398052814f069c1248fc280a7014c0fe80a6861b007c34e41fd83fa0bce7f7833115ed09fe54687011e760b8c1968417107a092415683210cbe05fc0df8afe842b007c51141fd802a169c0fe870f015a0f7c1f841fd809208340278333021507864d7899e80a7014c053c98306620c8a052c18b086e321a029c0530385017e19982b680a71fe40298449065a1964312820d0b6602b402f8e7b197a0f5c695883d040e2d2c3bc8537031613ec0d3863f21e9017e3fc820d065a1ff465e8f3506be0f5c5a58417107a02943f740538c7a112402982a70ac614c40f040538ff2112423c801f00a643a402f910f19f9017e23c844900a643a43fc863d0c4a017c20b82131bed014e179805300bf081c0fe40538ff218f4196862500a614bc02f818b006a2d2c053825f0cc6106202fc61d09ae085472d4053865a19643118c310996029c1098f0d1e3e014c13f805f1d790bce31e801f065a1964312861f08f6)))) (q (q (q (ReplayFast.packedGroup 6 0x3446fc85eb01c2107c3a0803d9e66448a01ac03d1b7e05140a38da9006a35a40268001029e380c02c8dfb1c0237f41c8801f114e373c1fd81ad00c601f401e8dbf028a00d46b48001029e380c02c8dfb1c0237f41ac839101b60fec11e8de91e2a1c9c3a18505083901f60448df90bd601061488f72807b051402080351ad200f403e8e00807b051402080fd006a35a47018155007a36a203ec0db1b9211140008059110637f46fd8e0507aa0e5446d85031ce1010601a8d69028a00046e780411b5203c40aa8e0300b237ec03e801b01060e3c7008dfd01b60d6404e8dfd00ce0fec000872f0092027c00b8ae91be5027e6fe8e070aa630e42f288c0813b000403e801b010637f40338e0107f6036c1c7802f00b237ec6e78da901e206ac70285030046364c0448ebb15d237e46f982a104ea095a03ec00100b237ec7c38e0500fa0e3c70083d501b6140c0118d93009604f40e2800c80fb06fc75381a080b30ee40288cb9047a436a020c0351ad2051407a803d803e370201ac06f037e0564701805907aa37f40a98da91d4a03d40698145027a111400f8be71bf6353c01e8c290eed00ce043825712da09847038099053e3c9a001c01f0245000609f80031c0a02d46ee8e010a060ff403580c9010e10743a0873f0e8a3ccc3298375013600040208037085237a46b4823d1bf20abc04f4023a156448a001c033016a000c01180df1e623aba011c0331bf602d46ee81af00d638046b480c3007a20944468d9301c60d0c6fc4003806637ec70080031ad2030c412813e800700cc6fd8003006a02d46ee81af0c3e185470080c919ae336407380df1bf2364c021912301aa1a9c35486530dfe0d0c14881cd03920aec0a28415004602a404e4033800602d46ee806b1c0203240198d6901ce037c6fc8d9300fa380c1dc8dfd00ce0fec0758da9034200fc06a809902ea1a8203ec07d016a37740d78e010e921b7c34484851bf901f605a8ddd006a000c30f861519ae33640a2814f004636fa019c0b51bba03fc6df81ad00de030c03080031c0203246fe83fb0066038c6fc807d0d3239346f981f9021602340448dff1b9e040c45a410b80de02d46ee8dfd0066038c6fc8e0107f6030c030842d0d2a02ca07fc06f0186018405a8ddd006a000c0358e01019203fc0a182ef021636a401c80731bfa1a541fd803301c622d46fc8dff011a10b2085c003006a03fc09e80b51bba058c70181af0ebe3802061c0b5006a000c30f861519ae33640a280231d4902d605c80bb0fca364c0728d69016a1fac6fc80030186098413482651bd237cc0f9825681ab000c30a86210172335c130826501a903e677188db1bf900d607c8dfd006a37ec06f8d930086380422288db0e5a3ccc0be40f9888a00d46fd8e011ad237f401e862e806b380401a80e187f637f206ac2531be502ce6b4807d80d63e8a01ac4450006187c30a862100d6380405d80b9016a335c66c80e11b2600d46ee80e50fd635a46fc829100fa380c05981b51b9e37f406a8a350d2a3b8c5738dff07ca047206ac157031e36a2059cd69006e021c03580c9164101f605a80bb017200d46ee87eb1bf20a440708d9301ca35a401b808700d6032422d80d51b7d00d6222800300d603240df81af006a35a407380511bf202cc148807d1c06116c6fe8dbf0012051c6d480eb803e03e4168407d806a35a40738df906860a440d780e11b26021c222800300d6380405a850700fa05140aa814f1b5236fc1408dfd10a6019c1ab80ea80fb021c4308849106a01f43d54035835e03846c9806b1c0200dc01a8e030a0e23d434d86531895038670080df01c603846b48df91bba0d0c0d78035039e380a01ac1811bf9000e09f80031c06380401a8dfb021631946fe410b806a37ec05a80bb0172067c6ee87eb1bf2062c6b480031c0601ac7008a350dc61a5434f826104d2099435a86891bd237cc3848c3f1c0e16042c988cd1bfd00d605a80bb0172067c6ee87eb1bf2062c6b480031c0601ac7008035146a1b8c34f826104d209943448de91be61c2461f8e070b26042c0eac3f91bfd00d605a80bb006a02e40cf8ddd0fd6062c6b480031c06380466b8cd9028a05440ab8da9004a03d4230845f0e2a274c08e8dfc833f062c6b480370006380c03588f503aa1a5a0c5cdfd1c020fec0728ddd01be364c0018e0300d612143a187411e363ccc64a8da902fa001c1c38445089636fc0b0802482fb037c0c58d92800738040648dfd02fa364c0cf80e71bf2000c6fd80430bd607a43a081d59e66062a001c19f01ce37e40be8d931c0237f41fd806b0192000c6f488c3053a1aaa001c19f02fa364c6fe803519ae33640ea80e51bba38041fd806b0192422c86384ff097e10743a08ee707a63ccc0c587b3192a000c6ff8da9099a05bc0128dcf1b6a06120eac3b900a2116422a86230a821daa0cfc17d1b2635a403580c9033e28ca0e1c44511b5067e01b86ee823b37e46f4811d1eda230a019cd931ad238041fd806b019200cc3a1841d0a0a38020c5c0c9013505f601a806b01be03846b48ddd00b23e8c7008dfd07f601ac064869f0d1205f420f4181888a116c2408dbe82fb038c6fc85eb1c0105de1f38dfe82eb0d0c21680b3107101666ee80591ad104fe0ba8d9282730ffc09c40359c0202ec05c8e0507fa00d42818ddd01ca) (ReplayFast.packedGroup 6 0xa946fc413f873237f209cc0591c06380406880231b5200fc019809b0d4a1aec08983b1004636a401f8e011c0637fc068809b0d561a241fc841d08de27f46fe40599c0203440118da9007e00cc02c87571ad101660978e01004636a40198001079601646ee81691b7e06b42828efa825f38040118da9007e00cc6fd8825224635a43528f1b0d7604bc1d28e0302621104089412f9c0237ec0118da9007e37f489186a50e4e3c6c0978359050615a41b84131804636a407780f11b7e373c0b48dc9038637f2097c3fb025d03fe07f8dfc825f0e4407040ff9c020fec2f180231b5200fc1cd80e081bf036434340b3888a113402f8dc91b7d02a60008051010638046fe839b083602a402f8e05082213bc2a985610fd1017e223844d00be380a054ce010736001400080a9000a10ac15e8384815317942f58e070f4a37e2026c4f31f7608aa011c033009a37ec70080231b2606646ee81951b9e06ac00684ff01b6072c36f8689008a30bc6fe404d8046364c0cc8ddd032a373c0d5800d09fe00cc70080db03961b6c34c80b31c0237f41fd80231b2606646ee800d09fe00cc06d800101be380c1cc804c80870f9c0ea841c8047008c01bcd691c0200dc01983b50195008e0118dfb001a00cc00080df1c06010c70080ff1bba063c0b58dcf071e37f400283fb000636fc22581b301e6002474486c7051627f42a980a90fa903fe700800d004637ec021800101be380c27f80331bfa0e641fd804d809a000c6df404d835a3874225804d0dad008e011804381a23802011c00d09fe00040218e03025e03fc7008dfd071e0fec011412f806635a44128e00808704bc6df8043000635a2021c04300660eb4065412f825e112c6fe412f8086315400684ff00663a1432988231c3a373c0c78ddc819728d406586ee825b0a2c063411d8822031a026cee31dda0e1c008812c800703d402681610005042e6b480330e2d040e00280010e860f7414580c7082204e470340ff82de1742075c5a920260d1c33984111a820eda06fc16f00b103562838ddc813f0d643968f1b0ca21d0c78a8de9047a37e406e85eb03d101f603d90ed12bd01ee2b583e0808b0e446fe403d806613dc49e8e04806b007c02b8140806738046fe83fb006600d46ee8145000233640cc81911b52373c01e8d69073a05240ab80391b7e380c02281e5013e01f46fd835900f502a62078dfe80f700e40ce807b011e05140a0820900ad027e01a8ddd028a06dc702889908b6040410b84f680fb35a40448cd719b20fac5598df90522233a022c033006a37740cc8da9007a35a427f8039073a17bc6fe403d806600d46ee81991b5206446e780f1033a37f41fd8cd719b2011401e8dbf0296380c03e84ff0a16143c702866d089a113c26483e91bfd01f60a28001006a37740f28045828a00cc753838f006a37740cc8da90322373c078819d1bfa019c66b8cd900b62acc1a4823d05960b1c6f483eb073e011412d8dfb03d637ca02dcddd1bfa0fec03380419bf206446e780890bd606d4020403d806a377401981451d4e0e3c02581911b9e06746fe83fb00ce000466b8cd9145a00f402c81c50a16143c6fd81411c0a19b41ac8049036e027c03e827d0f3500f601981451d4e00d46ee8a2d0d9213fc00f838f033236a40c88dcf033a37f41fd808f1c0600f422282d5077602a43988f1b0caa1d0c43c8df9047a016c087848d143202d48158553086502d62ad8a471c0a13246ff405b89fe016c24b40a99bfa2b9c0bb405b811e000466b801506d20a6c6e1805b015a071c703403d828a00d46ee8a2d028200cc0a280351bba3a9c0cc8cd91c061b2400f8da91bfa335c1dd80491f1214347028447025e2e6a019c0331b7e02a46c980351bba00f47018151029635a46d4816b071e37f42258005016a018c068808703720354702855b1c0e154c4928f1b081103566fe80d10a0203545238b1d1bfd03563378e06807b00f46fd80a9006636fc0318d9301a200d46ee81450002335c66c80591ad205246d480d51d7a063c0cd850b0a1e373c3368e0501e6037a06ac0a9006a37741a480331b7e335c0008145007a37ec02c8d69029236a40dc80631b26034466c818f1cce373c07980d51c0a037e1fe80b115d237fc6f9858f054209dc12d40d581a2021c0008dfd07f62ba46f980171c0e0a7c7938890806700f46fd80a90066037c6b4839d01aa364a06fc145006a377409e802f028237240af83cb047a380c71581a7065a125442588d88067364c01a8ddd028a037c1408da9007e02a409d8029016a006c22280d1000237f403380331bfe27f41c78083073900ce0a282811b5200fc8848dcf027603b401781b515d237cc150803281bf364c01e8dfb0152037c6d4803f026211140a28b2d05de00140008dfd073627f46ff886b00a235a4665855301c70a94207879281bf00f46fd8145003e1ed2054cdf90152091406f8dbf006a377401e8dfb0796380c6fe844b07f617ac6c986dd01c1037e6c98145007a37ec00f824501be36a401f8dfd07f637e42f580a901c3034440f809a81bf014419f40d5806e01d434b8f33194502a60a28001071e436a01ec3a71b2602a46b48aeb007a1a5a064ca5b1b7d030e1d48dfc815302a46c9823d1bd2030c3938f1506b237f2061c6a5224502d61ff83fd1c0e156c70240a99b26)) (q (ReplayFast.packedGroup 6 0x37fc6fe835d080200cc70080d700e61a5434f8ee30d6a1a2471b87b3079e107c2db84bf2112381a021c7310e6a3a1434f88371ac501060228dbf0082010c0078d931c0237f4026839d07320164753404d801237fc1ae86991e36380406d80231b5200cc275805f0e7635a2020c0411c02140c06d81b100660132022c0411c02140c06d81b100660114781804d8db6072a022c0231b5203bc02080330089010e6fe838f001e364c0208e010a06036c0048dff06ba01346fd80611c06111c2758f1b008501360048dff06ba0104700850301b6100c019804d083a35a43a1805f1e3613aa030c38f001e364c0208e010a06036c1dc810b00871d0c021405f8082137c01184470166113402f80991c0501660b48e02808b3c146fe4041801237fc02084011bf901060228e071c0a000402c80610082005c14b406180ce37f202cc0db1c0101060208e03035e00246ff808d0d7a1b5c01987491c0101160d780411c0600246ff808d004636a401985b5053e01146c9803f019a01a402c8dfd00ce0d747708c3303da1b5c06f8df880b3018402c4069808201a2022c041008a01a60608e0080b33ba447a404580b237ec14f80411c0637f40338e01001237fc04680db0a0e011435b40598082380c1d580411c0601643918ee3018501660048dff06b6008c6d4843f008e0dba022c689008501066fe804107363802020ce05001e364c7008dfd0066008c6d480411ad200e406980730d2a1a7c34481af011e00246ff840106ba3b8c1c48067011a000435e828b018e104470385bd083d010602c8045008202a40078d931c02036c034806f008a00246ff8dfd0802019c046807b0822381c04e8df903da38dc78d8102813b0a4c458407b811e036c0048dff06ba1004033808d000213d406384bf0516205a02cc0091bfe37f4200835d008a37ec04e80590e821a5c03d838900ce06fc04680331c02063406d8d8b1ad2027c7bf8069835606b4034409f8bc6153c14585bd18ee381a04ecdfb008200246ff8dfd0802008c6d4803309fe380406d804d083a35a43a087451e66194c64a8d931d4e05a470e8dbe80f701140048dff1bfa0d74200872d1e361d0c02c84ff0e16380202cc3d3001237fc08a83cc808b37f40048dff004601ec6d440419bfa00246ff80231b520e3c0228059008201ee222845b15ce02746df4059804636a40228dfb008e0e3c0048dff1bfa0d74200803309fe12ac2568e0101b610743a18f1b0e4e0a0c1b88c1d00f501161c780091bfe37f41ae840100ce008c6d4803300020ee47008d6901b600e4039810b0d2a3b8c1c48553035e227c00b8df2808337ec0048dff1c02036c6fe801103d21d0c3a08f1b07a60a0c64b8553097e4222008c005000217ac2f28df910b2381a004c0511bfa01046ee80091b9e06ac044809f1c0202540198001025a0fec03380db0a0a1cf2004c045013e380402c8dfb07220fec0208ddd01b60fa400880950066000466b8cd9018e0a2c0cb866d0a1225d4222845b1b7e06b400440459c0201046ee80db0066011204fce010082377406d8033081a011670280450362140c0e5409d9d0e1b4a022cdfd0dae011401980591bf61b6c34c84f31ad23c6c70280411bba004401188db0166017c0ec8099813a36fa022c059008a37ea020ce011bfa00cc02c8dfb008235a4279869f0d121a54771869901ae018404c80110506027c6df80371b9e022406481b71c0a103467340c987f601646fd809500023bc414580c7081e381c2de81e8813f0fec0088099009600cc02c8dfb008235a427986951dda1a6406b806100023c14702850b12ea26446e7828b011206cc778404b804636a407680ef019101060078d9300b237ec0088001009605c4041838f1bfa019c1ac83fb013e04c41c4855301a23bb4020809500660004071855b1b7e3c1470240d186b2008c6d480470e461cfc78a83711bd215a411e81e901ba37e203cc0791bf5026602c8dfb0066034434a84f3013235a2068c44500b203e46fd4099888a01646fd8dfd00f3027c46d405987ce01460078d92806f03f452d4011801e364c0088e051c06008c6d48dfd088e0f9c7008dfb11b62ed455e4011801e364c1f38dfb07d2335c66c80111bba3bfc286800c8023008c6d48e030022373c07881ab0e6e3802008ce011c06003c6c983e71bf6008c6d4843f008e00446df81911bba141c29d4011802200dc70240119c02003c6c98e030322377400883e71bf5004606d8501006606c40e586db0d860e940084037899a3b12008c501004636a40198dfd088e1262007c037001e008c6d4805901de36fc0788dcf01da03fc7008033000208f46fc85eb0022337c2158169018100460408dc90276354c0248968801f008c6d4805901de36fc0788dcf012203b409780ff1c02025c0008de9006e01440078261109609a46fc82a105ba0d0400880811b9204ec43b807904b500460118da90066329c0b481651c06377428381d0801f00dc6f480231b5201640788dcf01de36fc0078011025e03fc70080d1007e00cc04c86a51e361b043618203040a04340708ca702d2380c1d8842b0aea059406a849c81c30e3c0408dfd1b92111427540599c0237f41fd80591c0604e409f80d1004636a401f80330002026c07086a50d563c6c35d868902261074280846f1c0a0e2c4c885eb0aa6) (ReplayFast.packedGroup 6 0x4304027856f175d00d603e896312b200ce2ba8432802f0cb405b400980122424480802d0c4a003426d8675120a16bc0e988fd06660ddc4794009805a0024019890e8013005c4868901005a19cc004890b0ada12a44818901084e00b47f488f3003e008c28e872511aa08740064009803e008c0168fe911e60b84339851d1a0e23f401a890309520db444384db0402241400488d4806b0b84213863b21361c94301871d11aa1c0466e4017802e24240168035121e014402986c900190146016856d00a2242a01ac017121200b4019c5770ad2014c019890a802f00b401a8fe9002d00d6479805d006a243a02ec9a9066623f201ac9011ea6178c26d8127120900b64888073005a243c024857511e624241b4801f03fe008c1438ea8805b244400a802d121215ac02e890a805b01cc005891106d207fc016804911e63aa401a40739222005400689011876136c48240578e0a1192029c0530856015c025805a80af01e40398057122501e61e2892e80e70f14497834100a610ac7f486d480a701cc49780530aea016a029c0531256168c3138657001a221403c407380ae01e2029c0530a72017c0398333122501ce03980579dca3332029c07300b6015c0298d0705a624a42b4842a80a7244c02b826100e60ccc47b837700a5015e02b88d680f3244c19888fe80af007c011805b00f210ac02b88fe80f301cc7f48ccc80e70574497406f8a6208ca036c1b31ced01ae017806c80d300dc51b40678ba6313a030cd4302f1017e02f805b00b2018200bcfe50cc6407475c86410c4e149c8798f531e561e5400b832906e603141af82ec80c300340248b690c4e16bc26d8b790cb22214209405f80b6017c025842a80bf016c3f6806108a60834531805f12de29bc2dc85e3147609343ff8d07064e19dc2eb834d2256385a030ca73002a1fb422980a51af5017e0528d5880b7386c589805b14d6017c7728b8480bf016c0248a6a80b70ce4560405986ee0032023c2010a3a0b8c1268f590f32221c3838047044e1ab479b8e0b0b0e162c067829f080a06d479440579b62080437e405586622d6a026c049218101163a88442808707fc1008e1917d500d600f8023804623bc01a800d0d92239402288ed004615c44774035808623c2011c04d001a008c01a88f080a31724211404d91d6012e005800c808b239c08b81728047192c478802311c6012418e402391e20d0400a85750ad623bc01188ec808715ec2b7857511ca23b473788ea8083152c2a2852906a1005e89285468017002c7b78017219203aa00bc67900ca0c4c00b8e18801719e42d485fb0086002c11e82b91386067418990b0801716a40228545008219e4809800b00960f44162400b8016103c783404b8b5201142a283cb0a1612ac33c85fb0c4e09e47f285430ffd011633c8a80808701143ae86170cf216a444a902f0942012c2578141202641a4020819b0326041c021836680970ddc022c31320cd010e05e80bf0bc1010602086270cf201541cf40418a4e248c7b78347126100fe4bf8331131500f63138ebe80733a9c1c04037940a4354006821b006e16bc32c8627110900de1e28a28806b00d47f488e0806b0e1419982d911c500ce74b800c805313fc006402391c60d9419988e0802f16a48464011865a02b40538416801f28940ed40098b5a0bfa000c0011bfa00246ff80231b5200cc700806b15ce1cd434f800f1ad200e4373400f801237fc0008dfd00d62b9c39886550e5a0f4c00784ff06ba100401980111c06126c0d48014802301046ee80011bfa38041e58078801f008c6d480411bba003c6c981911b9e03c40478e010002005c6fe80091bfe00cc66b8cd915ce1cb47738011015e035c06e81851ad237e40b28ea7145a02d4559834905b240ac01a8e07038216bc7614011808237740048dff000237f4573800f1b263c6c3a1872d07a606446e78e010802160c20f80111c09000622280411bba005c0048dff004636a401980011ad200e40148a5b02ce012c01b81011b9e00f42858e051c020e740db84c901ae2c4201ecd61007900a66fe8e03000235a41d080231b5200e401980290196364a014c023008237746fe8e03000235a41d08da9007200246ff8401006606446e780f11c02035c03986970d3e1ae4344811308de1072000c4450082377400b8dfd0012008c0008cd719b205940a08dc9027a04ac4638dcf0052006c0418057145a1b2426b803f1c06111c702850d0776003c7c48d92807f01046ee80091bfe00cc2858e05099201244a74017801237fc6fe835d080201046ee800119b236fc0218017088a11342258e051c0605c428581e500a2023c753838f003e015c700805b03f6156c7034017804636a46df80ef001237fc6fe835d0802019c0208ddd011a013435f83d31e661ecc1e78581002e38142648dcf0322364c01f809b019e02843278df904c2079c12582591be5005e6df804d0d7e3ccc773804500b2005c6e74059808237740118da9012206442ad8d931bf200fc74040178002005c6f980231b5203bc0c140459bfa00246ff835d080236fc0228553071901366df80231b5200cc3674045804636a401987311d0a1b3a021cdbf1bfa00246ff80231b5200cc6b48039008a0e740218ae6808b35a46df8dfd088a11342258e051c060e8c0208ddd0a16008c6d480390012))) (q (q (ReplayFast.packedGroup 6 0x1b402d843280db008c02f802b005200ec01286270c1219843338049002a05048948c7f0f96021c026403b80be189c3308625001200d400a82db063100a6015862500be32d41c78023011630b401280d300123e84024869b0282194c63f80291c39009665a86690cc2199c616803b02a60094029402b8c1218140748095002a00ac036854f1a16158c7ff82370476103c6638c2d1a2611ac687406d81d2017c3128095002a00ac1fb838f0866016c00082370476331c616806d05b2079468984ff0e9501b601186270cd219843128667001e2e4c0298199031e057c6248c9b18fe28cc34a807709b601b2015c33b201600aa04ac6090cce44a4312805f01d2008c31386050cd2198406380871d4202540078d1b1a26014c0cc818f02be312464d8c7f01e602c41ec8d0e81332c242dc8b06812b18243338fb0810f02ec18c405f8102003425683c28077017c63f4023804602540438237198e30b401d854f088a342c6658d12810f021c01140958046022e30486050476158a043c6090c0a158a017c5d716c2347a015c6050c1a189418a8bac804700ac01182c7000a00ba02fcc2d029a32d2011c00d0056001431386251702127c02f8023010e0b3416084f0810f1814306808705460c52043c6611ce6145a011c49f088a18143058eb10045017e312802b0c4e2e0424f8998805f189c3128b8106fe0032015c02b0c4a00bc219800100b71554685402f85b6282c0028773002900ae11d802b005e129c01c8c2d00a30e8c685402f85b208ec15186690cc2199c3148c2d00a208d400e802f0246014c09d8c7f02921b52028c23b0c4a30b411b8cc700760b6c22280490866342c2a883a31a3e34946898d0f01ae3762015c23705460b3c01582351a2e0144002887480570b6c0158b6280a3331c02483c3090500e600f8095001a026431280510b3612bc442832703ba00e415c405180b6014448e405b810e0252008c1090021014602f8339011625dc02f809d00a2083402d409d85a60ccc552405f8116017c215809d012a3fa416987fe813b1ec404a408b811610ac04e805f8ad2017a045c09d012a007c7f489b901160b8c51d408b812a3fa400f90bb04c2012c02d83931372146c31a82f70e0e1c0430186a3047e10e4045409d813a0c2c3ff409d812a046c04cc01f014a02744dc8099013a0ccc4ec409d813e026433180a1014e027452740a7813202842d5842b0b4a2c5c2dc851d0b66260417086391fc61c1c38086ad1cc6180c2c29075084a13141e384df09a22c3a052c663013902863318333066228ec04ecfe50129022e04a808b0666298a04cc09d0132027e2d7805a8133026429c809f01421f0204fc339013d02866838094813f025468390bb0b5e016c0288ac2813b42ec21540999dca025604c8049012902660068c750ffd0256563807b06622c6a049c093012a1e5a047cafd0402275a016cd45005a098c6cc408d811a023c598836106ee0ccc541408f813a2f5404c808f179d02765cb8601011a166c255841b0aee42ec5ed4099811a024633b8bc2811f023433b84d9178e0c9c174408d88660124541833915bd022e02c90f8811343e404480591655022602490f8810f045c0064071868a09c40d7807080af015c7b9408380ae088203ec057037901e602b8f7e8047008c68b401180221c3466a40318062102c1fe8e508063393c1ff8e56805b351421d82671bdd008e2318c5e8013003402b802d00fa247c0438967003e008c3df846911be00c44af808b001100c603e891f064e19f431385af1e2e4142004c01f004601f448f8087005a11a446f8967030e0bf40048707044e0222016c07d123e00b400f832503ba01e2016c07d123e00b48488968805b007c01188df0106021c4b3895f0a3a07fc04682fd0e0e089c01680310869023600f808311be257c043896700461efc046404780ae011a046c0570117011c004408383fe020c3838227005a0834043896700fa247c04488de810707fc00f8083004502266e58e0a810f01f448f83270b4a021c3e1893b001a136c33e894f1cd20ad41ef8c73220233b40ef831102b6031a043c00d00fa424448f40839eb2002203ec331005901e605686f080af01e4024807d0662015a03ec05706661f8202bc08d003e015c3e683390f9d015e048808d00f201f418e80790112022c02b826d002a15bc45e882b01063caa02bc08f00f20224043808b18b236340ff87990fc21f1402b86f504dd024685d807c811f1fec19c881c811b012403c407d80f2012403e82f50fce01e4047884f00ae1c44046408f809e01e2046c7d31e7a2022041c1ff0f3101e603d807910c60cc4418407980f2003203ec01f0fa501e6312867500f2306c042808d010e022c32c8557015a311403e8c4c80f301ec00f885500f219d4047407980f21f4c19887ce80f30234043808b0122043c26d8079102a1f144048083001620ac62886f30d1a049c2c488268123021c04587af0f461ea479e8713044e3cdc62887b900161ef2047c83f101e0cbc7f287f08107021c045810f1f2201e440e407d9f8a3aca03dcc75001901e66408f3c80e7024c04a80bd017e0c7a02ecf830511014e62f8c610cd901462b4856d085501360288575009a1bda028c05105ca04a45ea40518ad615bc172804d82522142007c035003e003c087804d08a2) (ReplayFast.packedGroup 6 0x4e00685b30025008601380328027026401c832d00be021c02d80ad01563b5465e801300fe0f5c2868d2b00ba008204cc20d0aee004202fc05f0005019603b800d066231d403c405f89b60192028cff30021010e03d805f0662010a026c4a7026e3f2c037805080230044026409580220262047c011011d0026008800880ab004402a403f802200fa049c011086502460088470811b0044504408b80222eb2043c0110fb90216008885e81070044571408180222ada03cc01113d101de00889d680cb0044503405f80222d62024c0111315010e0088b06807700444bf403780222c22017c01115ad00ae0088832802b0044417401385e20192008c00d18ea004c00a803700160044024802f13da0da40ff802b1d5100be017801280571224015402f805e005201bc03718ea022201bc0150026002c199802b009215ec53e40138092004a008c01f0076007c0088037005e00341e2801f008601dc4f04043808619f402f4011878a0034005801f002a00444f0800b00ef007c1e28333009226fa03ac52d012602e4128830480db20a400140658346019408c87fc80cb075c20b80ad065a06942d98bed03460fc434283b30b263b2a031c22316950186029800c80bf0c9c02b404f8cba195c12f8a970349013642e90ad068231d45a84021a1d2018200bc021166a005c7f48a5306722aa2010c00d002e215448b80170cea013c01c801f13ba0084597808905f6080426d898500061964026404f80422cbc00b800d1d2e15a404640218042005c0258b35166616e42d7901d041a2614554825d049a0c04194834e8043005c02585270b46195c044800d09b63edc33a80030042384c07d4017802e00e459b804f165e01942bd8b34809f2cdc00b85790071005e59b8017078a2cba00bcb37002e246c48b40178092013c597801f13ba40fc00a8f2b03fe1d3404440018002005a02dc0011e2d015e000839e80a7000476e405180021862026c0010109011e00090f4806300043114023808e10d2009c04f109a000419380130019004600080108007008c0188fa5001a024400140358ae200e2018c02306663e32011c00d06ee000e01880230006013400a8051126200d2028c003009e013602480028087007c01dc15d0fb100c600180150006012401d803117d2013c001403b800600c401180490aea00d659d8333151100c60118003006200bc59f403180060ccc0188049151d00c6001802f8af600ae40c803880533ccc03c4023801a00040018327002719f41e04011864e2202001c00317ee00440258bea80232bb4008800317ee008c33d8013186e269a009c0010046000c5fb832711022fd433d85ab0cda2bb4450824d002628641398ce88027147433d8201008e06246bf84348007004c5f5802906f22bb401c80031fe60042014c00100522fd40098beb041a269c2d7802b0c2e14941fa8433012e2bb46eb824d0eea1abc0068c51110a2d02015c013198a2faa014c00100262fac2d7865715da0034442802e802700cc2bb801f0072286400989a700862bb4015802917e900be1988b4080571bf46d840298a5a3fc40084013865a02b42d98013050a0b2c011d1131681004e0198aed0bc6004c1cb82a70ac1004e2f1806704a2004c19c8a910c8a08c43b14013997e004619c8a90801f004413f400786da00e2001c5710af610ca000c60b0c4a18140038001001e11b401580811ffe000c01580070002008c33386610be602040078625023e347c2f38cf6800711142338463000631b4631837d0075003e00080230cc2199c2f980131a2e00040038fff02d2189c33486610c4a199c007800300a5004e68b80290002001c01186270cc2189433385f31ffe00ac1c783b90026003424f850b006a00c4026802f1969013601186270c4a31ec67d804d00771544219402f806231fc3128627006a013401784330aa2348a018c0011a3d00be03185e7052603640d680831a5e0ffc02b402b8002008c33386610be600ea014c02b005e00c4784802880630004011838f19f634ec6418d371a5e00c42f3829300c606ec02b402f9a6600ae0008f091ffe00ac6a68c8b1a9211342a8808c8057001c7848029077200040118d1f18fe346c6898d0919ee0a4c0dd80dd010500a600386610c4a12e425981710a290006000800c8027020400340019a26000401c839b1a1500061c7802319ee344c06e802909fe001c31386250bd600ac1dc8d0b1a120fec009842100021d0c11c8f1b198e0a0c29e854f00a23052015c02319ee344c2f580050052001c302860d0cd2198431286670a2e345c28880e5023a0d34155831515460054040832b06f9001e003802980464152003c023048a344c0158c2d000e008c0148cf700a208b41da81ef004634042f5805b04c218943048667005e21fc13d8b0918920cc415f8a3280b7189c33386291aee3cfc1fa402f8c4a00ba014c0070046182433486610c4a199c1e485d9069a16641f94007804633dc00385eb1a25001e2a78c2d00520e3c1178d1300b61d9c3458ee30d3e342c03a80070d99016e1c780050a9e18142bf8015001a3a843ea84ff0dca32d2028c6090cce012400a82d7102100ce2b480328077189c3128fff170100ae01182468053014401c40239a26342c0118025873600e2011c0050c4a017c0158023005200ec012823b0002)) (q (ReplayFast.packedGroup 5 0x14b400784db000601bc22e400f800a0cc404440018012002c2d280730cae007c00280370116004c1068001002219fc00781ff1eb215a438080931e761914296806700ea1f546dc88b702fe011c620824900c5003e05685a5001e009c0444009803e001400580370116010c0048013065a16cc10680ad05c600441cb801503fe008412f40158ea6221a004c043003e001401b803f00ca002404580150a3a014200ac08b000a00dc2dc8331010a008c02840098086024c6eb85690ee200443828f5903fe386401a4005803e00bc00a802b0102002c01b808b00ee001401d82b3006202540048ff30022023c7f684dd0e361dec3ce808d001a3c042f6833501b600cc10f8082806718dc33884e900fa1cfc02f40098126175c2b480110b5e024c03b802b006a078c2e08e1906f23bbc3088317026603d400483bf021e08f40bd40318062024c2b480110a4e3bbc01a40318062028c015816c80631694013c3f109b6000a002c037041a0044019820d002202b403b802f0056002c0458031004e00340248043011a001476a800906d6043c6904049840e084c03a80670faa36e445b80f70d09009e045802f00ee083400880311fda1c6c0158027010100c61068011015a16cc015802f010200dc04581ff082e0924013871b0ede37b426d804300060fc2013c83d0582105c49982ad015a0d140df8027006235f40338d2a806308c43228125006100de0058055006d002e006800b010e0122005c049003e01fc00580110cf20124025804d0e0e1a8c198805d0076080411f8cd100862594049404d80920cc4024800b0022012c02e803b0402013417b87650bfd013635786b30016004427f82011fba043c088830700e1012600f807901020b8c044804b001a002c33c801109b6013c029804904023d64443870700861a8c4b2823f0125012e025804d009201b4044404d8096007c03c808906d6020403487070d5a136c00685ab183a002c02683c7002230d4021406980d23d62025c04b010f0cc4017404b8096007c03fc33100ed012e025806d801a017602984db009d012e036807f00960044006836b00ba00240878fdd0e0e089c1c282ad04e2025c858407f866200ea036c36b03fe3bac0088201007d01a60ff82011dd6004202ec36b0016432c034403d8a4e195c001806d0ed2117409a81f90079016e0018c790a4e15341548ce109c1009602e80251ae500f602d803c809b000c1f64005800a075c6dc90e5009a1b8465e4069800e0042030c4b9087a106202fc38f083900e61da803880bb0e8c01c400387be000a02dc42f0005013e32c8002804f0cb40274013802601a4030865900bd) (q (ReplayFast.packedGroup 3 0x311c83e8057003a097401680228007000400b80028003000400640058f8e082c00240078042001c012402780f60482012c07b1099008e03d8846804301ec18440018b3a000200bc4ab000100562578000802719d40004011800201042a486631501003e08b800080170164000400989420002002c43100d5000e0128d71004a00e4717400180f6007c0328001007e004400080090b4a0014005803700263d643838701044e398c007833109b60214001803d1032016c3b48c79002e02441b582490b6a109c31b804504de09ac3388111019e026c158833d09d200a2009c0090eb600460008011001200dc04585690126) (ReplayFast.packedGroup 2 0x1600340018001002e0054004800f1d4e007c0038105079602e40738381065a008c0138893000a095a003c001002a005c00c80090026007411e8c7100c2006c0088027000e38a200ec001002a005c753801f003a05ac5098380803b000400a80171d4e004c3fe8be11426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29895 : (runProg 6 (evenMask 217) (s29895,get4 s29895 0) p29895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h63 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4356,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,(R Z5377 u106 106),Z882,Z882⟩,⟨(R u7 Z1990 7),Z5843,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4567 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,Z5473,Z1124,Z1124⟩,⟨Z2252,(R (R Z6196 u28 28) u92 92),Z2252,Z2252⟩,Z3317⟩,⟨⟨(R u65 Z428 65),(R (R Z4816 u93 93) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u92 92),(R Z5578 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2459,(R Z6514 u104 104),Z2459,Z2459⟩,Z3563⟩,⟨⟨Z615,Z5235,Z615,Z615⟩,⟨(R Z1762 u106 106),Z5693,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2719,(R (R Z6864 u99 99) u104 104),Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4403 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z5400,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2055,Z5964,Z2055,Z2055⟩,⟨(R u121 Z2963 121),(R (R Z7693 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4641,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u71 Z1158 71),Z5500,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2274,(R Z6268 u99 99),Z2274,Z2274⟩,Z3372⟩,⟨⟨(R u78 Z483 78),(R Z4839 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5610 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R (R Z6568 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3620⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5283,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1827,(R Z5763 u106 106),Z1827,Z1827⟩,⟨(R u126 Z2800 126),(R Z7046 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4432 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5423 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z2154 46),Z6040,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3048 121),(R (R Z7763 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4688,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R Z5526 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2297 46),Z6348,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3425⟩,⟨⟨(R Z544 u79 79),Z4870,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨Z2596,Z6664,Z2596,Z2596⟩,Z3690⟩,⟨⟨Z765,Z5322,Z765,Z765⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5786 u106 106),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2837,(R (R (R Z7250 u28 28) u92 92) u99 99),Z2837,Z2837⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨Z2234,(R (R Z6132 u28 28) u92 92),Z2234,Z2234⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z362 71),Z4784,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5556 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R Z6432 u104 104),Z2402,Z2402⟩,Z3488⟩,⟨⟨Z574,Z4894,Z574,Z574⟩,⟨(R u65 Z1694 65),(R Z5665 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6783 u28 28) u92 92),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3776⟩,⟨⟨Z803,Z5346,Z803,Z803⟩,⟨Z1909,Z5818,Z1909,Z1909⟩,⟨(R Z2877 u127 127),(R (R (R Z7446 u28 28) u92 92) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4371 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z5382,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1996 7),Z5848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R Z7623 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4580 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z5482,Z1128,Z1128⟩,⟨Z2256,(R Z6216 u104 104),Z2256,Z2256⟩,Z3323⟩,⟨⟨Z440,(R Z4820 u93 93),Z440,Z440⟩,⟨(R Z1340 u92 92),(R Z5584 u93 93),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2486,(R (R Z6538 u28 28) u92 92),Z2486,Z2486⟩,Z3570⟩,⟨⟨Z625,Z5242,Z625,Z625⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6874 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4408 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),Z5405,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2091 57),Z5980,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4651,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1171 71),(R Z5512 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2278,Z6284,Z2278,Z2278⟩,Z3378⟩,⟨⟨Z503,Z4844,Z503,Z503⟩,⟨(R u126 Z1544 126),(R Z5614 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6616,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5292,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1831,(R Z5769 u106 106),Z1831,Z1831⟩,⟨(R u126 Z2809 126),(R (R Z7097 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4441,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5427 u93 93),Z1023,Z1023⟩,⟨Z2196,(R (R Z6062 u28 28) u92 92),Z2196,Z2196⟩,⟨(R Z3069 u127 127),(R Z7799 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z334,Z4702,Z334,Z334⟩,⟨(R u84 Z1215 84),(R (R Z5542 u93 93) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2310,(R (R Z6364 u28 28) u92 92),Z2310,Z2310⟩,Z3437⟩,⟨⟨Z548,Z4876,Z548,Z548⟩,⟨Z1652,Z5635,Z1652,Z1652⟩,⟨(R Z2610 u116 116),Z6690,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3696⟩,⟨⟨(R Z779 u14 14),(R Z5328 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1885,Z5793,Z1885,Z1885⟩,⟨Z2852,(R (R Z7256 u28 28) u92 92),Z2852,Z2852⟩,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4478,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5447,Z1088,Z1088⟩,⟨(R Z2240 u99 99),(R Z6152 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z368 71),Z4792,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R Z5562 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2418 63),(R (R Z6456 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3501⟩,⟨⟨Z581,Z4901,Z581,Z581⟩,⟨(R Z1706 u99 99),(R Z5670 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2667 52),(R (R Z6808 u28 28) u92 92),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3799⟩,⟨⟨(R u1 Z814 1),Z5350,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1960 102),Z5825,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2888,(R (R Z7491 u28 28) u92 92),Z2888,Z2888⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4384 u93 93) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z5388,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2023 71),Z5855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7642,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4595,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5486,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2260,Z6236,Z2260,Z2260⟩,Z3337⟩,⟨⟨Z460,(R Z4824 u93 93),Z460,Z460⟩,⟨Z1387,Z5591,Z1387,Z1387⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6548 u28 28) u92 92),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3593⟩,⟨⟨(R u78 Z680 78),Z5256,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1819,(R Z5753 u106 106),Z1819,Z1819⟩,⟨Z2758,(R (R Z6949 u28 28) u92 92),Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4415 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5410,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2123 121),(R Z6004 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4664,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1186,(R Z5516 u93 93),Z1186,Z1186⟩,⟨Z2288,Z6304,Z2288,Z2288⟩,Z3385⟩,⟨⟨Z519,(R Z4859 u106 106),Z519,Z519⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5620,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2548 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨(R u7 Z714 7),Z5304,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1835 52),(R Z5775 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2816 126),(R (R Z7134 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z5433 u106 106),Z1053,Z1053⟩,⟨Z2212,Z6100,Z2212,Z2212⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7826 u99 99) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5546 u93 93) u106 106),Z1222,Z1222⟩,⟨(R Z2342 u110 110),Z6400,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3446⟩,⟨⟨Z555,Z4883,Z555,Z555⟩,⟨(R Z1656 u95 95),Z5641,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u52 Z2619 52),(R (R Z6738 u28 28) u92 92),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3715⟩,⟨⟨(R Z784 u14 14),(R Z5335 u93 93),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R Z1895 u38 38),Z5799,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2858,Z7342,Z2858,Z2858⟩,Z4262⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4494,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5451,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4797,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5567 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2432,(R Z6476 u104 104),Z2432,Z2432⟩,Z3524⟩,⟨⟨Z590,(R Z5212 u106 106),Z590,Z590⟩,⟨(R Z1735 u38 38),Z5677,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2672 52),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3805⟩,⟨⟨(R u65 Z843 65),Z5357,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5830,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7527 u28 28) u92 92),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z5395,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2048,Z5864,Z2048,Z2048⟩,⟨(R u121 Z2959 121),Z7666,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4628,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),Z5491,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2264,Z6252,Z2264,Z2264⟩,Z3353⟩,⟨⟨(R u78 Z472 78),Z4832,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1391 u92 92),Z5595,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2507,(R (R Z6556 u28 28) u92 92),Z2507,Z2507⟩,Z3614⟩,⟨⟨(R u78 Z689 78),(R Z5271 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1823,(R Z5758 u106 106),Z1823,Z1823⟩,⟨Z2767,(R (R Z6982 u28 28) u92 92),Z2767,Z2767⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4423,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R Z5418 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z2141 46),Z6020,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7758 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4681,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R (R Z5522 u93 93) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2292 u106 106),(R Z6324 u99 99),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3413⟩,⟨⟨Z535,(R Z4865 u106 106),Z535,Z535⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5625,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2560,(R Z6644 u99 99),Z2560,Z2560⟩,Z3663⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5315,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1859,(R Z5780 u106 106),Z1859,Z1859⟩,⟨(R u63 Z2827 63),(R (R Z7192 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4456,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,Z5437,Z1072,Z1072⟩,⟨Z2221,Z6120,Z2221,Z2221⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7850,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4774 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),(R Z5551 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6412 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3470⟩,⟨⟨Z564,Z4889,Z564,Z564⟩,⟨(R u1 Z1663 1),Z5648,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6761,Z2652,Z2652⟩,Z3752⟩,⟨⟨(R u78 Z798 78),Z5340,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1900 102),Z5805,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2873 u127 127),Z7387,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4298⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4508,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R Z5467 u106 106),Z1107,Z1107⟩,⟨Z2248,Z6188,Z2248,Z2248⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z421 65),Z4808,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5572 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6496 u28 28) u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3534⟩,⟨⟨(R Z596 u92 92),(R (R Z5225 u93 93) u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u102 Z1750 102),Z5685,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2680 52),(R (R Z6847 u28 28) u92 92),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3824⟩,⟨⟨(R u65 Z854 65),Z5361,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7578 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z5378 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7593 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z189,(R Z4568 u106 106),Z189,Z189⟩,⟨Z1125,Z5476,Z1125,Z1125⟩,⟨Z2253,(R Z6206 u99 99),Z2253,Z2253⟩,Z3318⟩,⟨⟨(R u65 Z430 65),(R Z4817 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u92 92),(R Z5579 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2463,(R Z6516 u104 104),Z2463,Z2463⟩,Z3564⟩,⟨⟨(R Z620 u14 14),(R Z5237 u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1773,Z5695,Z1773,Z1773⟩,⟨Z2735,(R Z6865 u99 99),Z2735,Z2735⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4404 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5401,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2056 u38 38),Z5968,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2964 121),(R (R Z7696 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4644,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1161 71),Z5506,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2275,Z6272,Z2275,Z2275⟩,Z3373⟩,⟨⟨(R Z490 u106 106),Z4840,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 Z1539 126),(R Z5611 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2525 57),(R Z6602 u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3632⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5285,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u52 Z1828 52),(R Z5765 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2803 126),Z7049,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5424 u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z2160 u58 58),Z6052,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),(R (R Z7765 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4695,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5527 u93 93),Z1210,Z1210⟩,⟨(R u46 Z2299 46),Z6352,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3427⟩,⟨⟨(R Z545 u79 79),Z4871,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u31 Z1614 31),Z5632,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2605,Z6672,Z2605,Z2605⟩,Z3691⟩,⟨⟨Z775,Z5323,Z775,Z775⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5789,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u63 Z2842 63),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5444 u106 106),Z1077,Z1077⟩,⟨(R Z2236 u99 99),(R Z6142 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z363 71),Z4786,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5557 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2404 63),Z6440,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3491⟩,⟨⟨Z576,Z4895,Z576,Z576⟩,⟨(R u65 Z1695 65),(R Z5666 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6789,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3780⟩,⟨⟨Z804,Z5347,Z804,Z804⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨Z2878,(R (R (R Z7448 u28 28) u92 92) u104 104),Z2878,Z2878⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4372 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5383,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z7624 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4584 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨Z2257,Z6218,Z2257,Z2257⟩,Z3325⟩,⟨⟨Z443,(R Z4821 u93 93),Z443,Z443⟩,⟨Z1341,(R Z5588 u106 106),Z1341,Z1341⟩,⟨Z2487,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2487,Z2487⟩,Z3572⟩,⟨⟨(R u78 Z632 78),Z5245,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z6878,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4411 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),Z5406,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R (R Z7744 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z292 102),Z4652,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1174 71),(R Z5513 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,Z6292,Z2285,Z2285⟩,Z3380⟩,⟨⟨Z514,Z4845,Z514,Z514⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5615 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2542 121),Z6628,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),Z5293,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1832 52),(R Z5771 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7118 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3997⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4442,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R Z5428 u93 93),Z1030,Z1030⟩,⟨Z2198,(R Z6076 u99 99),Z2198,Z2198⟩,⟨Z3071,(R Z7808 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R (R Z5543 u93 93) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,(R Z6376 u99 99),Z2334,Z2334⟩,Z3441⟩,⟨⟨Z550,Z4878,Z550,Z550⟩,⟨(R (R Z1653 u92 92) u95 95),Z5636,(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩,⟨Z2611,Z6692,Z2611,Z2611⟩,Z3707⟩,⟨⟨(R Z780 u14 14),(R (R Z5330 u93 93) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1888,Z5794,Z1888,Z1888⟩,⟨Z2854,(R Z7283 u104 104),Z2854,Z2854⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4482,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5448,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2241 u99 99),Z6160,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z386 u104 104),Z4793,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1270 121),(R Z5563 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2423,Z6464,Z2423,Z2423⟩,Z3503⟩,⟨⟨Z583,(R Z5208 u93 93),Z583,Z583⟩,⟨Z1712,Z5673,Z1712,Z1712⟩,⟨(R u52 Z2668 52),(R (R Z6819 u28 28) u92 92),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3800⟩,⟨⟨(R u1 Z817 1),(R Z5353 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1969 102),Z5826,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u52 Z2897 52),(R (R Z7502 u28 28) u92 92),(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4388 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5390,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5857,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2956 121),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4602,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5488,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,Z6240,Z2261,Z2261⟩,Z3341⟩,⟨⟨(R Z462 u14 14),Z4826,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5592,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R (R Z6550 u28 28) u92 92) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3594⟩,⟨⟨(R u78 Z681 78),(R Z5268 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1820,(R Z5754 u106 106),Z1820,Z1820⟩,⟨Z2761,(R (R Z6961 u28 28) u92 92),Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4416 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5412,Z958,Z958⟩,⟨(R u121 Z2125 121),Z6008,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5517 u93 93),Z1197,Z1197⟩,⟨(R Z2289 u106 106),Z6308,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3386⟩,⟨⟨Z522,(R Z4861 u106 106),Z522,Z522⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5621,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u121 Z2550 121),(R Z6638 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩,⟨⟨(R u7 Z716 7),Z5305,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,(R Z5776 u106 106),Z1836,Z1836⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7136 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4450,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,Z5434,Z1056,Z1056⟩,⟨Z2213,Z6104,Z2213,Z2213⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7827 u99 99),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4724,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5547 u93 93) u106 106),Z1223,Z1223⟩,⟨(R Z2344 u110 110),Z6404,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3447⟩,⟨⟨Z557,Z4884,Z557,Z557⟩,⟨(R (R Z1657 u92 92) u95 95),Z5643,(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩,⟨(R u52 Z2620 52),Z6744,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3716⟩,⟨⟨(R u78 Z795 78),(R Z5336 u93 93),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1897,Z5800,Z1897,Z1897⟩,⟨Z2863,(R (R Z7358 u28 28) u92 92),Z2863,Z2863⟩,Z4263⟩⟩,⟨⟨⟨Z163,Z4495,Z163,Z163⟩,⟨Z1103,Z5452,Z1103,Z1103⟩,⟨Z2245,Z6176,Z2245,Z2245⟩,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z398 1),(R Z4799 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),(R Z5568 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2438,Z6484,Z2438,Z2438⟩,Z3527⟩,⟨⟨(R Z593 u92 92),Z5215,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u102 Z1739 102),Z5678,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2674 52),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3806⟩,⟨⟨(R u65 Z845 65),Z5358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5832,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2926 u116 116),(R (R Z7568 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4396 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z5397,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2051 u38 38),Z5866,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u121 Z2960 121),(R Z7672 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4630,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5492,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2267,(R (R Z6254 u28 28) u92 92),Z2267,Z2267⟩,Z3355⟩,⟨⟨(R u78 Z477 78),Z4833,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5596,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u57 Z2509 57),(R (R Z6558 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨(R u78 Z690 78),(R Z5272 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u52 Z1824 52),(R Z5759 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2769,(R (R (R Z6994 u28 28) u92 92) u99 99),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z5419 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z2143 46),Z6028,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3034 57),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4682,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,(R Z5523 u93 93),Z1206,Z1206⟩,⟨Z2293,Z6328,Z2293,Z2293⟩,Z3415⟩,⟨⟨(R Z540 u79 79),(R Z4866 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5626,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u52 Z2564 52),(R Z6650 u99 99),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3668⟩,⟨⟨(R u7 Z723 7),(R Z5317 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5781 u106 106),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u63 Z2830 63),Z7198,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u93 93),Z5438,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2222,Z6124,Z2222,Z2222⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z343 7),Z4775,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),(R Z5552 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6420,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3471⟩,⟨⟨(R Z569 u28 28),Z4890,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1666 1),Z5650,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6766,Z2657,Z2657⟩,Z3753⟩,⟨⟨(R u78 Z799 78),(R Z5342 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1902 102),Z5808,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2874,Z7396,Z2874,Z2874⟩,Z4300⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4554 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1108,(R Z5468 u106 106),Z1108,Z1108⟩,⟨Z2249,Z6190,Z2249,Z2249⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z422 65),Z4810,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5574 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6506 u99 99),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3545⟩,⟨⟨(R Z597 u92 92),(R Z5227 u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u102 Z1751 102),Z5688,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2683 52),(R Z6856 u99 99),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3827⟩,⟨⟨(R u65 Z856 65),(R Z5374 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z5839,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7589 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z5379 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z194,(R Z4570 u106 106),Z194,Z194⟩,⟨Z1126,Z5478,Z1126,Z1126⟩,⟨Z2254,(R Z6208 u99 99),Z2254,Z2254⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R Z4818 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1338 u92 92),(R Z5581 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u46 Z2469 46),Z6524,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3566⟩,⟨⟨(R Z621 u14 14),Z5238,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1779,Z5696,Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6866 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4406 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z5403,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7727,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4649,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1165 71),(R Z5509 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2276,(R Z6276 u104 104),Z2276,Z2276⟩,Z3375⟩,⟨⟨Z493,Z4842,Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5612 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R Z6604 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5289,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1829,(R Z5766 u106 106),Z1829,Z1829⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7072 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5425 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R (R Z7767 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4698,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R Z5529 u93 93),Z1212,Z1212⟩,⟨(R u46 Z2300 46),Z6360,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3428⟩,⟨⟨Z546,Z4873,Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5633,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),(R Z6680 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3692⟩,⟨⟨Z776,Z5324,Z776,Z776⟩,⟨(R (R Z1870 u104 104) u116 116),Z5790,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2843 63),(R (R Z7253 u28 28) u92 92),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4464,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5445,Z1079,Z1079⟩,⟨(R Z2237 u99 99),(R Z6144 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z365 71),Z4787,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),(R Z5559 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2407 63),Z6448,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3498⟩,⟨⟨Z577,Z4896,Z577,Z577⟩,⟨(R u65 Z1703 65),(R Z5667 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6790,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3783⟩,⟨⟨(R Z809 u79 79),Z5348,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R u52 Z2884 52),(R (R Z7449 u28 28) u92 92),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4382 u93 93) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5386,Z897,Z897⟩,⟨(R u71 Z2018 71),Z5853,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z7629,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4590,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5484,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2258,Z6224,Z2258,Z2258⟩,Z3326⟩,⟨⟨Z450,(R Z4822 u93 93),Z450,Z450⟩,⟨(R u31 Z1358 31),Z5589,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2490,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2490,Z2490⟩,Z3589⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5253,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1791,Z5702,Z1791,Z1791⟩,⟨Z2746,Z6882,Z2746,Z2746⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4412 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z5408,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2097 57),(R (R Z5990 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7747 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4654,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1182,(R Z5514 u93 93),Z1182,Z1182⟩,⟨Z2286,Z6296,Z2286,Z2286⟩,Z3382⟩,⟨⟨Z515,Z4846,Z515,Z515⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5617,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2544 121),(R Z6632 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5295,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,(R Z5772 u106 106),Z1833,Z1833⟩,⟨(R u126 Z2813 126),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4444,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5429 u93 93),Z1032,Z1032⟩,⟨Z2207,Z6080,Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7823 u99 99) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R (R Z5544 u93 93) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,Z6380,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z551,Z4880,Z551,Z551⟩,⟨(R (R Z1654 u92 92) u95 95),Z5638,(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,⟨(R Z2612 u116 116),Z6698,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3708⟩,⟨⟨(R Z782 u14 14),(R Z5333 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1893 u38 38),Z5796,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z7294,Z2855,Z2855⟩,Z4255⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4486,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5449,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2242,Z6166,Z2242,Z2242⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨Z387,Z4794,Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5564 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2428,(R Z6468 u99 99),Z2428,Z2428⟩,Z3505⟩,⟨⟨Z585,Z5209,Z585,Z585⟩,⟨Z1726,Z5674,Z1726,Z1726⟩,⟨(R u52 Z2669 52),(R Z6822 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3801⟩,⟨⟨(R u1 Z823 1),Z5355,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5828,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7511,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4391 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5393,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2038,Z5860,Z2038,Z2038⟩,⟨(R u121 Z2957 121),(R (R Z7648 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4603,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5489,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,Z6244,Z2262,Z2262⟩,Z3351⟩,⟨⟨(R u78 Z467 78),(R Z4828 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5593,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3609⟩,⟨⟨(R u78 Z683 78),(R Z5269 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u52 Z1821 52),(R Z5755 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2764,(R (R Z6972 u28 28) u92 92),Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4421,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5413,Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z6012 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4674,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,(R Z5518 u93 93),Z1202,Z1202⟩,⟨(R Z2290 u106 106),(R (R Z6310 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3388⟩,⟨⟨Z523,(R Z4862 u106 106),Z523,Z523⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5622,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u121 Z2551 121),(R Z6640 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5310,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u52 Z1837 52),(R Z5777 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2825,Z7175,Z2825,Z2825⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1062,Z5435,Z1062,Z1062⟩,⟨Z2216,Z6112,Z2216,Z2216⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7829 u99 99),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4770 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R Z5548 u93 93) u106 106),Z1224,Z1224⟩,⟨(R Z2345 u110 110),Z6408,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3449⟩,⟨⟨Z559,Z4886,Z559,Z559⟩,⟨(R Z1658 u92 92),Z5644,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u52 Z2623 52),(R (R Z6754 u28 28) u92 92),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3727⟩,⟨⟨(R u78 Z796 78),(R Z5337 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u102 Z1898 102),Z5802,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2864,(R (R Z7361 u28 28) u92 92),Z2864,Z2864⟩,Z4286⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4502,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,(R Z5465 u106 106),Z1105,Z1105⟩,⟨Z2246,Z6180,Z2246,Z2246⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z415 65),Z4800,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5569 u93 93),Z1288,Z1288⟩,⟨(R Z2449 u79 79),Z6492,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3530⟩,⟨⟨Z594,(R Z5222 u93 93),Z594,Z594⟩,⟨Z1741,Z5682,Z1741,Z1741⟩,⟨(R u52 Z2677 52),(R (R Z6844 u28 28) u92 92),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3809⟩,⟨⟨(R u65 Z847 65),Z5359,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5833,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7571 u99 99),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4399 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5398,Z910,Z910⟩,⟨(R Z2052 u38 38),Z5869,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2961 121),Z7677,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4631,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2268,(R (R Z6256 u28 28) u92 92),Z2268,Z2268⟩,Z3357⟩,⟨⟨(R u78 Z478 78),Z4835,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1393 u95 95),(R Z5608 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 Z2512 57),(R (R Z6560 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨(R u78 Z692 78),(R Z5274 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1825,(R Z5761 u106 106),Z1825,Z1825⟩,⟨Z2770,(R (R Z6997 u28 28) u92 92),Z2770,Z2770⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4430 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R (R Z5421 u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z2149 46),Z6032,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3046 121),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4683,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),(R Z5524 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2294 u106 106),(R Z6332 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3422⟩,⟨⟨(R Z541 u79 79),Z4868,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5627,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u52 Z2576 52),(R Z6652 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3670⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5320,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5783 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2832,Z7199,Z2832,Z2832⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),Z5439,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2225,Z6128,Z2225,Z2225⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z344 7),Z4781,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1232,(R Z5553 u93 93),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6424 u99 99),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3472⟩,⟨⟨(R Z570 u28 28),Z4891,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1672 1),(R Z5663 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6776,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3754⟩,⟨⟨(R u78 Z800 78),Z5343,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1903 102),Z5814,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2875 u127 127),(R (R Z7413 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4308⟩⟩,⟨⟨⟨Z185,(R Z4562 u106 106),Z185,Z185⟩,⟨Z1118,(R Z5470 u106 106),Z1118,Z1118⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z424 65),(R Z4813 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5575 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6508 u99 99),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3548⟩,⟨⟨(R Z598 u92 92),(R Z5228 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1754,Z5690,Z1754,Z1754⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6858 u104 104),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3830⟩,⟨⟨Z859,(R Z5375 u106 106),Z859,Z859⟩,⟨(R u7 Z1986 7),Z5840,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4370 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z5380 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),Z5847,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4571 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,Z5481,Z1127,Z1127⟩,⟨Z2255,Z6212,Z2255,Z2255⟩,Z3322⟩,⟨⟨Z436,(R Z4819 u93 93),Z436,Z436⟩,⟨Z1339,(R Z5582 u93 93),Z1339,Z1339⟩,⟨Z2472,Z6532,Z2472,Z2472⟩,Z3568⟩,⟨⟨(R Z623 u14 14),Z5240,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z6871,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4407 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z5404,Z943,Z943⟩,⟨(R u57 Z2086 57),Z5976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7731,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4650,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1167 71),(R (R Z5511 u93 93) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2277,Z6280,Z2277,Z2277⟩,Z3376⟩,⟨⟨Z499,Z4843,Z499,Z499⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5613 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2538 121),(R Z6612 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5290,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u52 Z1830 52),(R Z5768 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z2807 126),Z7078,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4440,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5426 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2194,Z6060,Z2194,Z2194⟩,⟨(R u121 Z3060 121),(R (R Z7798 u99 99) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4699,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1213 84),(R Z5530 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2304 46),(R (R Z6362 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3430⟩,⟨⟨Z547,Z4874,Z547,Z547⟩,⟨Z1646,Z5634,Z1646,Z1646⟩,⟨(R Z2608 u116 116),(R Z6688 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3694⟩,⟨⟨Z777,(R Z5327 u93 93),Z777,Z777⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,⟨Z2848,(R (R Z7254 u28 28) u92 92),Z2848,Z2848⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4474 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5446,Z1082,Z1082⟩,⟨(R Z2239 u99 99),Z6148,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z366 71),(R Z4789 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z5561 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z2413 63),Z6452,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3500⟩,⟨⟨Z579,Z4899,Z579,Z579⟩,⟨(R u65 Z1704 65),(R Z5669 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z6806,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3793⟩,⟨⟨Z811,Z5349,Z811,Z811⟩,⟨(R u102 Z1957 102),Z5821,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u52 Z2885 52),(R (R Z7450 u28 28) u92 92),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4383 u93 93) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z5387,Z899,Z899⟩,⟨(R u71 Z2019 71),Z5854,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R (R Z7633 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4594,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5485,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z6232,Z2259,Z2259⟩,Z3328⟩,⟨⟨Z456,(R Z4823 u93 93),Z456,Z456⟩,⟨(R Z1365 u28 28),Z5590,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2499,(R (R Z6546 u28 28) u92 92),Z2499,Z2499⟩,Z3591⟩,⟨⟨(R u78 Z679 78),Z5255,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2755,Z6931,Z2755,Z2755⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4413 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),Z5409,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2121 121),(R (R Z5992 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4655,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R Z5515 u93 93),Z1184,Z1184⟩,⟨Z2287,Z6300,Z2287,Z2287⟩,Z3384⟩,⟨⟨Z517,Z4847,Z517,Z517⟩,⟨(R u31 Z1554 31),Z5619,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2547 121),(R (R Z6634 u99 99) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5296,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u52 Z1834 52),(R Z5774 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7133 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4447,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,Z5431,Z1049,Z1049⟩,⟨Z2210,(R Z6084 u104 104),Z2210,Z2210⟩,⟨(R Z3118 u116 116),(R (R Z7824 u99 99) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R (R Z5545 u93 93) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,Z6392,Z2339,Z2339⟩,Z3445⟩,⟨⟨Z553,Z4881,Z553,Z553⟩,⟨(R (R Z1655 u92 92) u95 95),Z5640,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,Z3712⟩,⟨⟨Z783,(R Z5334 u93 93),Z783,Z783⟩,⟨(R Z1894 u38 38),Z5797,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2857,(R (R Z7322 u28 28) u92 92),Z2857,Z2857⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z5450,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2243,Z6168,Z2243,Z2243⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u1 Z389 1),Z4796,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5566 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2429,Z6472,Z2429,Z2429⟩,Z3519⟩,⟨⟨Z587,Z5210,Z587,Z587⟩,⟨(R Z1734 u38 38),Z5675,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2671 52),Z6828,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),Z5356,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5829,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2913,(R (R Z7512 u28 28) u92 92),Z2913,Z2913⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4392 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5394,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2047,Z5863,Z2047,Z2047⟩,⟨(R u121 Z2958 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,Z4624,Z247,Z247⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5490,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2263,Z6248,Z2263,Z2263⟩,Z3352⟩,⟨⟨Z469,Z4829,Z469,Z469⟩,⟨(R (R Z1390 u92 92) u95 95),Z5594,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z6554 u28 28) u92 92),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3613⟩,⟨⟨(R u78 Z686 78),(R Z5270 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1822,(R Z5756 u106 106),Z1822,Z1822⟩,⟨Z2766,Z6981,Z2766,Z2766⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5415,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2128 121),Z6016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7755 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4675,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R Z5519 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2291 u106 106),(R (R Z6312 u28 28) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3390⟩,⟨⟨Z529,(R Z4863 u106 106),Z529,Z529⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5623,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2556,(R Z6642 u99 99),Z2556,Z2556⟩,Z3661⟩,⟨⟨(R u7 Z720 7),Z5314,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1838 52),(R Z5779 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2826,Z7189,Z2826,Z2826⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),Z5436,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2219,Z6116,Z2219,Z2219⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7831 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4772,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R (R Z5549 u93 93) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),(R (R Z6410 u28 28) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3469⟩,⟨⟨Z561,Z4887,Z561,Z561⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2632,Z6760,Z2632,Z2632⟩,Z3729⟩,⟨⟨(R u78 Z797 78),(R Z5338 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u102 Z1899 102),Z5804,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2872 u127 127),(R Z7382 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4295⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4506,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1106,(R Z5466 u106 106),Z1106,Z1106⟩,⟨Z2247,Z6184,Z2247,Z2247⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z418 65),Z4801,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5570 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6494 u28 28) u92 92),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3531⟩,⟨⟨(R Z595 u92 92),(R Z5223 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u102 Z1744 102),Z5684,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2678 52),(R (R Z6845 u28 28) u92 92),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3823⟩,⟨⟨(R u65 Z849 65),Z5360,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R Z2928 u104 104),Z7577,(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4400 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5399,Z915,Z915⟩,⟨(R Z2053 u38 38),Z5956,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2962 121),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4640,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5496,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2273,Z6264,Z2273,Z2273⟩,Z3359⟩,⟨⟨Z480,Z4836,Z480,Z480⟩,⟨(R u31 Z1461 31),(R Z5609 u106 106),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u57 Z2518 57),(R (R Z6566 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨(R u78 Z695 78),(R Z5275 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u52 Z1826 52),(R Z5762 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2771,(R (R Z7043 u28 28) u92 92),Z2771,Z2771⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4431 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5422 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u121 Z3047 121),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4686,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1208 u20 20),(R Z5525 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2295,Z6340,Z2295,Z2295⟩,Z3424⟩,⟨⟨Z543,Z4869,Z543,Z543⟩,⟨(R u31 Z1574 31),Z5629,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6656 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3689⟩,⟨⟨Z758,Z5321,Z758,Z758⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5784 u106 106),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u63 Z2836 63),(R (R Z7217 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4041⟩⟩,⟨⟨⟨Z87,Z4461,Z87,Z87⟩,⟨(R Z1075 u93 93),Z5440,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2228,(R (R Z6130 u28 28) u92 92),Z2228,Z2228⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5554 u93 93),Z1235,Z1235⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,Z3475⟩,⟨⟨Z573,Z4892,Z573,Z573⟩,⟨(R u65 Z1692 65),(R Z5664 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z6780,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩,⟨⟨Z802,Z5345,Z802,Z802⟩,⟨(R u102 Z1905 102),Z5817,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2876 u127 127),(R Z7418 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4565 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1123,(R Z5471 u106 106),Z1123,Z1123⟩,⟨Z2251,(R (R Z6194 u28 28) u92 92),Z2251,Z2251⟩,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z4814 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R Z5577 u93 93),Z1322,Z1322⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,Z3550⟩,⟨⟨Z599,(R Z5233 u93 93),Z599,Z599⟩,⟨(R u102 Z1757 102),Z5691,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6859,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3833⟩,⟨⟨Z864,(R Z5376 u106 106),Z864,Z864⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R (R Z7591 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29895 ok29895)
