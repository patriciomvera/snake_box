import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s31656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 125355869642884) (lf 12482723892) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980291) (lf 123151745466452) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 8560054939110678544396) (lf 679987) (lf 679987))) (node (node (lf 1188989885655097350) (lf 868363) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 4362477613) (lf 15435874388) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 909804098395127820) (lf 123709085524113) (lf 123709085524113)) (node (lf 141304358756543) (lf 7305604289999667413014) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403094675) (lf 918844280247222279) (lf 10403094675) (lf 10403094675)) (node (lf 1432179870104240182) (lf 1026932871938015284) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 14832738461) (lf 1103509463866605616) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7305676355290286866468) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 900803493995544600) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026932878448541828) (lf 8265006138411358617658) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108013067185963174) (lf 7305703361494888349704) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293511) (lf 909828291610361904) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335429) (lf 900803497418096664) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383498) (lf 688182) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 130305886871693) (lf 1035951066443415638) (lf 130305886871693) (lf 130305886871693)) (node (lf 958517) (lf 7453376395475658784780) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 94567060389932) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 1103489670912180246) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 909828289865531414) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 9060565076) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362592305) (lf 125351439925300) (lf 4362592305) (lf 4362592305)) (node (lf 794705) (lf 1103492972534120516) (lf 794705) (lf 794705)) (node (lf 3162411) (lf 828755801064947750) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 10469670940) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986883) (lf 9150503900445091135552) (lf 113812943986883) (lf 113812943986883)) (node (lf 136904835899593) (lf 7453367386077380771848) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 891817192172601406) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 85771235786780) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 136351925076026) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980976582794) (lf 102258474139659) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261784) (lf 900814490588217388) (lf 136352328261784) (lf 136352328261784)) (node (lf 5839069209) (lf 1103496268921569316) (lf 5839069209) (lf 5839069209)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044238889312262) (lf 139646433312779) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 97322144410151951708749891) (lf 1026926274868150326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7674701309857208188966) (lf 3424565) (lf 3424565))) (node (node (lf 6510092317) (lf 900805694495195164) (lf 6510092317) (lf 6510092317)) (node (lf 57729259986953) (lf 9371981922920320254016) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 6272559594774731063308) (lf 892973) (lf 892973)) (node (lf 3539301) (lf 1044949475108126800) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 12483387450) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 125357748158536) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (node (lf 208915397509228) (lf 891813891221798932) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1695903) (lf 102263910203450) (lf 1695903) (lf 1695903)) (node (lf 855787295844221082) (lf 1008900881645305900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832787611) (lf 1103489672254357546) (lf 14832787611) (lf 14832787611)) (node (lf 3277077) (lf 909828290133966874) (lf 3277077) (lf 3277077))) (node (node (lf 1677893641) (lf 136349643374616) (lf 1677893641) (lf 1677893641)) (node (lf 55531042054213) (lf 123151745466422) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 8559964864919107715080) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 909828291207708714) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 1144000075715657756) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147913) (lf 8486529204579442917448) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648386739964526670) (lf 828747003226963980) (lf 1648386739964526670) (lf 1648386739964526670)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548869) (lf 94567060045835) (lf 548869) (lf 548869)) (node (lf 1324114369164140550) (lf 688180) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 44535388921869) (lf 1026943867054456916) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 7674638245168773726220) (lf 2007251) (lf 2007251))) (node (node (lf 7379382255801213173892) (lf 16644137080) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864788446912544912) (lf 15033172054) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 1103509461450686476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754602934462) (lf 7674584207470803320854) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 12013723795) (lf 1008916274136809483) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405471) (lf 126450682986548) (lf 106115691405471) (lf 106115691405471)) (node (lf 1576312652513853518) (lf 134703731900490) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 1008889885857841176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 47834058006599) (lf 8265042167208377647162) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108012517094375590) (lf 8560081958509419560968) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244363) (lf 7453340386469849055280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 83572212547608) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 15435874358) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 126450951569494) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 8560199054298754662412) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797112474035109892) (lf 1026915279751708683) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1387172460461703188) (lf 139653412798566) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6376054807) (lf 909811794976522266) (lf 6376054807) (lf 6376054807)) (node (lf 3318163) (lf 7453340372176197894166) (lf 3318163) (lf 3318163))) (node (node (lf 86321931657363) (lf 123151745466379) (lf 86321931657363) (lf 86321931657363)) (node (lf 141300197744825) (lf 1144050653250650164) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709958095056) (lf 1103496271203270726) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309867) (lf 7305703377987562766374) (lf 3309867) (lf 3309867))) (node (node (lf 990895282651873420) (lf 126454307012636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 1116998268757901376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 7674737322161552801800) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277145) (lf 891820490707484740) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 85771235967004) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 12885590080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 1144040757645885542) (lf 6375989323) (lf 6375989323)) (node (lf 141303956299961) (lf 7674584206371291693076) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1187979) (lf 9060401206) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 918828889097732140) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510256153) (lf 1103478676869480486) (lf 6510256153) (lf 6510256153)) (node (lf 3260685) (lf 7305658335394219212826) (lf 3260685) (lf 3260685))) (node (node (lf 711652314142883974) (lf 9150287705672744402968) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15235326147) (lf 109958276907062) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7674728331454972461094) (lf 3359031) (lf 3359031))) (node (node (lf 158336117375000) (lf 1008892084881096732) (lf 158336117375000) (lf 158336117375000)) (node (lf 7047028805) (lf 8486421118188385828936) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 7231790286609372577804) (lf 15906676941) (lf 15906676941)) (node (lf 3539307) (lf 7674728344649111994430) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 909801899774525448) (lf 5436465225) (lf 5436465225)) (node (lf 2105533) (lf 7305766418486741418004) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 102261695397899) (lf 11879456909) (lf 11879456909)) (node (lf 12953559227) (lf 1035922479409578028) (lf 12953559227) (lf 12953559227)) (node (lf 14966939803) (lf 909820591472197674) (lf 14966939803) (lf 14966939803)) (node (lf 3227927) (lf 7674701303260138422298) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462601) (lf 774702705905336344) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115941660810297348) (lf 139646433148982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 6493992579054663139336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 7305793452179133595690) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 9371981927318366765128) (lf 128107132035209) (lf 128107132035209)) (node (lf 663601) (lf 7674539165976971395084) (lf 663601) (lf 663601)) (node (lf 3473785) (lf 7674755370644922777670) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 15435874356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 1144037459110920276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023603) (lf 936849886958714892) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 94567060111404) (lf 1138699) (lf 1138699)) (node (lf 105564995960976) (lf 17046683734) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 134702523645972) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 7453250300183650320406) (lf 17249018081) (lf 17249018081))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866527) (lf 123151745466420) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 134705745166440) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 909828290805055524) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 1026904284635775000) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151012419) (lf 1144016568389910586) (lf 56630151012419) (lf 56630151012419)) (node (lf 7047274569) (lf 909828288926007304) (lf 7047274569) (lf 7047274569)) (node (lf 3457357) (lf 7674728336952530599984) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 1116976279532273688) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 105565599039546) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 1144050653250650198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800663) (lf 7010438369321756573716) (lf 8523800663) (lf 8523800663))) (node (node (lf 112710479126669) (lf 105557411659787) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 900814488306352172) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272597) (lf 1103478676735262756) (lf 6510272597) (lf 6510272597)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))) (node (node (lf 85772108734610) (lf 1026943867054456843) (lf 85772108734610) (lf 85772108734610)) (node (lf 1153027620231151800) (lf 102260353220662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 1103509466014089296) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457325) (lf 882806693175001126) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 1026906483658752028) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 1144019866924793920) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 8191264170624869285896) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3318163) (lf 1044942878038360132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 126456722931776) (lf 130304007577771) (lf 130304007577771)) (node (lf 778319) (lf 1103458883646619656) (lf 778319) (lf 778319)) (node (lf 9445854497302812360888) (lf 7674593213570546450452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1695889) (lf 7113981963) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957843482) (lf 1035922479140995116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967241) (lf 1103489671985922086) (lf 8120967241) (lf 8120967241)) (node (lf 3211535) (lf 6494019610548032061466) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 112157300195382) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 6051207670890045292552) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 7674755353052736733222) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1144000075715477532) (lf 2886000675) (lf 2886000675)) (node (lf 5436416009) (lf 1117002666804412488) (lf 5436416009) (lf 5436416009)) (node (lf 876647) (lf 8191020978444014092300) (lf 876647) (lf 876647)) (node (lf 3441009) (lf 8560181067388035842110) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122439) (lf 688139) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 125358016593996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 1103509461182251016) (lf 6510223433) (lf 6510223433)) (node (lf 1941725) (lf 7453367392674450538516) (lf 1941725) (lf 1941725))) (node (node (lf 14027202705) (lf 918839882200645643) (lf 14027202705) (lf 14027202705)) (node (lf 12953559197) (lf 102258474139700) (lf 12953559197) (lf 12953559197)) (node (lf 122060556288154) (lf 882802292242808880) (lf 122060556288154) (lf 122060556288154)) (node (lf 3162395) (lf 7674737332057157451802) (lf 3162395) (lf 3162395))) (node (node (lf 101165338640520) (lf 837753097467379736) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907840344261) (lf 1117015860944044086) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 6494001586253917896712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 8560181056392919564330) (lf 3178821) (lf 3178821))) (node (node (lf 10773132750418740527108) (lf 11543429164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044949476249747592) (lf 1144026463994544204) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 958563) (lf 8560027917512914272268) (lf 958563) (lf 958563)) (node (lf 3375485) (lf 8560226109981379395658) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212269080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 12482723894) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 136347495776340) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108019663920054450) (lf 7674701295563557027852) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 614411) (lf 864785690750451723) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1103509461987557396) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7674638250666331865110) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 1144026463994478603) (lf 29139004497941) (lf 29139004497941)) (node (lf 9371810785588751483038) (lf 1035951066443415604) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 1103492972131467326) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7453367401470543560740) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186389) (lf 10469408796) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 1144016568390074426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 7305766411889671651336) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244369) (lf 7674755358550294872112) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9371981940512506298464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 6125012668180596998164) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 9328836660) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 918828887084285996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510272585) (lf 1103490771363348516) (lf 6510272585) (lf 6510272585)) (node (lf 3211529) (lf 7674755344256643710998) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1144037459110920203) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1116994970222805046) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 6051162634893771505672) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 85767678771228) (lf 14966841503) (lf 14966841503)) (node (lf 5436416071) (lf 9371954901322555981888) (lf 5436416071) (lf 5436416071)) (node (lf 7315742797) (lf 5534689831825006821388) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 1044943977549987910) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 1105974) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 1103472077786349576) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 7305703368091958116372) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 864793387331960843) (lf 1302663) (lf 1302663)) (node (lf 103916399583387) (lf 1008900880974135340) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792315561036808216) (lf 1103496269055787046) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3326223) (lf 8191120065332397817882) (lf 3326223) (lf 3326223))) (node (node (lf 204823) (lf 123155503644696) (lf 204823) (lf 204823)) (node (lf 55530505150531) (lf 125351037141046) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506491) (lf 8560226090190170095654) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 1144000075715493916) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147973) (lf 8486511190180933402696) (lf 128106595147973) (lf 128106595147973)) (node (lf 843855) (lf 7453160222693544607756) (lf 843855) (lf 843855)) (node (lf 3391859) (lf 8560226103384309628990) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 139651667968076) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 1103472078054785036) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089087) (lf 7674755343157132083220) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 109956800512052) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 909823890007081008) (lf 1810637) (lf 1810637)) (node (lf 3293467) (lf 8560226083593100328986) (lf 3293467) (lf 3293467))) (node (node (lf 1270030489893355530) (lf 837753100688637976) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1026932878649893058) (lf 136347495776310) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608413863) (lf 6494019600652427411464) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 8560226092389193351210) (lf 3162439) (lf 3162439))) (node (node (lf 94569074278532) (lf 11543593004) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 1035940071595622476) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007699) (lf 7674593209172499939340) (lf 1007699) (lf 1007699)) (lf 3473789))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 12885426228) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 125351037157460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 111830139851395718072385586) (lf 828759097855049740) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84122371432581) (lf 1138794) (lf 84122371432581) (lf 84122371432581)) (node (lf 167130062790700) (lf 868436) (lf 167130062790700) (lf 167130062790700)) (node (lf 1008921229322191048) (lf 909804098797781004) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754603131102) (lf 7453178242589612261398) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 12013707411) (lf 109956800512007) (lf 12013707411) (lf 12013707411)) (node (lf 1432213955031851066) (lf 5772050484) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1826911) (lf 134703329247300) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7453250307880231714852) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 900803494129762328) (lf 12550643867) (lf 12550643867)) (node (lf 1026932878649892996) (lf 8486367067296275890234) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1044962122311188646) (lf 7453277314084833198088) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342663) (lf 936849889374634032) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 83571944095768) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 704566) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301381) (lf 123152416637014) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040053) (lf 7674737324360576057356) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 94563771711499) (lf 1155085) (lf 1155085)) (node (lf 102266595197074) (lf 139653278580836) (lf 102266595197074) (lf 102266595197074)) (node (lf 12544308434414017740820) (lf 936831194120192022) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3252619) (lf 936849887629803542) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 7114227723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 175926223028272) (lf 1144039658134208564) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 1103496271069052996) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 7453250308979743342630) (lf 3195179) (lf 3195179))) (node (node (lf 846763051944411276) (lf 10469687324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007486189767) (lf 105558888316992) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 7674728314962298044424) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178841) (lf 909831590682116158) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 85767678558219) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 139650460008506) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 1117018059967381604) (lf 6376005711) (lf 6376005711)) (node (lf 8121147497) (lf 7453178241490100633620) (lf 8121147497) (lf 8121147497))) (node (node (lf 7527046286980775231620) (lf 105557411676171) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16644513944) (lf 918828887621337132) (lf 16644513944) (lf 16644513944)) (node (lf 8120885273) (lf 936838890701586468) (lf 8120885273) (lf 8120885273)) (node (lf 3178765) (lf 6272640667264605274138) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238822162438) (lf 85772107743256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13356277955) (lf 1035933474257109046) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 5534689829625983565832) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 8560145025396877279270) (lf 3473717) (lf 3473717))) (node (node (lf 6510092313) (lf 918820093004709916) (lf 6510092313) (lf 6510092313)) (node (lf 5436416069) (lf 1116998268758081600) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645)) (node (lf 3342697) (lf 1044957171689521246) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 126457259802696) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 1103490769484300296) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105589) (lf 909828289731313684) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 102260353220619) (lf 1695919) (lf 1695919)) (node (lf 855787295844155546) (lf 9150593961442522431532) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832722075) (lf 1103490771766001706) (lf 14832722075) (lf 14832722075)) (node (lf 3326229) (lf 936849887898239002) (lf 3326229) (lf 3326229))) (node (node (lf 204809) (lf 139648178307096) (lf 204809) (lf 204809)) (node (lf 55531042086981) (lf 125351037157430) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 6493947543058389352456) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 1044936280029069354) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 11543150636) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 9150611991234194735176) (lf 128107132035269) (lf 128107132035269)) (node (lf 892977) (lf 7010456379322219577356) (lf 892977) (lf 892977)) (node (lf 3408249) (lf 7674755369545411149892) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155655) (lf 105562176487435) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 704564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1035951066443415636) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 8560081960708442816524) (lf 2007219) (lf 2007219))) (node (node (lf 900799099506311300) (lf 17046757502) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 15301640278) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322158224) (lf 1103472078591655956) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249067257) (lf 828753600967917590) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161207443) (lf 112159514853452) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117051) (lf 7114227764) (lf 140200686117051) (lf 140200686117051)) (node (lf 1576329145255452750) (lf 114361558278224) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3277089) (lf 7453277329477995986980) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 1026904284635758616) (lf 1286173) (lf 1286173)) (node (lf 56630151028807) (lf 1008908577555513402) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 855785093397463048) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 7674701315354766327856) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 1008889888475185176) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 868406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 1144040757645852758) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 5682272796012252938260) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797121270128132100) (lf 94567060553772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716796102272647188) (lf 16643981418) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839052823) (lf 1103492969715548186) (lf 5839052823) (lf 5839052823)) (node (lf 3326211) (lf 8191210135125922136086) (lf 3326211) (lf 3326211))) (node (node (lf 86321931657349) (lf 123154631229526) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115557171377) (lf 864793387331960886) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668572) (lf 1103509465343000646) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326251) (lf 7453277330577507614758) (lf 3326251) (lf 3326251))) (node (node (lf 8117414155484147122316) (lf 10469851164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 1144019866924777536) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093896) (lf 8191246156226359771144) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162463) (lf 909834889216999492) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483200005) (lf 1144000075715018763) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 12885606464) (lf 97318390292645) (lf 97318390292645)) (node (lf 647243) (lf 9372063008604333998182) (lf 647243) (lf 647243)) (node (lf 136905775456441) (lf 828753600833699860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187975) (lf 5771804683) (lf 1187975) (lf 1187975)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120868937) (lf 101166210785318) (lf 8120868937) (lf 8120868937)) (node (lf 3293453) (lf 7453232287984164061210) (lf 3293453) (lf 3293453))) (node (node (lf 83573018345606) (lf 94568200896536) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624729795) (lf 112155823800374) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 7305577260705321746440) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408183) (lf 7453376409769309945894) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1026906483659014172) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 109956934828104) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 7305577262904345001996) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 7453376422963449479230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 13690896460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 1103496267042521096) (lf 6510223439) (lf 6510223439)) (node (lf 2007277) (lf 7453340371076686266388) (lf 2007277) (lf 2007277))) (node (node (lf 14026940557) (lf 102263910383674) (lf 14026940557) (lf 14026940557)) (node (lf 12685107373) (lf 1116987273641803820) (lf 12685107373) (lf 12685107373)) (node (lf 14161633435) (lf 1103509463463952426) (lf 14161633435) (lf 14161633435)) (node (lf 3277079) (lf 7305793443383040573466) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 9150359763266782461976) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904068) (lf 1026943867054456886) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7453367404769078444074) (lf 3473729) (lf 3473729))) (node (node (lf 29140078338083) (lf 109962706092076) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044949476249747652) (lf 1144024264971468872) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726385) (lf 8559982881516640485388) (lf 7315726385) (lf 7315726385)) (node (lf 3539321) (lf 8560199086184591867974) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 10201686040) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 868404) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124496039062568972) (lf 125351439925332) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859795) (lf 1044936278015803404) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 94561624227851) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 125359358771296) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704933443) (lf 936830094205911060) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 828759098526138390) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 864796144299262110) (lf 125351037157428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140202833862815) (lf 1103489673596534846) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260709) (lf 936849888569327652) (lf 3260709) (lf 3260709))) (node (node (lf 1946329101) (lf 1116976278525362200) (lf 1946329101) (lf 1946329101)) (node (lf 56630687883331) (lf 9371954898024021098554) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032805) (lf 936849886690279432) (lf 8121032805) (lf 8121032805)) (node (lf 3490125) (lf 7453376415266868084784) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 1143997877296545816) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 112162668904506) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1026943867457142880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800631) (lf 7305586274501646270484) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293049477) (lf 5637570571) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 94563771777068) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167561) (lf 792723702625468452) (lf 5839167561) (lf 5839167561)) (node (lf 3547567) (lf 7453376400973216923670) (lf 3547567) (lf 3547567))) (node (node (lf 83572884127876) (lf 123154362876000) (lf 83572884127876) (lf 83572884127876)) (node (lf 1153027620231151792) (lf 1008908577555300406) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859683) (lf 1103509466953613406) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 891813892429758502) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 1116978477548339228) (lf 14966579355) (lf 14966579355)) (node (lf 4899528773) (lf 8486511185782886891584) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 8191291192222633558024) (lf 1941613) (lf 1941613)) (node (lf 3342687) (lf 909835988728627270) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 1105972) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 12885770304) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1103463281693196296) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284664) (lf 7453250299084138692628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302667) (lf 136348502523958) (lf 1302667) (lf 1302667)) (node (lf 11585104749883086422042) (lf 94565114216492) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510157849) (lf 1103490771497566246) (lf 6510157849) (lf 6510157849)) (node (lf 3244303) (lf 7305676349792728727578) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 112160387203096) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 1117004865827602486) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 6493929528659879837704) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 8191264187117543702566) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 1008892084881113116) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874249) (lf 1008916274136924232) (lf 57729796874249) (lf 57729796874249)) (node (lf 1040491) (lf 8559955859918876213260) (lf 1040491) (lf 1040491)) (node (lf 3457393) (lf 7674755366246876266558) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 1106006) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 126457528238156) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292552) (lf 666609718516678668) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1941693) (lf 7674728321559367811092) (lf 1941693) (lf 1941693))) (node (node (lf 936845489248239752) (lf 105558753935371) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12684992669) (lf 5771804724) (lf 12684992669) (lf 12684992669)) (node (lf 120960373571738) (lf 1103490772168654896) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195163) (lf 8191246166121964421146) (lf 3195163) (lf 3195163))) (node (node (lf 101165338624136) (lf 864774695634255896) (lf 101165338624136) (lf 101165338624136)) (node (lf 112713432342661) (lf 1144037459110920246) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 828753600028393480) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 7674755355251759988778) (lf 3195205) (lf 3195205))) (node (node (lf 10773348923200854310916) (lf 123156845821996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044949476249731208) (lf 1008918473831350348) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 8560289163674697580624) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 83572212285464) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 12885426230) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 139646433312852) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 7305793435686459179020) (lf 991349) (lf 991349))) (node (node (lf 1155211) (lf 918828887084204043) (lf 1155211) (lf 1155211)) (node (lf 3557187603) (lf 139653010145376) (lf 3557187603) (lf 3557187603)) (node (lf 5704933445) (lf 1103472078725873686) (lf 5704933445) (lf 5704933445)) (node (lf 3187075) (lf 8560081966206000955414) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 9060401236) (lf 46731190542357) (lf 46731190542357)) (node (lf 1144019871287591070) (lf 123152416636980) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6510338129) (lf 909831586588475454) (lf 6510338129) (lf 6510338129)) (node (lf 3260711) (lf 7453376408669798318116) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 10469425180) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821732469624815622) (lf 9372062984415078187066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 7453340364479616499720) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 8191291214212866113584) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 85771235524636) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 125356808634426) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898083468) (lf 1117015860944126048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114800375) (lf 6272586620770541846548) (lf 17114800375) (lf 17114800375))) (node (node (lf 6346382602072256233604) (lf 123154362794036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136902151184537) (lf 94563771793452) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967255) (lf 909817292534661156) (lf 8120967255) (lf 8120967255)) (node (lf 3227913) (lf 8560199059796312801302) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 1144037459983581280) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 105558753935414) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 6272523563778688778248) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 1044936279760633894) (lf 3309873) (lf 3309873))) (node (node (lf 999903581552459926) (lf 8486367050803601473564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 1026926275271098432) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 5682263784414951669772) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 936859785516154954) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 442379) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 13422461000) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 1007723) (lf 7453277320681902964756) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 900822184887795723) (lf 1433735) (lf 1433735)) (node (lf 105015911276715) (lf 94565114232876) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449786056728) (lf 936839990213214246) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3178773) (lf 7305703371390492999706) (lf 3178773) (lf 3178773))) (node (node (lf 1677910025) (lf 125354526933016) (lf 1677910025) (lf 1677910025)) (node (lf 55531042021443) (lf 7114227766) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132933) (lf 7453160220494521352200) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 7305703380186586021930) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 1008892085552283676) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 1008916274808094792) (lf 110514274869385) (lf 110514274869385)) (node (lf 1040463) (lf 7674521151578461880332) (lf 1040463) (lf 1040463)) (node (lf 3424627) (lf 7453376426261984362564) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1188963496369373188) (lf 15436144742) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12819226795) (lf 704596) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 1103478675124649996) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523604031) (lf 8560199058696801173524) (lf 8523604031) (lf 8523604031))) (node (node (lf 5570207763) (lf 1026926274868150283) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956091) (lf 109956934729780) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810589) (lf 936845487368699952) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 1270046982634954762) (lf 9371783742546483036184) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 918844288368394372) (lf 1144050653250650166) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 127008828350631) (lf 7453250292487068925960) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 855785096081817648) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642914) (lf 136350985551916) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 8191102043237306908684) (lf 1007667) (lf 1007667)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 1324087979878400006) (lf 13422362676) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1679437) (lf 7114244180) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 7305703363693911605260) (lf 2023669) (lf 2023669))) (node (node (lf 110511187435657) (lf 16644104312) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 16643981396) (lf 106114751783085) (lf 106114751783085)) (node (lf 8265082710607389065360) (lf 1103496267310956556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754603131070) (lf 7305649325995941199894) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 14161191059) (lf 109960223178824) (lf 14161191059) (lf 14161191059)) (node (lf 1432213954964701238) (lf 123151745450036) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825498701911) (lf 134703463465030) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 8560054952304818077732) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776339) (lf 8265042148516679974936) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7674638242969750470664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 1044936280431722544) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138823) (lf 83572212531224) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 15033172022) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1117015860944044118) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 8191246158425383026700) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 94567328825388) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 15435907174) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151127) (lf 1103509462121775126) (lf 5839151127) (lf 5839151127)) (node (lf 3260675) (lf 1044936278686892054) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 139646433132555) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691421881) (lf 136347495776308) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490641) (lf 936856482887630916) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 7674611237864660615206) (lf 3244331) (lf 3244331))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927851487757353094) (lf 1008911876090396736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093924) (lf 8191237149027105013768) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211609) (lf 936853188446388286) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409392645) (lf 1008892084880637963) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 109964048269376) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 663631) (lf 9372063007504822370404) (lf 663631) (lf 663631)) (node (lf 1693419988264583272) (lf 828752501322055700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647179) (lf 5637586955) (lf 647179) (lf 647179)) (node (lf 136352328261784) (lf 8265060173910305767468) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510256201) (lf 1103503965503078436) (lf 6510256201) (lf 6510256201)) (node (lf 3195149) (lf 6494001596149522546714) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301523) (lf 702645110390882328) (lf 87421443301523) (lf 87421443301523)) (node (lf 13624713411) (lf 1116998268757737526) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7305793449980110340134) (lf 3506485) (lf 3506485))) (node (node (lf 158333969596440) (lf 9150503880653881835548) (lf 158333969596440) (lf 158333969596440)) (node (lf 57729796874309) (lf 1144019866924957760) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 828743704692031500) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7305793463174249873470) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7231862348606289805445) (lf 12885426187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 13422641224) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 909801899371872264) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105581) (lf 936849887495585812) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 102263910219834) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846779546229620890) (lf 9371954890327439704108) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967005387) (lf 909820591069544490) (lf 14967005387) (lf 14967005387)) (node (lf 3162391) (lf 7305766421785276301338) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 7379472332187444281368) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926090784102505085681668) (lf 7114244150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 7453178234893030866952) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 7453340383171314171946) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 11543167020) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 1035937872572366920) (lf 114912455598217) (lf 114912455598217)) (node (lf 860241) (lf 7305604284502109274124) (lf 860241) (lf 860241)) (node (lf 3424633) (lf 8560199085085080240196) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 702645113813434392) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 15033172020) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 123152416637012) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 855785093665898508) (lf 2023651) (lf 2023651))) (node (node (lf 900803497552822404) (lf 17046683659) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318457409680) (lf 15435874390) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1103473178103300116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249067233) (lf 7453232285785140805654) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013756563) (lf 112155958018059) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 136347495596084) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357932668993614) (lf 134704134553680) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3326241) (lf 7674638258362913259556) (lf 3326241) (lf 3326241))) (node (node (lf 1946378261) (lf 1116976278525345816) (lf 1946378261) (lf 1946378261)) (node (lf 56630687899719) (lf 102261695610938) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 882806691161735176) (lf 7047274597) (lf 7047274597)) (node (lf 3342667) (lf 7305793455477668479024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 1008889888743620632) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 16643981366) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 136347495776342) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 6272568606372032331796) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797121271134789642) (lf 94567328989228) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1387172460461588500) (lf 17046683754) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641470487) (lf 909811795379175450) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 702645114753925252) (lf 139646433148939) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 141300197695665) (lf 918836583665713206) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 1103496271471706186) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 7674638259462424887334) (lf 3391789) (lf 3391789))) (node (node (lf 990895282651824268) (lf 774704904928591900) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177349128326) (lf 105560230510656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080077512) (lf 8560181037701221892104) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211615) (lf 936856486981271620) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511147) (lf 123158187999296) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1144050653250650218) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 7305658332095684329492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 9328836662) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909034) (lf 94563772039212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5704851481) (lf 134702523793446) (lf 5704851481) (lf 5704851481)) (node (lf 3326221) (lf 7674593216869081333786) (lf 3326221) (lf 3326221))) (node (node (lf 86871620378758) (lf 10200973336) (lf 86871620378758) (lf 86871620378758)) (node (lf 14161600707) (lf 112155958018102) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 7453151213295266594824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 7674737338654227218470) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 85769021194268) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 1008916274136907848) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 7453151215494289850380) (lf 15906480301) (lf 15906480301)) (node (lf 3309935) (lf 7674737351848366751806) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 13690830859) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 13690912844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 936823497538797576) (lf 5436448841) (lf 5436448841)) (node (lf 2007261) (lf 7674701299961603538964) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 1144016568389681163) (lf 11879456905) (lf 11879456905)) (node (lf 12685107357) (lf 1144008871808679980) (lf 12685107357) (lf 12685107357)) (node (lf 122060556353738) (lf 134702523875376) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293463) (lf 7453367395972985421850) (lf 3293463) (lf 3293463))) (node (node (lf 84122707067016) (lf 1026904284635496472) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907571876035) (lf 1035951066443415606) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274567) (lf 7453223270889304653832) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 7453376411968333201450) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 1035940071327039564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047094321) (lf 7305649320498383061004) (lf 7047094321) (lf 7047094321)) (node (lf 3187075) (lf 8191291226307494019142) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 774702707851493400) (lf 548883) (lf 548883)) (node (lf 126455515504774) (lf 16643981364) (lf 126455515504774) (lf 126455515504774)) (node (lf 12249124497688531337228) (lf 126450951569492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859763) (lf 7305766414088694906892) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 837764097751072812) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 1103496267847827476) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 7305703369191469744150) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 112157300195339) (lf 29139004465171) (lf 29139004465171)) (node (lf 1144019871287689390) (lf 7114244148) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 17114587343) (lf 1103490773108179006) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 1044936279626416164) (lf 3162407) (lf 3162407))) (node (node (lf 1279038238836817932) (lf 9150593950447406153752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687948871) (lf 9371981919621785370682) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258185) (lf 999900281473581064) (lf 7047258185) (lf 7047258185)) (node (lf 3178833) (lf 7674737344151785357360) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 12482936890) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9150612004428334268512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798679) (lf 7453160227091591118868) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479093893) (lf 9328820276) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 1026915279751774252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120885333) (lf 134702523777060) (lf 8120885333) (lf 8120885333)) (node (lf 3383707) (lf 7674737329858134196246) (lf 3383707) (lf 3383707))) (node (node (lf 85771907383428) (lf 123152416636939) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231119024) (lf 1026922976333217846) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 837755296490635292) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 1008911876761583680) (lf 57729259987013) (lf 57729259987013)) (node (lf 893035) (lf 8560226073697495678984) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 425995) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 136352327729216) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 1103464381204840456) (lf 14027448519) (lf 14027448519)) (node (lf 1121531563521933496) (lf 7674611227969055965204) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433739) (lf 136348770959414) (lf 1433739) (lf 1433739)) (node (lf 105016045559979) (lf 1116987273641623596) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967193) (lf 909818392046288934) (lf 8120967193) (lf 8120967193)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687))) (node (node (lf 1677910037) (lf 10201235480) (lf 1677910037) (lf 1677910037)) (node (lf 42336097181763) (lf 5772050486) (lf 42336097181763) (lf 42336097181763)) (node (lf 107598678076773038304034852) (lf 828744803935240200) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440955) (lf 8560199068592405823526) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 85769021210652) (lf 11208532131) (lf 11208532131)) (node (lf 7047028745) (lf 109958277021768) (lf 7047028745) (lf 7047028745)) (node (lf 876623) (lf 5682272791614206427148) (lf 876623) (lf 876623)) (node (lf 3482023) (lf 8560199081786545356862) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 13691076684) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 1103463281961631756) (lf 114912858317001) (lf 114912858317001)) (node (lf 1810621) (lf 7453376399873705295892) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 105562176667712) (lf 1204243) (lf 1204243)) (node (lf 864795044787617948) (lf 900825483422728244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122059885199514) (lf 909823889604427824) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244315) (lf 7674755346455666966554) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 1143997876691976216) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 126450951569462) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643271) (lf 7453232278088559411208) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 8191264189316566958122) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7010510422517748121612) (lf 974899) (lf 974899)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 837753097467133963) (lf 1138821) (lf 1138821)) (node (lf 10994520700901422022666) (lf 13422362678) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121509793849541) (lf 1144050653250650196) (lf 121509793849541) (lf 121509793849541)) (node (lf 958565) (lf 7453367388276404027404) (lf 958565) (lf 958565))) (node (node (lf 1269899) (lf 94567060373548) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 5704933397) (lf 1103478675795738646) (lf 5704933397) (lf 5704933397)) (node (lf 3195139) (lf 855785094336987158) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 9328836692) (lf 46732801155093) (lf 46732801155093)) (node (lf 1144019321196232862) (lf 1117015860944044084) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 794719) (lf 1103509464806129726) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 7674755351953225105444) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230797) (lf 105563585773596) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848774) (lf 900825484228100160) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 7674701293364533772296) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391829) (lf 8560226095687728234544) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1144037459111002208) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 828747003763834900) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 123154631229492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12886417560) (lf 1116987273641377836) (lf 12886417560) (lf 12886417560)) (node (lf 6510272537) (lf 1103492970386636836) (lf 6510272537) (lf 6510272537)) (node (lf 3260681) (lf 8560226081394077073430) (lf 3260681) (lf 3260681))) (node (node (lf 10256632912558071889926) (lf 125351439925259) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5033730115) (lf 105558888153142) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 6493884492663606050824) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 7305766428382346068006) (lf 3375413) (lf 3375413))) (node (node (lf 4362313753) (lf 864776897476165660) (lf 4362313753) (lf 4362313753)) (node (lf 7047028807) (lf 9150611986836148224064) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 6051198665889813790732) (lf 893029) (lf 893029)) (node (lf 3457381) (lf 999910180299456586) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 1138742) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 13422477384) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 792708309462679560) (lf 14966972615) (lf 14966972615)) (node (lf 1007675) (lf 7674638249566820237332) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 918836583665713163) (lf 1695879) (lf 1695879)) (node (lf 105015911211163) (lf 1116987273641639980) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449651839000) (lf 1103509463195516966) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3195157) (lf 7453277323980437848090) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 126454038577176) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 136347495596086) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 7674521149379438624776) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211583) (lf 7453277332776530870314) (lf 3211583) (lf 3211583))) (node (node (lf 11476983971) (lf 9150593952646429409308) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 9150593976835685220424) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523702375) (lf 6125012663782550487052) (lf 8523702375) (lf 8523702375)) (node (lf 3539315) (lf 7674737355146901635140) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205143286557491204) (lf 15435874315) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226791) (lf 15033172052) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 1103489670241091596) (lf 114912724066449) (lf 114912724066449)) (node (lf 14093884496544902398014) (lf 8191291198819703324692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 1008916274136809524) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1103496269726875696) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925))) (node (node (lf 1270046982567772170) (lf 864774698452910104) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8412634141899923931268) (lf 864793388674187322) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 828759097586614280) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 882806693846089776) (lf 3227975) (lf 3227975))) (node (node (lf 125355399856260) (lf 139649520484396) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094792527882) (lf 1144026463994724428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 7305676342096147333132) (lf 811091) (lf 811091)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 85771235328007) (lf 286725) (lf 286725)) (node (lf 1324114368157466630) (lf 13690830900) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388921925) (lf 136347495612500) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7453277316283856453644) (lf 2007267) (lf 2007267))) (node (node (lf 684626317392527492) (lf 16643981323) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751766673) (lf 17046683732) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 936825696562053132) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153061708849987774) (lf 7453223278585886048278) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405487) (lf 125351037141044) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913288357932668993614) (lf 111063023394890) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 12550627475) (lf 83568655761432) (lf 12550627475) (lf 12550627475)) (node (lf 43435608825923) (lf 900822185693216826) (lf 43435608825923) (lf 43435608825923)) (node (lf 1108013067185733798) (lf 8191147077034557440008) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3195211) (lf 7305766433879904206896) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 83571944112152) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 15301640246) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 125351439925334) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 7674755338759085572108) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652997285959254020) (lf 1008900880973791243) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387172460461703204) (lf 136354877866086) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376054855) (lf 1103472078994309146) (lf 6376054855) (lf 6376054855)) (node (lf 3293443) (lf 7305766419586253045782) (lf 3293443) (lf 3293443))) (node (node (lf 83418980840614172431630340) (lf 123154362794070) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115691389105) (lf 139646433312820) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 1103509465208782916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715))) (node (node (lf 990895282651873428) (lf 125354795368476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486430125394151096454) (lf 105560230494272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 8560172030501967134728) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227993) (lf 999903583229689918) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483134469) (lf 85769020735499) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 112163071557696) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 1117019159479009382) (lf 5302214727) (lf 5302214727)) (node (lf 141303956300009) (lf 7453223277486374420500) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 148439304323078) (lf 9328820278) (lf 148439304323078) (lf 148439304323078)) (node (lf 1531963) (lf 8412634126500250615852) (lf 1531963) (lf 1531963)) (node (lf 8120967253) (lf 1103509463061299236) (lf 8120967253) (lf 8120967253)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 711652314142883974) (lf 8412417942723020161048) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161584323) (lf 109956934729782) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7010429355525432049672) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7453367402570055188518) (lf 3522869) (lf 3522869))) (node (node (lf 158336117080088) (lf 85767679016988) (lf 158336117080088) (lf 158336117080088)) (node (lf 44535120437257) (lf 9372062987713613070400) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 7010429357724455305228) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 7453367415764194721854) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 12886040640) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 136352864600136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 1103492968507588616) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105565) (lf 1044936278552674324) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 855786745484361882) (lf 1026915280154820652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005339) (lf 1103492970789290026) (lf 14967005339) (lf 14967005339)) (node (lf 3211543) (lf 7453340374375221149722) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 774702704563159064) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681079912863791333380) (lf 136347495612470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 6272631650169745866760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 8191210146121038413866) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 9150620998433449492552) (lf 128106595131529) (lf 128106595131529)) (node (lf 860209) (lf 7453178237092054122508) (lf 860209) (lf 860209)) (node (lf 3449251) (lf 8560226106682844512324) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 702645114081869848) (lf 286731) (lf 286731)) (node (lf 95668720124038) (lf 15301640244) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124497688531386436) (lf 1117015860944044116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635))) (node (node (lf 900803498022609030) (lf 17046790270) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 864788446912544912) (lf 16643981398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1103478675661520916) (lf 1728595) (lf 1728595)) (node (lf 17249067201) (lf 7674593214670058078230) (lf 17249067201) (lf 17249067201))) (node (node (lf 14161240211) (lf 1008918473160097803) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 139646433132596) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 114361558327376) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 8560081973902582349860) (lf 3195173) (lf 3195173))) (node (node (lf 1946378253) (lf 1008889885857857560) (lf 1946378253) (lf 1946378253)) (node (lf 47834057990211) (lf 1144016568389894202) (lf 47834057990211) (lf 47834057990211)) (node (lf 8121032807) (lf 891813890416492552) (lf 8121032807) (lf 8121032807)) (node (lf 3375437) (lf 7453367408067613327408) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 1035911486239457304) (lf 1335435) (lf 1335435)) (node (lf 837765199746654346) (lf 17046683702) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 139646433312854) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800679) (lf 828744804740546580) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293082253) (lf 1144008871808172043) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 139654620758136) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1103509462390210586) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251))) (node (node (lf 702645114753925252) (lf 139647305891926) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 869299194305118384) (lf 102260219002934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 1103509465611436106) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440941) (lf 855785095410728998) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 85767544537116) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1116998268757917760) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 7674755336560062316552) (lf 7181262891) (lf 7181262891)) (node (lf 3277151) (lf 999906881764573252) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 125357211287616) (lf 97318390292621) (lf 97318390292621)) (node (lf 647239) (lf 16443179131) (lf 647239) (lf 647239)) (node (lf 1153058410315284712) (lf 7453232284685629177876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1433745) (lf 123151745204235) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957909018) (lf 1008900880974118956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120868889) (lf 101166210834470) (lf 8120868889) (lf 8120868889)) (node (lf 3162383) (lf 8191102050933888303130) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 102264782405656) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 1026932871938015286) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 7674512142180183867400) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 8560181054193896308774) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 1116978477548601372) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 109958277005384) (lf 7047094345) (lf 7047094345)) (node (lf 130307430383788) (lf 7674512144379207122956) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408241) (lf 8191246185913173721150) (lf 3408241) (lf 3408241)))) (node (node (node (lf 581639) (lf 1106004) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 1103503963624030216) (lf 6510223437) (lf 6510223437)) (node (lf 2007229) (lf 7305793440084505690132) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 900825483422728203) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 9372062976718496792620) (lf 12953559213) (lf 12953559213)) (node (lf 122060556353690) (lf 1103489672657010736) (lf 122060556353690) (lf 122060556353690)) (node (lf 3326231) (lf 7453376403172240179226) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 1116976278525083672) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907840311491) (lf 123152416636982) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274535) (lf 7674584199774221926408) (lf 7047274535) (lf 7047274535)) (node (lf 3457347) (lf 7674737340853250474026) (lf 3457347) (lf 3457347))) (node (node (lf 55528894275589) (lf 11543412780) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044945627757707400) (lf 112157300260940) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657384043480219696) (lf 7453223273088327909388) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 774702701744422923) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 17046683700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1144040757645852756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 837764092583575563) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 15033253984) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 936830094608564244) (lf 1728707) (lf 1728707)) (node (lf 1157564758855778496) (lf 7453277321781414592534) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 46732801122323) (lf 112159515033676) (lf 46732801122323) (lf 46732801122323)) (node (lf 1144019871287689374) (lf 136347495612468) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1144037465621381278) (lf 909831586185822270) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211559) (lf 7453340379872779288612) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1116994970223198266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 7231979435594699227144) (lf 8121032777) (lf 8121032777)) (node (lf 3211601) (lf 8560181059691454447664) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 12482953274) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 1035951066711900256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 7674521155976508391444) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 5771788299) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 837764092583657516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839167513) (lf 1103489671851704356) (lf 5839167513) (lf 5839167513)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761))) (node (node (lf 85772108734596) (lf 1144037459715145824) (lf 85772108734596) (lf 85772108734596)) (node (lf 1153027620096901296) (lf 1035930175722176566) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181475939) (lf 5534653800828964536328) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 936849888703545382) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 85767544553500) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 8560289124092278980616) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 999907981276201030) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 1138740) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1103466580228128776) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410180968632) (lf 828759098391920660) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1695883) (lf 139646432886795) (lf 1695883) (lf 1695883)) (node (lf 105016045559963) (lf 1144008871808499756) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120770585) (lf 909818392448942118) (lf 8120770585) (lf 8120770585)) (node (lf 3293455) (lf 7674611231267590848538) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 10201251864) (lf 1677910025) (lf 1677910025)) (node (lf 46734412128323) (lf 123151745450038) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425541) (lf 7231799291609604079624) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473723) (lf 8191291208715307974694) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1116978477548617756) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 1117002666804428872) (lf 114912455614661) (lf 114912455614661)) (node (lf 1040487) (lf 7305586270103599759372) (lf 1040487) (lf 1040487)) (node (lf 3359091) (lf 8191291221909447508030) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 15033524320) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 136353133035596) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 666609718919331852) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153055660864929980) (lf 7674737328758622568468) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1543675923) (lf 105558888153099) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1116998268757737524) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1103492971191943216) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 8560199061995336056858) (lf 3277083) (lf 3277083))) (node (node (lf 10404224881745549475850) (lf 7084387477402337886232) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 125907840311429) (lf 1144040757645852726) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288199) (lf 7674593206973476683784) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 8560199070791429079082) (lf 3342661) (lf 3342661))) (node (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829040083011) (lf 1026932872340865100) (lf 58829040083011) (lf 58829040083011)) (node (lf 1007715) (lf 7453232280287582666764) (lf 1007715) (lf 1007715)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 864774695634010123) (lf 1204357) (lf 1204357)) (node (lf 10994736873683535806474) (lf 13690830902) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 1026943867054456918) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 7674728317161321299980) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 94567328809004) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 15301689444) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 134702523662358) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 891813891356016662) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 123154362794068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 1144037459110920244) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 1103490773510832196) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 8560226089090658467876) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 109961632350236) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 900825484362317888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 7305793433487435923464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 882809992917844030) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 85767544340491) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 12483117114) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465227) (lf 9372063005305799114848) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 7010456383720266088468) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046280383705464964) (lf 139646432870411) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16644571321) (lf 900814489246040108) (lf 16644571321) (lf 16644571321)) (node (lf 8120885321) (lf 909817292937314340) (lf 8120885321) (lf 8120885321)) (node (lf 3293449) (lf 7305649328194964455450) (lf 3293449) (lf 3293449))) (node (node (lf 10256777027746147745798) (lf 1144039658134208523) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5033746499) (lf 1008911876090232886) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 7453340380972290916390) (lf 3391797) (lf 3391797))) (node (node (lf 6509797401) (lf 900805693018800156) (lf 6509797401) (lf 6509797401)) (node (lf 4899528713) (lf 1035933474525855808) (lf 4899528713) (lf 4899528713)) (node (lf 893005) (lf 6124985642184786214924) (lf 893005) (lf 893005)) (node (lf 3506533) (lf 1044946176573243466) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 12482723851) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 999913480378728646) (lf 134702523547656) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1007725) (lf 882806691967041556) (lf 1007725) (lf 1007725))) (node (node (lf 1433759) (lf 102260219002891) (lf 1433759) (lf 1433759)) (node (lf 855787295844221098) (lf 8486511174787770613804) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967087307) (lf 1103478677137915946) (lf 14967087307) (lf 14967087307)) (node (lf 3227925) (lf 7674638252865355120666) (lf 3227925) (lf 3227925))) (node (node (lf 204821) (lf 10201415704) (lf 204821) (lf 204821)) (node (lf 55530505183301) (lf 139646433132598) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 8191029983444245594120) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 8560081977201117233194) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 9150611967044938924060) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614601) (lf 9371954905720602493000) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523669583) (lf 6272586616372495335436) (lf 8523669583) (lf 8523669583)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989884648439812) (lf 15436177510) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450033) (lf 15301640276) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1103490769752735756) (lf 123709085556881) (lf 123709085556881)) (node (lf 141304358953183) (lf 8560226080294565445652) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10134659219) (lf 1144019866924613643) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1008918473160097844) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 936845487771353136) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 7674593222366639472676) (lf 3473693) (lf 3473693))) (node (node (lf 10671595675) (lf 9371810764144247308312) (lf 10671595675) (lf 10671595675)) (node (lf 1026930679425286276) (lf 864793388808405050) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108013067185963206) (lf 7010555456314998652936) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3260743) (lf 891813893100847152) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 442420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 9372062994310682837068) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 7453250294686092181516) (lf 811059) (lf 811059)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p31656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a402081cf2256088a36cc6d9018d462611a828ca30f01a40ab813ea30b033406f828ca3070c7c14443fd8b5e0ff28c0c2f9038945fe8808798a2fb0f04351c0690d4545ee06f80d9041d423684682068fb31fd43ec8602a2f30bec50c517786860dea8b8c06922e10c061648300a2eb01a404051738962071a8b8c04100f545be0c780a6a2db055c38e46d58daa031a884c06900860f3403e509d80d2442238ec06921c21ec438e82050026001c84e50e180d21afc37690e0a19f433c104516b8316071a3b0c7cb0ec145a618f9167846a0a22859d0b30511459612d8292a2c703f404b82c9056205dc8a39161a1a61bd28afc7b10e51457607f8073036e05223bac7df0ee9456e0eb826ca2b303fc887414b80e6052a3c1c7630f05455e1938290a2ab03fc09947158e2a031a8a9c05b04a645460eb81f8a29f03a4144514da2060712888c05f2221452e03480a700fa452688086c6a28f03f409e421d8592087288fc075223d451606f913ca287025c10e511d8c3644723a9c8030fea1d4a8a0d0d30e1144fe3e58726a27b0334148513b81d244a289cc79b0ec61b3289bc07708aa0e961a183a4a26b017c09951338e521ec4365513181d2096c144512f84ea0a42896c09b01d2096c87a512b8e5200643d886a6a253096c146512784ea083a892c6450cc21f8c3fa87f2a1b3033406c90d8a24701cc890c0ff0295447e13a9080a23b189c32247e58fce1f9236bc6d7018d1e763fa879ca237188414c82a8a0a71c848298282a2330744879d0f3211519f631885050cf9445e14c82a6a0f70a7417f82ce8fff20043ff907a8dbb1b743f786b8a22b06c418e511381ce1ab2888c1d503f141c63109070a21f01cc0da8146a0e30a64838510d8fda1c82885c0e7010d44260ab807aa20f2a942e98aa8a20b1f7c38c51038e1244063ef86baa1f701b487d50ff82ae071287ec06b018e43440a15071854e41c4167475190021d425bac5d716e943ee01f807a8d8b1fbc36250038c06198480187d6a1f31b3c06346b58d6a19f2849c61b0d6a41ea3dbc60321261eda87bc0eb21eb016c05d50e3812e01b40e890e321e7087c38b90f18fde1c8a867d0cf0e3143be03690e2a193063c06380a90e2b1b3c3f686c28d5b026c02880ba8d531e0c06386ad0db11a6e38a871d0d361aa435b878121911df636980c68d47031c36786d30d361a8c35b877d2193432403f50ed867643ae06383990da643a63ef877ca1cf1c5487150e58e3a1ec43c050e383a2081a870c07b000a04f286fc055204d437605390db85061b143f78736a1b3014c04350d78142114c07250d5a1a2031a866d0cd018d434e3ef86e8a1a31ba4867c7df0da5433636a90450279432e1ef857e8e771aa439d50c980120e62863c05b03f143163f686e4a187054404350c180d601040ab90bf80f6421e06390870d6d42f613e90bb80ea083a85cc7cb0ded42de10f869f8e461a7c85ac6d1018d42ce18f81c4a1631de43825099a1321c52857c59d03f942b63f68714a15701c404350a98fde1bca3bcc7ed0ef1429e38281c6a14b0c7c21e81c52147031c8438704a1430334144509f82d6021a375c6eb0f961c6a84ec13d00f6426e37290998fda1ada84bc707212b1fbc36e509390021f5a100c09f04014246354871ca11f0144043508d8e3a031c35486d6840309ec11741fb83f60084100508b83a20812844c283018e1cd4843c7ed0d9d421606680cf0639420e03a827d21030754107507f80e202323e9c07504fa075410846b18d621f4a80ac07706860ea23f8c023006e07e23a7c05720291ad63ff86b5062f1fc43304315862e037c18a46b38d661d3a838d0710ea141f60ef81e10c3141a61789068a0f7189c83947698fc61cfe3fa873e8d5f1f943578769064541e60718516a0ef40d401c50758c6619f23b2c7650e9320043a450738cb219f2838c8010e7940de15487418cc240dc3a047db8fb6180a3cfc7e70f3d41be31d8684a0db0b84171829f045941ae3f38740a0d31404833c0b1035141961788676a0c709ec115448d84f208b2241c48301a21232830c63305fa0ad282fc01f006a0dea82ec1d903ae0b9282dc2e105ca027c0eb827b0459416618582e0a0af01c407680868caf1a4432b5055a09a36d41de8da8a0a71fb439a505185d60b92827c2ef0ced41361e783b91b59412e03b83a4a0930024002800108820ee42558397027e411e3bf90458f961baa821c07708b241061d385750aee186281fc1b7029d40f606b80dd007140ee2de861d0aaa40e633087bb206f1f9c3fb503583b2076c30c503380ee11641d2503180ee193c31e83aca05f13f421b502d8d26195a815c63d0ca940a601a81348f571fb43d5502780e20fa404550258b9a19da811c6230cad4086311863b0ca5407e22b848aa03b01c4076808aa03701c41f3808aa03314942918676a02f115403b83d706860e9a806c4552019405603880ef07ca022a809c07108aa0f7c1d3501180e203bc1f28088a01f11541ef83a4a01b0f7c245500b8cc20c8c3f987f50ecd40262e68609200f14041798676a00b140433b500390021fc2800c1dd04551ee630d86450aa21f8c3fa87b89fff198439887d50ff13ff640087fe9ff717047fcc2810bdd3fde32e829d05f20b3210bc1dd04f2085a207c5bf081d3fd614085c10489) (ReplayFast.packedGroup 6 0x1cc0d28edd1e563d7404a82c903a2088c39487b10df21b4c7038735031e1ba407c8e5b02ca051a39ac09501ea03fc0bb81911cb51b4e1c48f80834b0204369873506423f548088f608347069433a81a2a02305a4039901101fe051e86c8146a02337fc7298ed5031e057c4a8894305e2068a7eac3891ec11d7603691df0e491cd604b81d10e6a0c0c6f382390e6f1cdc10f4719831e06346e64303812e074416482230e461fbc3ae87250fbe1c6403682070642175c18147378e461fbc39b86f28ebf025c16482230e521ec436586e9000a029a39ac73507123b8239ac1d1012e0b2411187290f621be40bd80e700e60e24043818d1cc51bce19082828dd3025c16491e502ed1b4e7918ecb012e0b243698df70472063c11087290f621b2c37c90c68da70e2479a46ad812e1c2c38387cb0fde1c9c379919a8713014403991c8810302041c48f3f1f123b9c7b28ea900da02540e886ad1c2e08e40c7821f0e461ca43f787b10da21b2c06380a700760124022808d9f8e39ac7d1807102d6023480883db1fa611047e546ad9f463b9c07e80950d5a0144073807121861b4a356c05101ce026c68c8071046a08dc35680bf1e2e14048e6910b02d6069c33982f1057e07e40fd85430b420dc42b046d383a201b4038821f21c61c94391856b0fbe1fbc37486d1027e031c1ca843d1f960eac1f083df1faa17b47e9438987123b747958f5d0e6a3a5a1c4c3890da61d7c76a8e911bfe0c840c78159074a45040e2475f812e07443af8e831bb20b2411c82230e521ec436586f9031e431e053800502ed427e18f82bc8ebf0ac40e8809700da1cd46f3823921e51cd615881d1012e01b416491ee8da73c8c7658e8d1bee025c16480fd0472088439487b10df2063c0bb43ad9ea20f7c7a5438980e2039c0288389075a3b5474890c30da51b962e684308da7039c1d286e50fda1c1439a8321038a062c8db86ac875b0eb474186d30def0144073807121851b4e15881d100a2039c19086f70fbe1b4c77046f7812e039c3848725038a087c0c582350d591b4e03680710dd2477484f8e42875b074404b82c904461c9439187df0fde1ba4383805101ce01c4861805101ce01c41d28ea1064207140c6909f1c690e9603682b1228d0e26765805101ce01c48618e8d00d63c8c164809701ce0e240c591f7218d0e2674680fd0592025c0bb86f30fde1c1c8df40818ebe1bdc79f8f891dce3d946cd8ea903a2025403681570712062c0c68e6b074a438c10f856b0e4a1c8c3ef87ef0d761b4403d8081018e010c1c591e8874b055c0e8806d013608d411b8f1700b602ec06580d101d63f4c8e587df0da6031c2208fcb205201b41d283ad0d6e15ac3f690e6874b01ec0408043075e0e947e351cb82ae01b435d87190102081c1d783bb0ad60eac7e550f5a396147c36787ed0e0a0a040e4438982ae03f404a806d02f21bd437987df0fde1aec37487190da21c1c03d8081230e081c06381c700860e242b5846723cd1bde3af91eb1e463b2c7468097059203f437b817ca18f025c04d82230442073c11a90f51df91bde16480970dee1f2c39382230442072c0e78235218e3bf28f5c06d23d60ac47418e971d22025416481d1044647de39187ef0da21d7406383210bb60c0a8f6c059025947ae8f68d6522da3a0a88cc15105791d7e8f591190ebe3cac7918d751d9637dc04b916f859200f411c82210e521ec4365916e8ebf0ac43af8e82a23344648f5809523da3cac7918d751d1a37dc16480690472088439287df0dd2055c8a351f586720e442b5843d23e73e4c8f8c077075947b6036809523da0b240e891ef84461c943ef8719211547b6748916d1af547ae79f8f891dce3d946cd8ea91c2e01b404a81d101fa00f411c821f21c61c9439187290ad61f7c3f787b10d421aec36886cb003201fc06380ab06aa0e1c8f4c46923cf3f1c7e590171fa544667658edd1bce3b540368093047244628f2c223227f44fc37b475f812a01b41588e971ab63a446ec82c903a200f411c82230e4a1c8c39487df0fde1ec435d87370d9601ec14181bd014d0cd60368301066a422a182c2c921160c1419ac7190fbe1d7a197c3350cd20cba3c6c7630f19415e02a9056810f014c04351e38fda1bc28f0c0930482011c05351df8fbe1c4438c81f30b1a081a107c0750066083a8eec0f702a604f28edc26f23b303a414851d7813a06cc8e1508180ea42028eac2750519474e01b8380a3a307540fe469f8d3e088a8e7c0572021473603880550115472e22180c6a39305a4885516380da458a8e3c3e101154716078845501c9470e078845701c947060198029029d1c5638a80aa810f059404346e18f961b828dfc321038946f64f489e705f627f28ddc7790d6d463e03480990d52463a8dcc07507ba15e41d551b7846a0a0a8dac405090d46ce8a081c8a3630cfc1fe50cfa19e031a8d7c77b0f0f1fbc3c351ad813e09cc07251ab80d2031c36787ed0d6e01fc003908ca1a3031c868813ea35301d413a80e4a34f0f1c23951a58102440c0e4519d812a46728d1c0d12343038c146519f85621c728cec0fd056243f28cdc223002605da8ccc0750ad6084a10ac0750429465e01e80aaa32b03441485193a2021c928c7c43f00d20cfc8c7519180d2463e1dd8398a31b031c369910100fd462e12d90c6a257)) (q (ReplayFast.packedGroup 6 0x1ec8ba8043075e0f541e883bf1e8e3d547a88f4b0abe109c1a1837c83a703f4862910d230e088410f8639094a0b2c0e982b50d66180a8dbc0eb084e02fa8d8c3af07a60eec7aa8f4b234b157c8cdc34306fd451e07e9146a32f427c8085193a2be087a8c8c32905821a2c18a518f839e010410f919300f545ce0c6815d01f200fc8b7c07b228f1adc1d6d1e302f1023604b83ad1bee08e40c78f35228e05440b4816b1d1a393c0d1806b008a029c04686c30d9203bc04287850e163d444cf8467038d453611c809720ea001c80851478102451c3918e8d02b2257a8a5c047039e44ce0539133043d451e6fb82391c9e011484f9074875b039c8638f35011b054404b816902d63a34727806b01fa06348a38efd239a02343c2877d0e0a434c0e3813f0a4212ac1d65147846e073c025821f0e4a1c9c36f90d30e1604948b9813ea257025c11b81cf202125f68c9807e86930d241a3861892d309944b4828112f9438687090df22be411410f86bd000e01ea893c07b2136437a890c64d057d40863459020a22f014c855510b8322423287cd0d9029143de023824120e943961f091cca1bb1e4c3f950cf81fe0522849d1052115423e0c580baa11b03e4374507ba1ca0e6239ac0690e6940a60119028a0eb024c86e471581261c52838c06d2119415603690ce8d6b196435a504180ee4102826c0972255410e223918e8d3701bc34d503f8696410a182c06d0609087604b821c87fb02641fe5031813246c2400c65921251ff6049914a8ff7188c81847f98b1641523fbc077238d1fd6076908e8fdf01dc8e247ed888246423f3c093232d1f7e32e90708fbb197483d47db80be07e23eac65920e91f361e8904c8f9701cc81f407f80d201fa03dc06900f501f6034807c8b63196c2d845538c3a154a0bbc09502ed081603682048157024c055421f812e087a0bcc09502f105f604a817c873701bc1cd439980de0e62053c093014d0fee04c83fa872f01bc1cb439f80de0e7a1cec06f073905ee04a817a841701b4105420780da081a104c06d0411050e0358142827f01ac09f414180d605021fcc09907f102a604980a8815b024c056440f88de103a155c62105550aa631082a8855b188415644a38c3e128a153c621054d088e04b82228c8b186c32242cd8cba0b32169c65d05a50b4632e82d0859f19741674221812e08822aac61d0aa9153e30e854e8aa318742a8408780e6021a3e3c7e70fb51d363f3874c8f771f9c3dd47b58fea1f72396c7f50e591a863ef86a08f4f1f7c3d347118fbe1c4236fc7df0dbd1e163f690f88d331fb434c476d8fda1e123adc76d0eb51d1e3b687468e671db439947038eda1c0a3d0c7b50f411e4e3da87928e031ed438043418faa0d023e2c7d50f8d1e463ea87908f7b1f543de46ab90021aaa3e1c8010f891d8e3b187c28f671d8c3d9479b8ec61e6a3bbc7630eed1ec63d887cc8f5f1f2c3d747a98f961ea2385c7cb0e151a763f7869c8ee71fbc3b9470f8fde1c3a330c7fd0cc11fce3fd86608fbb1fcc33047d78ff219823b7c7f70cc1180e3ee86028d571f5c30143418ede0d0200cc6ab00311a9e35380188d4b1a9400c46a18d42006234ec69d00311a6634c8018a1cf01a4873508b80da422a86fc0fd027b01ac09e50c781ce418e02890aaa0a711548dc503380ea449a816c621222d19f632c867c891b027c246502b813e418a32bc6230cad4076311902aa01f188c816500d80ee403a800c0ef2019030e04d80c2817f026c05f45638c4a158a201c0a10805084e03a8212842301d41084233813e08ca115c09f045508b604f822c845f027c1174729813e4002118c09f0461193e311864e874f01dc1d3414f80e6053a044c0710111023e038808e817b026c05e40bb813602ea060c09b0181052603981488ac318942b045698c4a15a22b2c6250ac9159e3128566811701c404546518c46194232ac6230ca9194e3118652831302740c443a980ee0ea21d5c07707551c8e0b391588da30d2c819430380aa407210bc0ef21bd051e03a8216818f1a3433b408d888a113c1d640818102051c79f8f891dce3d94036809503a20c0c70b8239031e087c39187290fde1ec436886cb018e029c01d803d009201140468d9a86073b9c1818d9b0de239ac89181671f454046829821e8de3025407c815d031a43ec35b87ed0de205e2181c3030d7705a47d1430380a201cc88541478102051c35d830320211cde0b391228e43058c0e3430386063b2c6f38ed5012608e40e887368607431c03683031af637fc01e8321031e1c8472990e721e7054489150e7a29a01ea863c0951e4635d48b78df6a18708d40fc46bb81021aec808cedd1e563d7404a82c903a2088c39487b10df23e047ea8e5b02ce3f548918e5a9fab025407c818d02ed1aee0a380810d763b547918d7b06421c84729912302ce3d8239ac52107a24692398c427090d1c860ae818d229a43ea369c7430d9f1f5439846bb828e020436786d30606359435d8e4302ce3b82369cd751d960b2419086d31c9e059c79a46cf80e61cd41818d650d76448472146bb8642074403680970136057487d86b70d761fb43ef86cf0e421c24063821f0392071411a823708d6062c76090f71de91cd60398d751d960b2419086d32242393a369c15d031a069635681c4829b01cc0a641478102) (ReplayFast.packedGroup 6 0x62c919c043228e01ea918c3d522ea48be35b922da15a15bc877522982a20334067922f0e6b1cd41e8831f22ea483c35b51eb8686412a4b4d22d02a2487c0e8806d1dee020417b89691aca3bd43aa8e4322d701641e88521244a45d411a86bd01761c2c8b54969a45a054490f808103b625a402c805b197525a60a889690e463fa411a80bb017e062c0d09231245247ac0fd5229a4523ae42f68ebaa45348a47f891e5a28e4792918ccbf1d0e48a478e4fe983a201b404b821f21c6489439290f10ad6440485a9175087a0e2c1d783ab1fd125a60a881d100da48bc9128235017602fc28081a70cd20bc403681d102a248bc4b49224a45f1bc473c522da43e3bdc04082f7245a35943aa8e430e463a0c0ab895e8eab07440ae803f21f632fc35b86b91d8242b4886909500b60814877821f044618dc11a87df053a02ec167818b0eaa048c3a680f7056d48b60ed922b82c6257a914d147244f0f448ba5225812e087c39290f1220242d42349174997732fc65d818d1c8d47961ea9174a39705740ab91cb1c693bde07380511dee47947958edd1eba01b40e88095218e05440b58e5b031a03e43a7808b1f1e0f7c02684a10dc23e4a911c773080a0d9a8f2cef700a2039c8f28ed5215605440b581691ca63a440c680f9242e022a910c51d0952071c8a0813ea42f0f941ef8f6b1eda013425084ab024a04fc86286daa3cb3bdc02880e7012e487c03681d1242e42ac0a8816b02d2390c8f28e8301ee087c392915f21a604fc2558eef07be40348e683391d82012c353521f811a3b2a77bcef71e563b747cc806d012a1114863815102d6487c72d4ef79dee3c8c76a8f7300da025422290c702a205ac729921f831a148490ec785214d486e2a681f29def014407392171d963bd403681d1218e022c0b58ef723cb01440738235046e02ec05f91e51d813bde04b821f21e217b485a8ef708820f84777521780f2076a90ac72721e242e490b90b4a403025c10f90f1216a3eec22085ed1f660f847df5011811a074480890df1b41423e25081249b430744036809718cb438c10f90f10bb242d24b4c5210a620a045da446b88d6071a0edcc6503b50ca682e81f883b7020404681db0e4601640e8806d012e36846338d5b01fa25a40a8908f1b5e0ca436b877d22be434c10f813f046a12a405d80bf1b62067c0d0842b0372115c8c8d0190a2e1a0433b43298e46356c07e8c6700b207448c88235017602fc0c5819f034210ac89f8677058e0ca418a8681242546462ec90e2a11f025c22285210dae1e148af8705043e071c11a908e92d3020404681db0e4636846ad8159010202340ed87231b42356c07e8c6700b207440368969088a36bc8c8818b033e068489f82c723f6087c11a80bf085648028c8c081011a076c0e88059012e02ec11a919692d3319c02c80970dae1e148af8705043e088c11a8237058e02ec6b6818b033e06840e29191063e25a433b4da180b231a60b590aa83b7076c632c0e701d617a46d741dba42a05440e881db18ca31a46a6818d01f20d6c6b6805b0bd236bc8fd821f046a02fc2138da0a3ef071c38486df220a1a84877853d23ed458609f916102f136866d08d4d09422a0a8fdc7271ceb42e40bc41db82a20744036809700a205a473a821f046a08dc05d80bf031614040d3867303b6391c07c85e91e3a109c78c804d0942049436d90ad0f0a1a64877843d06720e448fd4e7580da025c392872721e2434c88290b9216a43bc21e856b242e486471a80fd027e12ac73a83df0755485e90b9219831a03e40bc5217888a39e290ac95f218e35340a991cb1ab5484e2288db08dc30cec09286e10d4948461a191f0a41b483489f520f83a24434111920d858e0c4a905c1d121c6087c392859119ad48262b591f11c4147e60e890e3043e15ac392910123f1481e2b591f0a40b1adc901c4450f0944fe0bb913f044548068c88676a3ff440403f51fd86860e9a8fbc12323ee04928fcd0fb22ea47e41e883bf1cf2405c73a51fb8ad647c478d51f9a1f601ec0218e70a3d717242af8430997f08dc8c74cbb83a201b404b91eb046e391c65d8cbf01f243ec01f86b70d7242b48868699212a081487782230a7a048c0928637059647de816849323df1aac39e51eb83a2463c10f8e470e4a440487d51e980aa42aa849d0930e49479e19d839884d715bc7df426784d619cc13351e58a02069c33981dba39a07e40fd81db06e2158410b843086b7074411b90e306b6087a808c05101ce025c18f9011046a444c05f850105e2069a3aec34307b20dfa1adc1d10e4a441410286370e221b7c8af806d012e012c3ae835aa3bf40e42a950df8502294a3dbd08b0dd6437a1adc04b0d4e07c40f981250a7a0a942de835b0a9e124c3db4e7b9cf617b42b88e7907be39d28e5c1b5029947260198134a38f19dc890c329224147160538007043d46e607e86c30d92478c3858177038a0b1c0e9c31f06250236040808d1aea074c6fb8239031e00f405386c71e6a44048b9807b1c9e055c3918e8c83a7074c79a50e188d6072266bd10122e93356880807a894b063401f90e683a70bdc8b98e4f00b21c8c746815703a608d411b8efd094a01ec8ba804307aa3d1c7aa86038abe07ea252c23502ae451c0c580bb01d63d44140873483a7055c66b8cd5231e438477e81d30d6e))) (q (q (ReplayFast.packedGroup 6 0x434c350813f0a7a12548014cf58372342421e84451f7610ac8c84243811a076c0c5818d222608d4121839512d3039c83181651d410e56036809703a2087c87890b5087a1c9486980fd027e1a841c783391f664034900904a8487398c0edc08103b6090c7958edd1eba381c04a83951b0625a401e8cf51cb61c8c7578e9699eb07440c7835b047e00f44b48393012a01b467c8cf505ee03e489f82cb1eda1a643c28339087a3c2c03e83af070e3f8a785c6bd0e16402c0e243959c0e3b740c783931e160e54391816b1d2e056402a90ab01de3e64067907f21b2063c8dc8f7500923e3c1ed90491f253dd6053823503f238a60198132872b381c76e818f0726396c022815f1e56074407c913f0596025403682f71eda431434c8785072a04fc74b81b502d205321cac339071e3e4c80684451f310e4e11e914a86b700f4899424383b6020404682431daa379c0e88239043e1c94880835b1c861c8c74183931aca00f484e43939daa379c0e8835b1c8608e404b816b232d0d6e0c980450725090e1ad83951bfe090c0ae81571ca61c8c7484243807a063c6728ce905ee439c03d86b70d72478c3629095014e090c330875b1c52394c3918e9101fa45b47fb81769c5303e47ea812308c70a64166439583a20e5401e8ef6872b02543788dcd0e46376407e8157197e37bc1ca80431c3a118c2af81fb046a3fa487183e30ad6169a231cdd902ae48c4714439582ae0744036807b0d6e431485687850d32461c877843d06720e54904435b86b6118c0ac8e910e463bb60af8e5288c70d6c6bd84631d2205a44af446386b637fc6bd8463008a43847294c81881a02a2231c0fd06b637fc0c78d7b012a01b44af816b1ca6068c9108f75037232047818e7b239a267c06780ef23723dcc054852108c6487273dc0fd012a485c7b98521088a4872640c1e90482099c4cb435b86b605440ac8c811bb2057c3918dcc9903063c84f914c8dc3033c235c0cd062511a6077902686b70744036835b08d200ec64086e108d532066a08d5b008a1c8c6a6446ba1c21c640d1846b008a37640b4894288d30d6c0e88ef71a8237640b487230e32068c4a1435b83a20d6c01d8c8108d21b860778c690dc1320e71085711c511b86077803b204e1c643708c83047201148718e7b239a391a641cdcd009a1d3c70e4c8181fa350411c818f23f6087a234d0e103a202540368719034611ac022804d1c4e38742909049038e388438283db0f0a11a44cf446b8e3202546e68e790472087c39390f10e1611ac85a46e1846e452c0258dcc86b703f40e8809500da3bdc6408c831a82438438c8eed1b9a03bc1ad8def239a1d3c1ef8e1d1c42128437050e182d6257a77bc18f07253bb63db82b3055e03f40e8809500da1c6489f865d072632047138dcd06b614848fb4393847244ca046cecb011a3c8a0edc0811dee076c7958edd1eba360c4b483931dda3e627f5c03703f93f8e8258f929eef11548254f6d8db61c1409181c51ed70a9c39f876706453bb64b480951dda01ec35b91e31ed63a5c39192191cb53dae04a8eaf81fa3aba776c0eb03a201b401d80431f1e109c05f8235043e438c39290f10ad6440485a901722ea0e2c7c94eaf83a201b403d86b7215a1e1434c91f521dd25a60ae81571cb61c8c74b439392d23a5c39183931cb5348629081c6872700fc04a839299cf0f64825475d8abe1d724b4c0fd012a25a40218f8f19ce1adc9134ce780da42b43c290ef087a11042b592111f2525a60e8806d00f61adc85687850d3243bc21e8441067225a265dc13f208a1a924b4c56b23e51f7e22a8484872701b4902807a83b73bdc04081db1e46339c76a8d7b00da02544b48e5300b21c8c74880fd19763dcc075875507263c0c2f38f7722421f7c0fd80bb0aba067c33b439382ae01b40e691710082430435b86b90d3a10f486290ad067204fc10383930ad647c47b64cbb8e463a4476a8059012a11140ab878521821adc781807b22ea010c1d783d307763dac7bb91a51ed925a63788ed48fbf099413186768eab03ac0d084290179076e3ef80eb243e074477b808105ee076c6548cad1aca1d5472180590e463a0c0ab916d055e3f9411a823b017e109c776804300f61adc8868fe30445076e3ef921f0102076c4b481630e4601640758cbb1fca08d405d80bf0316067c0d084270856348475780430502439a690d2331a42471a7f2c0eb03a201b404b821f21c61c94878856b220242d403d9175087a010c1d7838b090e109c1d58fda99771c8c02c80eb197608d405f84271fca3abc75d922f22113f9602c8723197608d405d818b1fd648cc7f250df808601ea7f5c059046a02ec0c591e4997707440368097043e482c871872521e23aec2b5910121a642d407e918722ea10f41ca83af07563faa4b4c96902a2472a4b4c0eb1976016c8fc8235017602fc21481a705e2437a3efd21f03a201b477b808105ee25a46548cad1aca3bd48708e4300b21c8c7418157197e489476082350fb600cc0ec8135033e416c50987df147d43860e882f702ba43ec35b90ad221a081410f822304760a747f1c2cf1e3b1d4418b496992d2487c04081db2456054491487231fc63c727f8c6b70d7a1e14907870b063e43827f1c0cd019e1cd278ecfe9046a016465f8f1d1d7248c47f887db03f600cc2af81351fc6) (ReplayFast.packedGroup 6 0xa2411a821f06ae1c6477b435780a631a212fc6f904be3a8413b81d11dee0d068c4821e8597025c03682ca84bf1be413b81d100da062c70381db046a06e410f872521a6097c75042cb81ca4294189425f81fa04fc2548fbc844303f40bc41db80e2025c04d911301ca08d421e90b682f706940e8809700da02040bd80ed01d203c46b28d9b1a8236bc164818f0d5a44fc1118221038e001487886c3216a1194054417b834a02040bd8ee71aca076c6f3825f1d060b2c1c98ec120ae05a477042cb8326021c721425f83b6379c6568ca903a2025c03682b104be390c022819323ba03dc37386ed208a1a94362909521e2424436a91c501520494105823f06ae124c29e839106821f5a12fc2b103b6379c12f8ec120ae05ac770425f83a208f4849821e83b7097c15881db00da477437690912115097e7418edd1dc1076e72184671dc105ee0d281d10102076c0c7817b072609fc4bc8f170606415c35d839303a23aa407e913f0596097c75480fd1cd601147b690c5027e12ac7e583df07b63f4c7e38521081a1cd24bcc39303a2442c8b18979010e398c723816920ad25e671a8e8720ae05ac75041db834a07440ed897902f7366c16482230e4e42e40bd4979834a074475781a501023ae44bc8edd1f4525e675c89791d723aa40e88fa300a23bdc10f8235222602fc28081a706560a4a77bc0fd23f53ae60e886e922c603e475c8edd010e398a76ec07102d21fd275cce3508ce3a82757ce170dd2458c07c8dd9010e3732713c0e5036e484a4bccfa308cf01c40b587f484bf05ac7d141db834a074404081db1b3635041648e07031a088c12f8d4d0e4a0b8c8698979074a356c0b38d9083b7074404b806d03b6119c70b87190592014c111872521e2434c85a83a5089e3764710816507be0222233c18b012e444c233823504be400410f82e321e242d451f82c9089e3f2a0edc1d100da3abc0ed8e269d5f062c0e8809700da444c11a821f0e4a43c486990b5088a3f4c1d2818d1d72021c73c4e078316444c05d80590db706346a6446780a2022c23d80bc870f111423941db812e385c16484450d3d06960408ecb1e46076c6ba83871bee063c01e8069012a0e4c77e81a501e23d44233807d0d6e1ae435e87850d8a1c2c0548465038d119e01e8069075e0f4c1e383bb1eaa3d1c7a580630abe0d0c36d837d0d86101405441a58102119c0d246db812a480a0d2c1db1aea0e1c6fb803d1e463b2c0408f3f0592381c1c982210d5a3bf436186b7014e02a403e8235080a0ebc36d8e4f1d5e3d4407881a5038e0c7c28c828901c61212757c05f078e46c47a346db84421b6c07c910b024a072c1ae81f900c63d1a703cecb070e063c6fb4387810203a41c3846784ee455c79a4387870e3c8c7658f3f1c0e3b2c7918f3f070e076c6ba82c9034a0c7c35681c704421adc04080e9012a01f423391651df9119e1d7851900d2073c11190f1216a10f4233848b1ea10e1e04080e91e6a1be404080e903163b2c0c68e4f00b202ec11a81db1aea44b477e8f3500823c8c0e78069012a3cfc164821d0e4a43c488090b500fa0e1c07a80fd1d1a3a5e0b3812e870f0ebc21e8f23209a0ce41c3904b1e9539d60dc83129cb7088435b807b1c0f001400386e884430b248f1910d0442004c1114221859205da0edcecb0102076c79a8df7031e03b479182211e7e1be61938cf4844308841c98e4f1dfa05ac82b4221832203e4164910b02ee072c0e786f91dfa457c02a90c3044133d613b829083b702047658f231e6a076c67a8f3e9b4309dc0dc91c283a7074c0e24d098a4211ca67cc33b072d33d619380ed04ee0a2411a807101361fd4898816b02d23bf40e78e8d00d6393c0c680f904ee01c404a92211ea606e48e19215043d076e16480710fea01440b58e4f01f2063489f81cb039e3bf412d81f88103076c0408f80997f03fc0a74c65806a412a39ac1c701521b14383408183b602047b046f1807a063c873426b88ba47c2121c45d075508ee36f86c6811b4254092408183b63b8411d8151011a07440408239043e457c04b806d03b6063c77b86d706b600ec0248d911f56473c7dd84411f660f6c83f423b83b63b8404681d1010208e410f915f0d961c9c385809700da076c0c78ef7038e1b5c1ad80ad0092146421e840508ca3eac6c88fbb01de0f94242408183b63b840ed8e0f011a076c040823b1b22090c0a8815d02ae398c8ac8ea08487090c3788ea1036a09ac06780eb0e6a3eea135c05903a2025c036916b1f76319405d80bf0316109c7d5804300f61adc35e90ad0f0a1c2c877843d038e09ac28c844f09160f747d94c6583a2025c036823518c925a61e8852122ea1ede88181c68de3090c02c8cbf1e221bc406780cd01d63eec2f68fbf0f6e01ec8ba804307763eac3ae8fb28f6f025c0368ff08de3090c02c86f11fca08d405d80bf0316109c8a390df1f551bc604b806d1f763fa411a80bb0316451c87a807b22ea3ef402183af07763eac7d986a186860e5622e904a84871bc4731423b8dee08ec8088005011a076c040896900a2039c04b806d1b4208d488980bf0316067c0d092211f7a33d473a86d48477076c80889692022076c0468395046a444c0d0819f00a2039c05f824303a203f489f82cb0cba08ec040809700da1edc1598d0724423ef467a877d20e2)) (q (ReplayFast.packedGroup 6 0x9dc0e883270e46356c07e86f9019a03a46a0818f24190d060e8806d02a20abc2218db1060245746ad430183a20b2411187270ec203f415886e9037a0c02091cd4d0db6054c1a081228597076c056808105960e441c542cb82a203b488b815120ae07441ad815120ae03b403887f50e320b2c37c834e8717054482b8e431d82054c7418ee11dba379c0c9839286b71bdc38c8e0f07263c421a7ce1707263c5a165c6e9092603e41c98dcc83b702b40a881db1aea05740ab8e4f22463a32159c34f069a18620edc08103b60d5c79a42af812e0b2434f41db810202b40a890571dfa073c0768ecb1c9e03e40a9818d1e6a3a3437482cb1e7d069684c8206832315ac1d4417b88aa0e9a0bbc4a9027d048e6cd908d1a9902b60d28081015a05ec0918f6105ee3b546728ce904fe05dc0c88dff007a01ec35c86c5031e029c05485c71e15064672987231d2203f41938277012a3394674806d01d244c402c8f03039a01048b891270d6e1ae415982af218a478c34c870f027e12540bc818b017608d40f881f3055214e48f7417786b63b52091c0ad1ec202b40d2817b01023b547b2919f1d2206446ff803d00f61ae4362818f014e02a411a85c70246394c0b380ff0292037c06691830de1048e03d86b9212a1adc8f1827f01f21294091817705f2119c0ed41919eca3b548cf8e9101d206441c583ad1ca6059c4a18951033e0b8c4a782f908ce45947814467839a45c484c8204875b467c748819101f200fc03d86b723c642b40bb84a505f208140e581cd23163c0a1c5c31f094a119c7294191831606341c58e5282f702b476a81a5010235ec0bd8f6104ee03b419382cb06ae11ac1448e911ca637fc11a80fd008a064405383ad0d8511ae1ab8e5301da06341658e9100da014473d808a83b740b4369824482f702b47b280811af606947b08ed506ae394c0bd8dff03220d5c0d189aa82f70d5c72980f901da014476e808b1d220e940c690c5242e1c146908f72815b069404080ad02f6076c23586cb1bcd1c7607882908d9700f403d86b71dc20744886821f046a09dc19390a1241d11ae0ed8ee101d209dc19391311d8209dc8b3918e88cb0f641d341db88ca076a11fc4430f09076e0e881db043e11ac11182f70cba09fc70786f1047e341c805446b83a2076c10f823504460b1c13b832708d60a22232c4650d6e0744886821f046a1af438586cb0e3a0d6c731471d84ee03a402c80bb031642ca376c073036a0392365c4650d6e0744886821f046a03a413b86a5864e0a22232c0e904ee45c48ec832722523c42214c03d00f505ee056817b0102069421484651dcd14f602f91c90fb511966f3803d03a2076c8cf807b0446087c74186b7047a42b4760908b05f23b84873818b032614f472144299dce3b848cf8e8303a210a423286b70d7a42b4886870b21164604111446580f600fc2338e42885303a4655809700da062c8968ec1231e45c411a86b7018202ec8568785004643bc2b584650d4a3bd4215842905261ab619586768d4b10f422091f11ddd05ee05681a5010205ec07480f10d4a385c3568fd28d7701f48a480a88d5b063c4b446a583a20b240ed82228a7b017c07f8e96892737bc8858e4688cb0cb4149438b81fe016474b417b834a02b40e8809700da05ec0ed82230592385c01e807b0d6e1ae435e87850d8a1c2c21e818f0152071c202851908ca12247e941db812e01b439290f12202441485a807b22ea43bc21e8043007a0ebc1c5856b1c3a47f4710417b81020694056817b03b63e8c0ed835b1cd6119e0b3895e871f1d94191435b81f200fc0c6916e83b7074404b806d0592396c111818b0e4a43c48969101220a42d48b8807b22ea43bc21e8043075e0e2c2b58f1923fa3c6a0bdc1d102f63aa41648e5b0446062c392910122e201ec743803d03b505ee0e8827f0e3a0ac468b8d1b02f6385c01e818f00f60d6c11f8f0a82f71c7415880fd071e3c5c0bd9164871f1c7415881d1012e01b402091710d6e431485687850d3204fc877843d06720e3c2b591f11f9505ee18f81d102f63aa41648e5b0446062c392910122e21bc474381dba25a37620bdc31f0e3a0ac47d1832d0656129473586f11c2e05ec11a825b231e3c5a0bdcd1900b202ec05f818b0342439c33b8043085e3f1a056c1a5010205ec0568d6501da09dc0ed829087233b841abc0ed06ad076e1938ee0815b074405680cd01da03a46a0818f03b60d066ad8d910e460e446a682c701f244fa0edc27703a203f489f82c706260c9c6c840ad815a1be46c840ad84ee076c05180ad036a063c04381a300e2074404b806d06821c140e2831f051208d410f884921e2039421e90b4868344341a042cb82d2443c0e9c01f215502b60e8806d015a063c0e981b91d4203f49108fbc84bf431485341d380da0744056818f072601c412f8ea1003a00bc13b81d101fa44fc1638f1103f208d410f87270e16074a12fc27703a2025c03680e5087a42d48788223058e0b2a056c0a304ee025c193835705121c6411a821f0e4e43c48af870b216a1b2c05380ad038e011402484651ce21d3c73c41db83a2097c0ed80870e32373407c913f058e383c1c8c1b504ee0c9c18941db836a01c413b81d1012e01b404d80e5087a076c36b86d50316457c38581c522d2087a12fc1d104be37647078277064e) (q (ReplayFast.packedGroup 6 0x41260308380a057042c0a7502781ce022a4e5c1d120e126c602f8566826f066409b452d88fe14b24b6c3f509e1251e4b689b1128e04744e549b18232047c4c5496d92da26c408d8b06a03701cc038816ca02301d4108802f01c93fc617486769fd318fc3414fe58d2a413a7f1c05320fd3f4e29b854e9f4713fc2964f8d8ce619c40d481a700b202fa485c53f121538f63c987be9c77158c2b080631b6138c62e380a51c5b1f5c3c88414881f43742074e2b85e6173405c826c86eb0db41ba80388187017406148138c42204a6eacf210b5e3cd26a3c87f0ba2220a3e8c7bb0fa124be31e86518d261942495c76f20d60a9a48ec1a500fd245e7b18e1304723e12488c63f0d09242e2ce8560919b18dc29d9002914b0bdc342489f853a0bfc16648778142027427d84f090c300bc85d481b88f614c2407c501086d1bde71e818f1b89086e7e9880f1112086c43086f7113e12d445246f790ba233406a802f21760c9c04d809d0dee068c40d88388def044c7d180d701aa034c012809d10521bdc48b891110ed206e40c8de30592206a466c2ef118f026c04f826d04ce172c7dd48bd8aa221063de874290770a5c154482d813602740d1421b84362182414c2f11f19209608981aa87070e0c330481b813602746ea8de290271d04816421b901e22244098fa31072206410d8882903338ec0c78e3b0136027c0c68dc090270bc406b80d501a6009404d809d1f1a068c37b81131032446c3a3890b0cba186c4094819917a131c45a480f85763f8c40748138b8e1982407c2bb101e204c40d88c7096e2332407c80f1052206408f88249053046c08c88b4901f203c41d811d1081204e409802d057600740968fd3013e027441288e1116a0a74154873d0e92247431c813b10520ada409c81310c120a671682c91c55204e01682bb003a04b406a80c921563f4c06980a1013a20b427888290a1e0c7440984b7125e0bfc718815b1a8d20b627b8829905220b425b892a905312c426488289fc7026c016801d013a04cc0d14e39803a00bc0fc4dd59c720ac471581931ba93f4e069802d029d38e604d809d1c72064c6ee4fcb892a09ba7e3c7d70f7a153a71dc09b013e02746ef81931c753ef613680d501920a42365c4470d953eee00e802f03f9245e2da85bf122d3dd632e87b4915b16d42e088ac859b19741664de3813602747ba8de28fd71d1c3f54fb3891610da7d5c299206d3e8e016801d02693e4e01e807d1f1f45243f34911853a186c32e84c7206e22d2485c911098e242a7c6c09b013a13fc0d44f8181aa03241464e3f8d621f5a3f5c7eb0c89378e71f81931bc53dd60c6818f1b8d3dce02e80be9edb29fc535835f14b50b362dd821b062e1d4416641e383c6079430c4f618cd2198c14f861903ca0b927aec0970dad3d560ea82109ea7376417980bc9e9703342444465868611927a3c44b067e15cc1cf4f3f8ae60e72795c0fd1d5d3c8e04c84490f093c6e28e85211b653c660e681f09e2f03a412780be9e2306c416e81889e1709cc1464f0388aa121a71ac5bd1c691ffe3ff87e08aa714dc2a94efd8812101c6e44ef78502402a3f4c6b10fd13bb60ad8db89dcf16bc1fd4ee184ee0c4a76ed149014d3b2e026908e9d83027c13d80e48dbb0f2c25086dd00f93ae607b80fd1b751b7636e81249d5f01ac8684ea983a2450a750c0630abe07f274bc06300713a460e78237043d3a36227856d07313a1e07180d1042200840454e83835e39ee083814e8e0711643814e6ba1aa0502731c1b105ba09ec1894e5b85ba40aa149c0e9017d0a2e14980cf0515394e28080b90359393e50a8593141d391e19b8da10a6138d629a85509c4f13fc2954e218d2619da09bc101031104c609b801f0261387613d831a9c1f03ac2444e078576194a381c34b074d0e0e381819486f30de401183829bdf1f5c35885ee9bb303ac05f4db1868a0dea6d7c2970e8e0a9a6cdc7a10fe5364617d82d09af716fc3fa45278d2a149a6bac29705fa0ada6b2c7d70f8a16c21a3c6130ac61584031834706f5356e17b82e09a9b13ec0c184ee9a37150c01c4d1984f60c6268bc46f0b7e1042683c5430a8200e2674c2eb0ced33961408246995b047c0ca4cab8f8a1f5a37dc7510df532a618b82990ea20b4a634c29905a525e60eb822c8feb026404987f49093026404b87608feb11bc208476584fe0cca3b0c5370b611d7e13d82dd22291c96036878121d242443be800f040d1c8e04c844b0f091be600f81f88def140483482f101ca026c0d446f189f213ca374c05d01791b6e02f81fc8da71b143bd46cb867e0f0434fc399237601fa297d0c50d8512960c980a6892b18940fe449388160124055446b8816012438a446789fe06b21d6c043076e0e648dd807c87270efc1e58f8c8723014405e438b835e041c0c4435b8b9a10e21abc52f0cce14a21a7c0ed0603015c80d41238642439a056c049081a02aa040c081015a054409183011af605740ab8e5322463a421a0c05902650c067b083571dd90b2e078828c855f010403f4123815a058c09141db88ae145a091c1db03a202b404082cb1aca048c6c88d65068203c415786f91b350abe1a080f103a201b40a882af0602356c07f834f06b635040c791890ebd0d6e07f834f00e610f4078809b1c4d0d3e06f8148868336446d783411b36) (ReplayFast.packedGroup 6 0x3f720add12904561f84039807102b605c474f8827097e20c4329863d0c7620bc2eb883282b708ac1ea83cb2252202c29187e1075e01dc039815b1d6e3f84695815705aa19dc03980771d6e01d47a782d9233e3f4216cc32522ca22ac15f42d581ba032c8e5415b84560f2c89491a51016148c3f0918f075e037406d80cb00ee121c0ad8d1f05aa0e4c38e832b204a0a3216ac07700e63ab40ab8d1f00ea3d1406580dd090e45b41588fc505aa0c7c19281c90cee1c2421591010852386a16ac0771a3e032c06e8487080a036c06c806700520c4c16a8677238a17342158fdb045a386c2258f69007a472216ac07705d60b54448884d1ed208e470d415b81960ebc06e8487080a44a48d2822b1016148c3f080291b4a45bc21284270cee056c16c82f505e62134140886285eb4694013801b02690b66013801b05e204d20adc67701b201dc03a8073004e006c0ad8ff105e20c941958137025a3e1c7948e951c0a3b6c0a882b1007a449a0adc07700e6436474a8e051e12056c01e91710d721b143f380a9046a08f40c5818f1eb60bd416c8eda90171f841d7807707960f447ef8fed23ba14aa3f0c3bf00ee1f847db83d10a4a3ed23f0c6910d2a0afa115d129075e01dc038822b0fc236a41e18d9f112a1a54038807721b217a46c047e180ee01c43fc83af00ea01cc1dc83b31aee35746d184ab112a1a54346869121b236140ac888b110a019c313911d0fc23ff4839844f0642202c73547ff8ffe447244ac5310056006c27e837a9013363c1dc8d92845701dc03980710456363c6aa8171232d08ae1d780dd019608ac24347db9b5a0ecc6d3422ba25246946c3822b10121f6a448c0cb003645aa404c07700e2318c1d98c608fb71f6c1d780db00ee01cc03888091ab2367c0ac83c91b5a22448c09019112a3604195871c912b01dc03880db01b2204415d886305020c8442689071b312246038807701b6032c01485cd08560a341168d3f1b0223d4426480980e601c41d991151aad1f6e013801b005243843ed849510124062115d129234a361c1d784251b4a40641158027003600a43ed880985e604d2115d18f234a44a46c38405082e109c21283af1b4a225440480db019608ac148807700e22272115d1a52252361c21283af1b4a4064013801b04560bb409a422b884e08ac8d283af1b4a10948948d872032009c00d813505e62242455c63b0c9d202629285231fe222ac404852300523f943ed48ab80ee01c480c832b113b36241de8d80912b0ebc6d28425084e105c2029129234a361c2928523231e036403b807500e601c4014916f112a3fc44049019064a0cac09b8d7f1b0235c46a98d831ac612ac223919c90130c7c13f880905de09c2404c22b00e201dc0398067101222744558d6b1aa235b44508447214522ae02390db015522860ac81c8913b01c403b80671a7e350422390888457036c0388029046a08ac47a8d39046e34ea44ac029234a45bc1d78da5084a109c20b91291b0e036c03b807300e2009c00d871d2032225417682eb025a054444e884d114244841208d6b095635423f5c7eb1075227603b807500e601c40338d811ae2354c6c184ab0132111c7358d7f05ae3cac6b14895a34a0ebc6d284252252361c80c80db0e3a00a48b7842700e2009c00d813505e608ac4488db700e2228447a91209123227444a88911156187c32e911b0b6a1d02890c07700e601c469f84ab1a6d23d611c82411acd228647a8281114136de69e8d69047a35e26d2c02b003618941bf4d87875e037406d80cb00ee01c40148dab22420ee41de83b31b6636dc6d2916f23ba14ac33286690d2a1c7447a84871b0e109c140827111414776015801b08460dea8e5c425090d472611c8714a38f036c065828ca38b03740658419090d46e62fa82a8a3630f441ea8feea34b01c403b91a51a9601cc719816d02b6209c411c4b3104542961d790a4a34b0efc80d807100e6350c8cbc1590956209a8c8c77f21d241143be800d027d463e28c9128a31714fc2b15183804e006c2808134a30316b42d5853f0acd432604a90c8a2df157c36d45878e7e0ab22c1c5870c1a160a8b5c19f017542ce2af90b28477064c11d5169832606346f24e6b856239aa8b3c33f07f1459606d80d9064a0c6a8b1c73f054d08ee054823b02494566013801b02a204cc6a2514d802e001c34f50df85da437a8a5c3670ee61ae26a2c07300e23512369c6d30151451e2e58676a27f421c8b84f6b852e3daa483c2eb06250eb619d83ac920b241448384b3124d241625884c5120944ce8f782a6a26338d4420c841054d20ae06e80d90a2d2086410882b124e134c482482b897a130448348219056208425c8826a25321cc43a84b110dd448603b807300e2357c2558daaa22b12ac439510b82b235526a2ce2f1a8a01cc03881531aa938be0ab815d1c5d050e10586eb028543d6013801b0265438600d80290b9217340ff4e5385e6394a86fc4fb0306069a86cc0db01960a4286ac24b0511434627d86769d3f01dc03980711d3e055c6c750c38b9615a285bc53f0b0942ce00d802903f9429606e80cb09153f2e3378fcaa1431a6c103509f85d60b8284ec33b07660e5a849c1cd040d423e23991ff0f31423602880e70111422e21f840720c70fe41b2904f8eea1e22826c27904a20a32802c2ed2009))))) (q (q (q (ReplayFast.packedGroup 6 0x32a279fc5371ac93ca62de8c429e47131c58bc4b1162d3c6e32c865b164d3c662de85b516413c0e2c69130824f0134093480d889a2032778c66b1f953bbe19e908a9dd7024c3be4edb80da1df22a9c5b70aa51f8602387e085b30efc16c4ec980823c6275fc44f1e7d3ace0788f02894b01142524ea982d60af274fc44720611ff601e87fc91f713ec47d4d4b887e352a482c04512093a5607691d49c6b163471a4e8585fa1f52740c0eb1ea51fde07687f69b030ba482c48ab8d1622aa655c051204d1d5602c875498d31a2c837472984f21ca2498c42104ae1e463c880bf0042008c11680e30805248e33886650d061a2430782dd09dd244e2b98d8091f7060c27848a98ce619c444dc183109313bc30b82e48feb025404b8c688f23033c068822d006e100a0cac195023e248a123c855048e2202166c1ed0491091e2d982cd048e1884332889b1092174c2e8887d11523fa447d865b0fae1e443fa850f126123ee3328fe90cb616cc2e587d70f221fd428788a691cf166c32748a9915e172c49f489b8b66196c3108caa848f196c31080990126025c7ff82470bd21cbe3eb879108210b3631086650b66026404980970e5e172c2e489151136196c65585d30ba216c448c887d0bfe18fc34282cd10db3ffc12342cd85ee0a0447882cd1d011cbe39786210cca16cc049809712261734454893d0cb621b4123828111f632ac32d80950132025c2e985d10b6224fc43e85ff062e18fc3a8868505a60c2c473486d8cb63ffa397c72f109e1734436472f8b66025c04981ed04921cbc83587330c420a9c2fd86609d03237418589189c5f0c2c3424e1b84ea0852093c4a1024d36de019801f03f936b60ea82129b4b18542c24d89a13601f26c3c33b073536160a68cbf02e5030607580c09b0708dc3794d81a29a42826bfc1d1041535c602f81349adb3efc2d78f628aa70d8c2a94d6b8b6a16fc2de8bf69ac717045694d559c5e442a2cac5951aa931062ca85910b2e31026accd5917d217445f54d598bae174c5f247f99ab21fe26afc0ed05211f366ac87cd1b6935661df91b09aaf29846aac59715412f9e1b1836114b12f8e2c685950b262f9a5f0cbe30b1e2f825dbc03d176d0e4607383909aa7014c07f8165025d35462a380389a970cf420383f89a930c7418d82e905c934de07783e9011112360ee848c976f3b7403d4ba9809e0f142a68366932f265c4d381ed1331249e4938ba5096a2eda493c4b109762ea248dc70f0e2d205625b84bd0986303a406c09500de129c354909c8e63015c1f380888847023c83f80d10046412a1c9c5c30a9d0b5616a891f0976246a16ac4c7096a249a0adc2972005032e2b9820680cf1cc4033815b077e01cc03883af07720ecc1de8d5d1aae358416a80cb084634dc6a990a5101a0e4c6af480d80e601c462a8113203205b4859815f03263544406824105e620526a0c501035934fe363871103e52256022889499ab073483849078b7a155247ad091040d208e0fc85668e63445403340cb81ba032c398442385aa369406e80db01961c74243848b051a108c7f24821882e121a192c4af027d0b5e20b837a85130f3468f426382da204212ac5bd0cc1062617681a680cf019c0c4832502b600fc03b807304aa3ad48c7883284ab0c940ad815d007e11c4410418980ce0c940ad815d019601dc00d818b0326063412a8e231de202ec11a802701b20624163807300ee3ad403a8f4d21f6467c35b8fcd221a3c447548f6e84ab0f441924067875e0374065848b064a056c0ae803f00ce335438440678a320c940ad815d01b603640658077004e071c0e4818b03260c7c03391690312095417582d71c2a0c841448e0484ab01dc0ad832500ce064c0ae8113075e095416a83cb1c35095603980771bae31fc038901904aa3892033c18b02ba01dc0388113019601cc00d80bd084e106c21580670796347c75690191fbe09560b684a9104d019e065818b003602ec0c6815d007e036403b807500e6019c013825504c60bac0c48eef1d7e3b4c7758ec91d020cf48b880f711ea1ae2192c15b10460c92482c193015123d604b81d10d390c96038807700e635640aa81130649227636f86f4912b064c39a4891881602a2411c15b00e201dc0398d5902a6044c0b688228477011411d483382ae20863db807a8fc3090405546ad8a7e1582294c32d0d59148e0e6820484571d1c156415b8a460ebc015801b02b613f427f837b004e006c09a807700e208ac6a583cb1cdd08ae1df83b31a91056e1d7807300e2056c0b6882082b7148c1d7815b01ba032c8c1848482b7056c28183570a5208ac1d7807700e624141e88eb50952246a294c50306ae0ebc48284a71235148e0ad87e10a4620cc28184a70a521474493483380ee01c428180731b52356428d84a90a52249a291c07700e60efc1e885231d691f863f083bf02b61f841d780dd019601dc0398067005220cc71983cb07aa3ab475b916f090e3a1420b804102c63acc03d8f230d6d20ce291815a8ed319143b482a8905f1e1475786b7000a01ea3f0c7e102b5202e1de83c91b3d1f8603b807300e20e4c6ac8523895221ca1c9c4a710e50c960b6882685eb0efc1e88fb485b30f2c1ea8fe08457140c03b807300e23c6c6ac84a9124d056e11583bf225208ac3f083af00ee056c1e583d1112a) (ReplayFast.packedGroup 6 0xffc2184fb38b9248cc47d4bdd8136028406480d71f652f5e04e8025190d2f465ee8bd7214a2f42818c07102e13fd65fe82de845300a40f3822901c92f767fa922f17b93fd66008c0f097e2f327ebc09d005e492a5eecbdd096630925e8cc0709722f42411c037004615044114f61861631a2717c45b24512bce316862b15e5358e22d85169ab7174c58f4c8785c20b8c04f8bfc98530bb45fe80390302492a613c51d0a423f5a5fec29f054200e25f2c62d0c562cf25d6c2e10c22276a5d3c621206d2d2632d8ef695b70a045754acb88722b26075848a93c3184434249db8d1e38ba4eac62b0c5a2d8233fc18305da1074200867f0d023d84818906c93830d1420149bd8c4a0a7c2a18618935b26b42dc85bb159526b657585c717f524862cd8654904b16d456447a18ac248c42b4472f81be06e4836472d8b9245a220ec6250b924012207d03503f10aae83380e4849318843b787d720d61b3c155824901462092147c4130551030e56d8501051e030c20782ed0306069c08984b1184d104e08981a68823185c6ad867c881f2b4c60d8c1303da13ec44d87910a02248456982ed0306226c1ff84ef180a086430b82e105ee19f483388031d821cb41848ff5174d0a3e0618ae715c230f4619865903da4952061c62107ea27541a9834524be030c844841108262b242018be501c60344229828f245210744d689c3137a0a042378cff081d10762638c28882742241a9837117ca2eb43108413023e47fc08f883b098a2d22209c4c5138110461a98621181a2b844ed85c1023e47fc93040c3a4be27541a283530c420fd420e8ac90186100c22984130e5e27842088aed17fa11bc643441395c230f44ed8bf30cb2104a20ed25f13aa0d4c2e4841d06e21e848128d6297d713145f54d63939a2f3c2688c190382485a3d0c621181a2b8461e89db0b8219643d04bad8b8213145604adb89f61e4444d49d5a4be27548448adb17ca26ac0e084b1175930a60e08bc297cb27340e08ba695b730348b592291875275692f862107ea498c5f2872f21c21046564862107ea19643b787f320d61e4c208811f096227540528ada93ab20ec5a8441189622752052c46f014a1042397cac915a6306c5f789cd0cb211bc052872e97cb498c5f28d630b8212c456d4be5a4c643ec9318be524ca172491586ad0962175c61452658b92306c60c86ad2165485e90b8ba6a4c7497c6068c3d13b6188457085c10cb21dbc835811f24c320ec5b7525f89f6226c3c885c924652f963108be5098e306a5f2c5c91fbe163c5f284c722d2305292ec2ed16de496e92281a693c3270c4f08659081d321e20780a5190d2f962c585970b1e158429f8be4a4b30bdc7b58b6e959316fc2e08ac8a4531a2c9144ae78b8216f457351638f721f8c2ff9162908317d4420525780b202ea92acdaf16dd1abe17b86aea4a717ec154525183da27ca927c1ed13f5493632d876ea4970b94170827b0459492617b82e2a48f0f3c1e483bd1fb94916089883aa487089c1375241897630126d7c6211b5d48fe17e900a8d5f1abc322523d85fa3daa91dc1ed13d148e681c8fd2a3f3018c1bf492383da47e2454c6050c0e15fa355c923115118de14b86370d552ad62db85bb1569346e2b4856306ee346a91bd1b1181148d625d8b02a4670bb427c818309de184c30b905b0ace107c0d452318c2a416a917c4b509962f4a915cc2d18752c662ee8b18a45318ec3415227896a2d8a912c1ed243f0a5c153489b89f60bb444d422b8456198290bc2e91c41485625a84c7183d2b1e2db8ac68f231e441769213830606a26d7cdaf0cc12fde5fb85c50b862b225fbcae70b8e2fda563c5bb0b722b1a209c0a50fe61e4c20949c78976271a902c2972409483e13f8268a41b12d458847a1823e1fcc8ff82a90f42482e30084a2a41303ac05e520583d20a9a6c0c6111b0148062298402a3ff1d143a387a10cc217e42514f459e8a128a8fdc34b08b2100a4e9c4b513a547e632d85370b6e40e42a851f78c7a16228fac0e1063547ce1778e20a3df09cc11951e584f647760d88318a3ab03bc04551cb806a008c09951c989221f1a8e2c297055511f623e80e4a373188c3488676a36312ec60147618b6e1d828d2c68f0d05467632e8fab8c423eaa8cbc4a30f421efa8c7c1e503ae158a8c1c4b509962f528c0c4c722d712d4611516986e2242a844c30b21113f7e32c8fdea2cb12d44ea51318ba62c3a893c7b50ede1f8c83591b90c89436e2cd853f21b544863d084a2a23b14d42c685bd1f8d1ab62cd86aca22b366c25150fb983643862588c2ea1b718f42bf50d98bae2efa859c5d71829260e2648982a14b12ec2688bca8ff32bec2598b108f9b1fe43e650a19ffa3a12845c02303f936166c28170a1131a3c3444e218c463882837c5890b02167c825505988e22faa818c0db0071409626284b117a90dce1b9843a984f18846138c2f16ca16f432c9024964f2c9c33e8b14a04f0ddc0fb856685a717fc16950258ede3ffe835883a9fbf1ed43f1911c985b12c46164d658cb635927edc27305213f2e30e8f3e9f0f2f3c7b7c4b918092e7e26284b1173d2bee26284b115f53da60ee827904653d8e1ee85890b493d4e080813497af131426384b117ad260e26284b113053d3e25d89869e7f196c2db8f3e9e8b18041544ca98cba)) (q (ReplayFast.packedGroup 6 0x13c483783f50186359429d8a9c8ed70bb40c184210de2185c3b58aec8fa3196c91c476b83060bb421086f10c2e0b9410c8fd70822188427d872f09e20fd479f80c2882310840c48f1b0ed62c845838ab50c3e1ed440181891646060c1768b1308221bc20d5c12b016a06aa3b5c42103120bb427d8f190c3a3c6c0c186f10c1e184c30b849705ca2bb410c848d01c206a483780a30ed6280c3e884b115651f46140886c8ed72c3c58585dd16111bc60c182ed0de235341ff90670a2d1ac61408ffb0d620c8a28ac7d10bdd0b6e16d8c688623060c3458623062110860c1868b0c461dac188d0050a020bb415586170de210840d442ab8a0214541768fd724960b94170802904f60c4415545158a2a0ffc278447d804238a223ac47508f920ae0f6892a8ff30a9c2c588bc8ed7188c33fc68b03120bb42e790d086ef0a5c781436d958e2fda1a3c2b323e10d060d38341035106260c48347160a0d1c0c4836d161644c458184b9130e2be2147c28f179612f44c04347830606241a3836d163622ec3b5867f163e0ddc2cd8b188ed7261c3fc8afc86530ca45e984b713090d1e0c4834709622c521a3c1830312196c1b6876b083a1a2c349912906ee162c2cd85a1068d1dae1b681890cfe261c57d467f85da060c27d922f20ce20ac917836d09f60bb471081830cfd1ac6358876a93b7162c45549878b4222aa411c2f718d119461408a4889a742543bd4347898a187c5588af50b7638fc5614329896613344c7428f8972134c4c3418985da0a3c19483470d2610740c184fb245e19449258189004200cc41181328ca313ec0c182ed0c2e184415084f30ca2116c15d8403004604cc0d348238576403a1a3c36d0652276c2d0859b1ec20d1c2e985d115510d1e81b84c51ab10ca61b683291156276c1b685a1068e2e7c5ce84b917450d1e4ed836d06521a2c20e85a10b36162c41286211046196c3da87cf068e278423784c509623fe455f49e1904a1ed43e7846f0bde0a044f74823a04a3e1a1a3c9ed1ff611c42e88bc886530bb419484fb030648bc833912906ee2bb430b84f30142208c1a349b186ea1582415caed0c2e358c279432986da0ca441289e10cb6166c2d0858b13b618843da87cf0ba6295c56189fc86530db42d082ed0b9214045ee81831f6626c4833882b16920ca42b3836f17fa2bb25a4c501016a06a2576c2e51c3a0b82561cffb08e235624f0c36d0516166c2d0858b13b618845618825090648bc28189e10cb241645e28aed050233fa561c36d0b3616844ed8621206e3ecc2818b49158617044fc4b498cb22faa561c59b0b42162c4f0c7b50f9e200c4f08b751d0a43624f0caed20b23fec5e249db86da276c7b0836d13b622ac345841d158a18842c585a10b362a5c53789370cb637bc23685d117b1276e4d68a9a93ab183c27949ad8ba62a5a1a3c9b11b020d1a49dc5d118711e862eb8c3686ef14042e482ed0f420dc41bb8bdd185124de4f9828114990db6147836d161a3c8c58e436d851e0db448fc4c72469208e176867fa0ce3e34209c0d10a2d0db68b4828f83060bb4147869706da104c33f8c2d0ba612c4618467f9832174c60e44139876174c61f436d851e19fc20982ed03061a5c41284fb098e18841b6865b0ede41ac2e9925b16bd0db660d8b5b0cb20db2209c2ed03060a3c209869786162eb2209c2ed09f6060c33f8825082618844d886970cb61ed43b787e320d6174c5b9893712760a5c3168ac30c8a0a9c265829f0542162c0f48bdf06ea159234bc621187a19643b7906b24b9104e0c1828f181a276c2e98c10851f19fc1768183051e26b434b84fb0826208c32d84b106da2d9a411c67f05da060c147869709f630b4209c9ad1832104c5ae46af863641b2355c6590cb6313234bc28f0cfe26b4310818309f60bb461d865b0ede41ac92d8b708d03116c201428f8cfe0a3c2638825030613ec17684bb180a104c5aa428f8cfe0bb427d882503060a3c25a8c2316c2104e32d836d852e104a147c2ed03061a5c27d89d517a2247c5678ba518022d5c1408297102a2624355836d0cca0a3c4f082e0851f060c27d82ed05ee0c8c3b3873f051d0db617686250cee069c340812b190e0db441146ab830613ec17684ef0c2e1aac5f982e10b161aba34bc2ed09f619fc312922f0a061a5c33b923124660bdc26388250c42200456b8c1b16922eaa919c2ed0306419c171809f20f241b2918c2ed03061884562923112762ee461e8ae50cb60a0480582f720da033c7c65231958a060c27d82ed0cb2200417b82e1052a104e2098ba6a45f060c27d925f09e1485e32d87b49c77140c47d43479c760d1c2795169a41a2c126c0cbf30f420a7c150837493b736044ed50fb852e2e9a870c1e90ac9429629f856495870bb4310876f0fca19145d3858b022642945f945c79586171c2dc8ad295872fbc2dd8ac2a14b19c40d3505b804200dc1bd4bf39362416c2b14ac597e616e42dd8ac497e72fcc2e38ae098530bb44d885c90ac2158c1b7905d185140de8598c1a936318542a1924a8cff107428085c905da060c7d990370d020b8417186170c2a0a8404f84f30cfe02d41bb89b1035540de17681831f66419c28085c90a2e035c06e83ff08ba40dc378836f06e20ddc30786130c2e126401c82e5091a463c2c485aaa0cf034c397503788ae) (ReplayFast.packedGroup 6 0x17348134af98b6e3f4a57bc6911c4d2bd61ee8eb2957b172c55e4ab38cb22aca0adc62102b52bbe036913e919b196c4664aed80da39aa575c06b2199239e0359190886b18f44734433886a19c42194ae78ae641ec0654ae5878e010c03e471b8e361af4571c07b000e081a570c05520ed2b7e143828501c92b6e030837a861b0c3c18680e4959b026c05084388223183c3088110958f0bb406980d506362f5a561c0e7017d2afe85486b892e30bec4b8431983720c6255ec54303ea158a46ac8d5178d060601c8181190d2ad65048a0506ba281a559c65d0cb62e624c0c0a113010b860dc82e09563076c2784a4384e608ba4f6c0630ac127860248c80931f075c1184983835e041c0a446f980661be24c0c345007113462688b8909962e2a268c4c709a125ee09f800d0f0925b607b813e92d316bc10f496784fa08424b2c45d074d24ee3198d74926712bc79548d597360be45bd47d98fb22352495ca2f14860be452b486990d245e450d44d189a22e1a493c05d236d248e0db817090d30bf417f8a3080cf019c434482f80da20ba47dc16312d123565c282ff1689234e17d90730ea60b4245ecafb160612e457c480f8172203a436c6211951212617d82fd1661210617c897a851f260c147482b85460d22400c06102651fe65be82ff16751f6617e82fb16711f2627f91b88f8f040c08286188f7314041ad479199f637ba3b5ca0b096a28223b0ca49096a292a399ca23096a2882015c01b005601c403b838107d91bc624b84028d5f11741f844d7857e05ba25fc4bf157e135c4b344bf897e130c4b246aba3062f3c25f8c048d2f0d843e8467f84822eda2a9c0cf019a0c6a2a2c2770635123e32c865b183512360f689ee88431e1c3cb43118c7a1a44184c59f0c9d0926348881a835713fc298418988fe11dc07240c38356062412480c3061230d2124c1890356092490a91b0835710840d542a19082154214ac5451aa106ae0d5824914fa12d454441ab84920a5431386590356187417681830ed60b84172848f054212ec26382ab16aa30140f6853706210a860c181890822086417b84fb05410aae25d84c715990a8633c86590c3a1ed43eb880110061f142818b2712da1d8214ac249098e06ac54342498356030c0c48249188a174c6214249818606ac35582ab04922b8c58e81ed1b5e2dc2124c0c30356092457785d315d509260d58249052a030c155861d0d560a8441580c30ba62c92150c2950c3a1aac4158b2884930a8406181ab0556187435582ed030613ec17082e505ee08642468553164a2de40f682488aa70bb40c182e504320b8417b84fb0556187458b87b510da3cfc40185f507ea38ec839448d965226045bd44218356185c3b542ab8b8a16dc575424989f6060c319829705da092435a82190a062122150c0c303561aac5868ad503da10846d78b5c835706ac0c482ab05420c2660484b5183d0aae15081890356131c53f42a1835606240618aa0848b44e423941ab85da06ac0c18696835706ac061824505420aac8b5865b0b6e18743b784b520d62b649128b60855706ac0618245241a0a860618a98848b30346078acf160a3004210867e835706242088309098e123418480c305da060c79181ab16f22bac56d829703da3dac12282a68357030c1848f230c3a196c29b876f20d61eec0d581ed15ba24ac55e41ab8186060c27d83090aa6487c5a988d511a60aac1508617035613ca246c309098e0c2430e80c3175e2f0c57b84910cb616dc29b876f0f8e2d12210c5c50b6e2b4a184c0c306121234210467f83da14dc2c9862b0f71123630e84bb16063014566859312450a860c184fb05560a8445e42ab83060aaa210c2ed15aa2c342e281ed03060a045ae8f6b243e091617b874305c61b3c10c82448613249c5d142db899e12d44c742cd8ff222aa061c2cd0186062454942cd85b60b343498623031213ec2e78ff0859b030c1668c0d059a030c16d8b6f05da060c34b8c3d0c6619648348b1b052e24cc30e8c230de21244309861705c20b9417b8309091a3b041ff88fb0a0611743ea91f710061f6461b42db85b6188c33f879085b7030c1668183176a2b8458d81ed05da0a0416d86f10c2e496417042db81860b3457082ed0502060c58d81ed05562dbc16d92491ed50c4614b9132860f02d46a041ab89f6060c176840103562ff2166c4fb0306030c311818905da0b3434986971fe21dac2e786130c2e41a47eb82e105ca492c1848307091a00a407283ff11f611748fb8310859b060c17684210ed6185c7eb82e105ca09ec16686ae8e5f1eec71a43118ba624ea166c18305da1dac30b82e5091a08647eb84fb0622125c309860f018616dc070872f20de06a427880a307ea1d843e48733059a2b942ee8ade8623030c6ad85b70c3a030c18888ab160a2bfc2c583630fa126160f689fc930307b414b82488f8f0a5c31c87c692570a5c31c91c8917b0bb41a040c381861a4c210876b0c1e126470382ed030613ec1a047d98a6a1f6245dd0b50f0e352a436c1ed0491030e21080c30f23060c176876b0c2e0b943c8906715d91e4627d81830f2213c23b5c4fb03060bb46a684f320ce358a061c189018610462da8ae68187104421086f10ed60bb40c1861715da060c17686f10c2e0b9424682191fae183c24b86130c4213ec0c480e10e5e))) (q (q (ReplayFast.packedGroup 6 0x25fe5a18b9505f22dda4bac2fd05f62cd246acb4305fa0bec59b4841838621044bf41c3838625d23ecc7d911a92e0659f82ff1701378e77e8e729b4b369473c840b1b9d369620684071b9935a621e91f09a9318948e84141895605026a3cd2b0ae6337269ec4ab0aa934ee02c8134976301743128bb08f2f1e5c3c383fa97bb018409a4bb1868a39aa5d5c6250042474a5c8c623058a32425c7c5550c462e3c53e84b515312e3e31184b109762a12599ca7f154225ce25a8a8a92e315bc2b68cd292871144860492f883647ea475c05d1c39239675788e711c300541cb41c392e225ca0dec1bd11c106fe17d82fd166506f60de81c3037e26720deca4d037a2692470c95912a207044a148b996be2e3c17c8baa916b2e445b482f9176122b6501923b149d223e076888980ae022a43fc0ed011d219e010803706fd206603091548e33047c9058ba6804b026c016801d013a1c64089813509f606a417682f3115a219c01288191f56238425a88e49033206445a48678cba196c47548398b26485240cc4b511711c66441809b013a068c41c87190b5e2062430c5b510bb047c5d347198142026c04e871910ba064c6f3485d8142026c04e87191c85031e27f80c6804b222401280d7006247c431e885d01ae034c050809d0b1622ac32785170cce13c242ec02501ae00c4444904b062247c242bc5cd200d20b601891f08bbb170477b421b82ae3a72012c88904360354069886710ba177441c802513b60c6c44782fd1bc51776416802582262174433802501a6035c06480d510c2162c42b829705521cf44558749111e41842b7858310fd086e2c585dd043624bc6a345dd804a034c06b80c901aa162c430809f013a359c1858d491b4a220c44785dd10fd2b362e48bdd06e22b3269ccd3b1ad234e411b8d3c9ad308e411e8d689b4b18446d24f619b7a15346e44f3f831e071a6bcd0e90731359e04f809d1acd0b8e04f809d05d60b8a6b3c2e905c534ee69d8d67048235e268dc5c91a350a8e01b803505453cae2e485609c7b196c2dc87b4830f0bac0c382271fe9061e01c8187190d0ffe2e6828515be06241ff902e95f30d8c57c4de198e237846984e0f823e266a6f0c3bb1a5535968d485809783073410545558aaa282a588c0631fd60dfa2aacde102262c440b685551d062f022ffd2511525155653d811f134510562e184151c7a1552153c5ff054d2c466f081511c1e19b43318a7b09422c446888d2702d21d3c65285311a622bfc29090d30e1235946904b119bc229ec25081510cda198c78d83e707d2340c691853102d214846508aff16223c8e869811f0e12348278dc6250c4616b278cc62500aa07f40eb81fb0cde19ac655830304d91e8e3bc87a2854316f41504d51a3762c622e2c5c51aa13ace36289048ee31de43b84e6b883e0e0271fc4270dd138ee1eb83dd1a4d1b4e58c84090da538a629a8fc68fa316dc3e84e1d8c4a466a4d9c9cf023a26ca707c6250c462a3c703c5931515264626789909bc3188c4ab8a7b099e2a3a6c0c4a114f535d63368663090214c2589c04d16253596588811f1801358e17c8ff70646086490745378cb614dc0ad4d5b85f219748054d5183da0a826a0c22720a134fe2e585629a1314542aa42e183660b82654c0690da9320619090f6988b19c433981a8987f00dc017802900420bb47fa4c3d83aa1b6a61dc6710cea09b261bc33d07f6413c1b34ac380a22b0a607c05b1bb10d66120801700121c5c362870f0fc207cc2de853906b23f1a5e0c66f0cda069a5c1c193181d2d0e5e08b8305fe2d0a489c44f122530c62558afe985b010c19e840b229601fa614c4550755307e2c987d0983b3ddc60dc023011530666e48dbf1b96304622781cd06760ecc5734c0f831a3782604c1b7080600d40a74bf397e62a842c68aa697ef2a849278a148fd31fa42f74bf38b26163c54e4beb80aa103a5ecc047048234fc3f0486190c203925ebc04100f92f2e0b1910a979300f40534bc781fa04fa5e2d0350db52f0e0a88148976f0bc40d44bb582ae07125d7c3d7226d2eb619f844707312e9601e807c968f18b43158b46938303340708486859f114c4e0429d853a0b3a5d1c1b702992e7e04b80951bbd2e766e18dbd22563702415c037006a20aa5ccd1b302792e2e79982b11f412e263bb86cc970f01540fe81f9170b172c2b04b7d8d2214c25bdc53f0b36158a5bcc1dd04f242ea5bac0ff21f12dc68408055019e42aa5b7c0ed225d2d9e029813296c311641a591f096bb03c45abc3df01152d4e39283991693004400b90708d030ee468442b980d601b415c461389ee143c27742a18c2617cc1504613a2c619120ffc06323a607fa1a8c61309de13cc1a886808f5b14240bc90a90f592d1630d8fde9677106c7074b398d22193a531ca630ba22992598c5b50b7e29d2594c5cd05152c9e034918c964b41f41094851813e026c1338850957f00fc07c818d02f22afc03e4b23a3e200dc1094b21895225b258fc44d21392c7622084ab21392c6e04f827901c92c66223833f072d2c5e1eb86a0962b0f2c20586ba8e43147439046dd807e1b72589c33b07662c2e25083649613113c0e68ae6960f047c41d4b0580e640c20e2c1c5220601f2581d03907251fa63f4864495ff054c4b647b981721ee2124c4fd04912bf634a8fa295f7) (ReplayFast.packedGroup 6 0x37242b8833b16a60824226871f1ba21e0c0db91310735034e38d8d35019a022c011801f239a05dc6e9874f1ec2372406c80d31382346c1e48a6082ef1c6c69a83e9019a05dc1d2c151011d05de0ba8dbf074a3744228891d012a00346dd81af036236e46e3817705621baa1d2c3a5036e36e21d2c1b31b7606e46e381751b7e0ac41d286eb8dd605d46df871b1a6a085c2918dbc923b1c6c69a83e902ea36fc03686d5208a28dc6dc891d1ba206e40d98dc7074a36ea51bc0cd172924ce0b4808e923b05d46df81771d7206c46e384a915d91c6e0ba8dbf00da24746e9871b1b8e06d40d881b922aa36e46dd8eb91ba2025451b89331b96114489b8dc9008642fa499c71b1b8e06c46dd8095037237440da8db922aa11344994a37875e0f8c1ee8dc91b96010c6c483248e37037c8b48db9035e06dc6dd8dd1012a058c38d8dc322f245f43828a36a2fb05d46df806d22f711443c25179863e1c7238dc16322d236e40db8dd106421c6c51bc51d03911c6e0b191691b7206bc6dd8095036e37440ba8dbf00da1c1438587850e3611342b58a371b9545a60ab9168a2d712a46e8516982ea360e8cf8dbe8597092c165491d9b0605d46df891d1b9615c48b1c3c116a524760b1891ca2ab06d4776491d923a373404c8d831db705d46df83d522ea440476d491d82ea36fc6c186d1075e24728a5c16302ea36fc03690bf012a36ec0d781b1227d3bde0f182329b070384066914b1ba211246e68d83075e0f3477b4d83a29637442268dcb1b061adc836514b82ea36fc0db81b9227f39ac6e3420982ea36fc2b8844d041237440db81b91b7244ce1588dc69b0742b48f190c502ea36fc6c1856b21de081c1048dc10396004c8998db90562371c0dc8dd10952461a899c0df035e36ec885c2331fd70b1c0be4d8382ea36fc6c18dc7146e37440db8e6a9b0706e46e88a37889220365b08dcc83c306d40d881b91b723ae41928dd082eb05d40f08d3482eb05d406f910b101a05d40d78dbb036a371c06680df00f61adc35f910d0e7642ec5bc81cb03aa37046de8d83043a46246e1480d81be01047f5417583c236e469a816302e907865bc80df2176077c0668021215603840f08dcb101a36e40a88174901b37040da81af036e371c6dd82e71ba20b242538a368f5f2e0c85547318dde1e0c1ce46a5819a037c0a881631a6a42ac01086a5217636fa352c1631a6a05646dc81af1b7602540a880cd215601546de81cd20e2058c69a8151019a42ac0ac8db9035e36ec3528dd3004603842b5857123e2372a286c4a7163e14343d7877e8d4b058c69a81510e62372404783e1101a372a2a3c4af073905d606680df21762de410a81d51b8236f404b81750d4a151c69a417596f2370404b80df217607546de8021042a03840668175011607841d78dcb089e12ac47241759a6a05d48608dd3089e15e46e54175a1aa34d40ba8dbb03663744228911f1b7a4304818cb79012e37020ddc24b051905d669a809502ea372c2b6844f22f905d609c8175037602540708d3518ea45ec01b81d51b7a47c42be90c120fa112c2728dcc928701dc012871381ca09dc86a46a58372250c6e8454783ba075413e8547005e0084855808b2266372c2bc83a307b6374c37685651ec205bc38986a5206144ce010808b075e42ac019856b089e44cc1ce913f225636e289fc15111cd44ce019912b226312ac6dc512b836a053a885c151217600cc0a550f9867e0e62809c3df1836404a87bc5e51b9d43562f38dc29ebb15ac0a18dcf04f2370404b82751b8601ac07180cf1eba41643c287b121d21c1486a85e10bce16bc6e98dcd0af2372c1ce839f075e0cec77bcef7090d435607180df0cf219ec6e885170a320c84450414384ea3a52007c06b0562003c3be90fd220a004c105400f801a003c0a150cd84ce08dc4f5509d8bca374a84cc1cf040d41ee84c807ea0ef37345b08dca92eb12bc4ba506d82c645d2834c4451b9d413e0778dcf01da370c1f0904e92f71e643ca90d312f5419e03880ed01c9416604b877ca0a30d2c8064e9786923a5a827c5ed1ba540e674a834f1dfa01bc21f80990d0240de3c28794a04f129c6e84e958bd2370a5aec3271b8925d60a78db88e2700840ee81d504ce03b48558dc116ba373c6e281691b721484035871302a20c7c0e48705012e480a389c1dd03aa2dbc13341e1805e07546de902703ba008404583e11ba607841ed85651ec240c48d48dc9009e42ac0a883df03963a5411a81f30e261c2c6e781df03ba148454981c906ae144c0d981b9154641444ba8dc69d2b07540ee80211b7a409c04583e11ba607841ed85651ec23a54818cdc11b7a370c133823713e9409e0f081dd1b8207a406880ed1b86099c11b900b07c20f6c6e985651ec227d2805c0372095401e82580d101153fe62f48dce9fe317b46e14feba10236f27efc33f067a372c6e48fd787b622227e9c0d104f643524e5c09713953ece6e08e631b753e8e10b8f8d8bce374a7c3c573089e43a48828399002e032a7b5c3bb12250b3e20b82ce9def105c6e4491d8ade46ac001800f12393a763688dcc9cd736e4776919e9c8706d470ec14d1b8a379e0b483bf1a692e560478b8382d237125bbc0250bca179c6e78dc304ee1fba5a1c5730676113c1cf40af85e602bc0d646f797061bda59bc2fb1469)) (q (ReplayFast.packedGroup 6 0x9ec27ac9cb1b81082e09e80330af240cc1054143821a042c6dc80330aea371c1588dbf09ea42ec1ef81431b9d15d627a813d004e00b400783a307c2413c3898dd289eb00d400f9006863b0c7469a8035201a41a218ec10b1b72055c27a843d006a0c7227ad069006a10f407a810b1b721adc862813f209604341ee8dd30952374427a90d48ae3371c7608dc089eb042c6dc8027005a003c27a413d806a04f48f844f59b4203c46e391a9056236fa09ec10b1b7203d421e84591b9a026409e8eaf02b236e209ec10b1b7211748b5410d821636e407a810d087a117422c8dd11b9a026425490fc821b00d4825810b075e04f482286bd021a34d4776917484670f741eb8eed1ba644246e4410d87be373c2f48dc3088a043209ec10b1b7203d4087c159027904360858db900d600d4086827504e636fc6e0809704661df2086c10b1b7203d401a802d001e31d43f790671b9e34d40ab813d15d6411404a80030d7a36ec03e810d021e0ebc1e990411ba508ce88292071afd08b6007814c821708b40858dc304e609d46e08dbf04661c5c27a856b21dd13d61198717045a042c6e182751b7e09cc6e081d109ea032c6e544f5845a038c01a91f08467041c6dd822d0216370c13b8dc704e6370416480f5215205f2085c22d01c6042c084803518ea08cc6df84f51b9615f48f844f5846636fc27a8d35089e37140838dbb045a09f46e382791b820b2408482e7012a00cc109856b123a1a8c6f3894e89eb08b4067801f0f5d11d62b98cd51b7a17a47d18dce863b45d41d7904a846700d41198445089e373c6e58aed1f1908ce101822d01c6042c0848035003e31d41198d350bce17a46e98dcf042e0fa469b8dbd208215c2119c06d020e36ec04a877d045a038c01a800f0466372c70e8f86846747c4825856b075e46aa116c2331b9a11d40838dbb045a083c6df806d012a03d401986d52172272c8858dc0845b08b46e582331b9a15ac5b0422d845a371c1078dbf0ae6113c27a4233845a371c1078dbf089608cc6e5857309e908ce18e800f046608b46e3810b021200d463a91f10c7e18642ba8b771ba50c76225800f045a371c1078dbf020e36ec07a831c89eb390c5a9431d80da025436a90b91fd60c72119c107021608cc6e5845d08b213d2119c20f1b7e08cc6e0843d0ae6272a119c1071b76025421e820f1b7e01b436a90b901ea00cc885422d8466041c6dd8095041e36fc03687270db21e3401a822d0ae615bc6e58dd316c20ea45768dcd07b2373c6a58dc88e4f113c2259076846715ac116c1071b760bdc1078dbf021200cc1168dc103a20b2411982230b5e37344e58475806a009c016800f087a111422784031b9e372c23a8f76846703d439390b902f908b6119909f045915f62bd857d0c312476007891c841301a422182088f2f2f0c6dc471f888a11846e68da50e3e16bc19e8796972b00dc8f88b610752373422e8dd1087a42741d783e107b234d46e48efd0a36010c8474aed87ba3dda51bc445089e112c6e78dcb1b9a02843f749c1888a1df2499c06d1b82240604b9086859709cc165450d8a3e372c22089010bae1432480c51f0a06372c22084610bca374c1ab84a7125224023f6cdc91b960cec220806f01420ebc007845b0fda01c407691a9235a36fc6e085731af241623f6cdcb1b9234d43528441075a05440ab8ba31b711c7e2308dcd1b4a10fc23945719b7e07346e580cb0e3e44143c18571204e05440ba8dcf183217a42f28dc3069e374a2b8c44f0ae601b41cf80110ef9151e22780970fda15c404b844f00de1b643c187850d6e0eec00785468fdb01bc36c87830f0a1adc1dd800f0ad6151e3f68547001236e403e891d82a20532480c06f069e37241d890ec901b116c352871ba0863732375cdc1039625a2352c56b0ae315cc1e2ce1b1b7d082e7c68dc282eb1d3c07780d31b96372419d83b31b8a24cc6dc84ab089e0506473839681a70e5401180d31ba611a41a58dcd01320d0c6e48dcf0866369421f8521078611cc480903681a70e541a58dcd0686372419c80d31b9e369421f8dcf078a148423987990eea2ea46de83031fe1034e1ca80ef1835003e0a08d35001e0ebc0698dcf019a22241e18dc88283003c06983d11b9d003e0ba8dbf01a6373c00784431ba206e46e381b71b720ac40d98eb90a4205643528b98801f0504007820b1b8e06d40d881b91b723ae46e8815909523aba105c0d31b9e050400781751b7e01b436a870b041636e40db8dd10a3e1a942b881c88d4b033406f831f06420a446e14571836e1a946e8420b82ea36fc036800f0efa4414158820b00260564575400f82ea36fc04a8dbb035e06c40d98db91b8e3744254800e84131df4880817782c62b920a0c56b0282372c0698dcf041234d42b883db1b9214840bb81411b962d840698dcf02ea36fc0368da5206e11ca2b8c1411b9603841d542098ad605046e580e102c608246e484651ba63b6c001914a8413010c8a54177813220320a0c177028107861d88cf88283034c6e781411b7206dc6e8851f06ae0ee42538bd282ef034c6e78441028236e40d78dbb012a05d46df806d0efa43a40db8dd1075e129c75f41418956034c6e783b902ea36fc0a086ef0f063afa0a0c15902ea36fc0a081e12265034e0bb8dd30e3634d40ba8dbf01a60ebc1ef83e51b96) (q (ReplayFast.packedGroup 6 0xedc1fd91af07310e9619f833b1b9a0e846e4433587c6372419d80d31a6a0f8c6e48043075e113c34f42cb890e043424585cd1fc9097612e81751ba603740658dcb01a634d419a8dcd074237241db8dcb02ea374c06580dd066a37341d08dc906760b2a1d0c3e310410b2e2278ae7161207446de82cb1b810cd604c8dcb089e034c69a806905220a2c13982351b821b5c2d781d1232503766e5806501a634d46e780dd0e3509768978dbe81bb373c065800f014246a46df83351b95032e6e580cb04ba36fc06e83351b9d03760698d35087a038c06e80d700d2005c00791c308a637446e680990efa43a44ba8f46866b034c7b58d3484bb468433a867104972de488f826e841331d412e40cb887a372c0698d3500ca08246e783bb0d3645340718c75019636fc1258dcd08b637442a38dc1209a0a4412ec5291b89092e6e580d31a6a08246e783f5101a117a104c17500ca10f407180dd01ae374c0698d35001e1c748e18453051a37446e682ef0412010c0208dc91b7a0f8c2af825d1c4216b2104c2350e3a092c6df82091b7a0b2c6e085af21c50826849891b0411092e19f824b073e1dec878903316f21baa125c017001e25d2104c33f046a424c0e68b090e2e07cc1d790f10a9216b44b491f304a23702032c3351b7e15ac0ba8dd300ca15cc6e582090e06092c6e78af5202e1154145810d06b5092e0328fdb02ea374c19a8dbf0ae6372c2b582090e0637340698d351b82092c80a8dc8849716bc230844b00860f1c6d28c370a92169a104c3af02ea374c1ee83d91b9e3724104800f00ee46b46e0856b16c2373c290871e8413117422c8dd11b9a02641044065866a36fc2b581751ba6034c69a8065051a038c13b82730ae6372c2328dc90086092c2d585a70e0631a41d08dcf15ea04342e484388743034c69a83c71ab1092e0ba8dd301a634d41d783dd1b9e1114499807e80cb0cd46df856b02ea374c0078285078a373c1d286a51b9601dc0328dc1012e08246e8845d105a0392104c3d91b92034c1048d3480cb05d46e983d900ee034c00b800f049646b403283a1172a40f21d2c3351b7e0a141d285731b950e960ba8dd30ad616ac00783a508ba37449148b5d1b8e19ec1fec5d115590e9603b83a501c90f162b58dd3001e15cc6e584550fde0f741d2c031074d0cd62b58e1a82eb05d42b583c50ade05d2182cbc1045b010483d41759b8a05d411680db22ad08b60698d3500ea36fc039913e82eb034c69a800f02ea36fc11691ad1b8243bc85686b720da034c1ea8d3482eb009400791a902ea372c88f83051b7905d613a8025001e05d2182c0d31a6a0f04020843d002e003c365807f1b9a1adc22d87791ba225d41ce422d804a034c69a800f01c610f48b18dcb02eb1fbc87b414380ae42aa069c0d31ba6050c2b5856d1b9643dc07790128287050c0ba8dcf0e9e08b41828c191b790c160ba8dcf0286372c22780d31ba61d3c6e483b506760e643c09091045a36fc0778fa31b8606ec8778dc0837709cc0dd422d845a051c6e08e1b1b5a370c1338dbd046e27da116c1431b96113c0698dd302ea373c3a78dc9076a0cec1cc90e900de160c5bc90591b81050e0a184551b9e05d6069909c8287034c6e98025001e050c6df81751b8603b48d4417581a63e320a1c0d31ba643540a18dd108a201c400780ed235a13d20a1c0d31ba643540698dd3004a01c400780ed235a419c6e082771b8e050c1588dc51b7205a41164143a1de1c5c3c380ed066a050c182817482870c7c877871721e2074417d8142866b0cd40bacdbb09d237342258fdf07f900462208159077212ac1d2801111c9034e0698dc302ea3fe21d2c159077211d20a0c3e10af23a1c1d540d381a60d3c6e481751b9e0f846e5850d207237443f68dcc81a70d3c6e480ed0aea36e41d28141095612a46e580d31ba105060ba8dcf0786148422285751b722f4c1ab80d31b960cec0a0417582ea0fa40778c1c82eb0fa42ba8db901de0e940ba8dd108a2372c23484af0042015c4738dc916860cec6df9199073d15d600b800f1706052223ac4ab02810c7622083b123cd083e2558a5c841705440a48eec827b3714078871d0a5204ee2e6828c821b121c27e848a82170f746e98025001e1fbc86a4017821a372c00b8dbb021611342238dd109d23732085c10d1b9604f46df8573027604346e5810b2261050e8a18235051504f6107813d1ba209e46e08097021636e403586d90f1a005c6dd810d1b9613a474f8dcc827b00cc09e8dbf217a050a0bece630ebe1a3c7f441439b8e04f46df810b1b7204346e584af0066084c7ae90ba827b042c6dc810d1b9612bc2b9813b8e4a2d241cf4017827a36fc0858db9021a372c2b9844f002e050c15885751b8d005e0868dcb089e04f46df8573021636e404a806b0dae1b648488783028605f46e18475019634d400b8007073e04ec85f417d821636e409e8dbf028637141588dc7021a372c227809500d642d485480f5001e0c9c7f58312828704346e5844f012a04f46df857320a904f601990bd1b8e04346e5844f021636e404a806b01ea2de485a8dc121520b240be410d841636fc01a810b1b7204341588dc7027a15ac18e81431a6a37142be8dc3064e272c6e08e631b76025483891ab039a0ebc6de8fd3209515f62f38dd3006a17a45768dce8aeb) (ReplayFast.packedGroup 6 0x2cea0aac155164120862538b1e806300c4410452d89fa14b22a3c68d0a8d220e0498b9e90b703ac71f48419ec616b214fc07115c108a614f822883030bb40c0482f8c3e47fa416c63d20dd208600e8ac6903713f440d452d8d2a14b240ac6d1226e10da210c449080e147c6a58421234d203e11c8bc8901b06c476047ef82b248823f6c7ed077e0ee41d98da28fdb1fb41e583c31b511fb67ee83d11b3d1ec613e82148f5f030c2e690048f4715242d247978c361ed23c5c3f324220fc23c4d01f08ae033428b42798d2a13fc1788e4704f11e062e68ce88ebf18948a347278b3e407234ec5d30bae311a200cc4b0ba2313210dc21b1b150d6627c85c908020dbc21c4329807a024c034844d217d0a6e0e6806d0482011c049871706b21b14387869d23c21f840f8829b0b7e04545d3428f851e0ca45e6898909823002392c06106fd1c7e15182b28e373a2c0ab8d728e27156c2d346eb8c5a1b5e30d91248dab27bc25889f08d9701241b28b8901511a9631087d70cc21ef43a382a70aa11a8e17d867c8d3f055c873469b82be348234bc15f1d9517860ae8abe8afb16dc34b45478c7e144434140af889602ba286c50d0a8e29c22bac27d1ce915c6019803720b6346c1bf45479eda14341ae8a608a1b2f9c7b644f589f210ea26cc4d90f4e1c240e344e3889a147425383970f46136223ac3cb08bf1c84881807e8833057c69090971d950f1e07c86dc878b03847a543a5835201640d343a18ede17dc2a7439f80b248221c9c05901790e364248b3c80cb3104032438380aa41fa19ac36307250b6e17981a6825b00d4011812c8597205416584cf09aa300206ec0dd1c1637c411b8e008597205461288150992301a15bc2b7132a26342588992856f0adc16d8988856f131c7a742798d2a0bc4198425d8b9a121a086c075021909662e5856684671d1c2e0866084470adc25487d4841703f48b042098372145a0e1c5cd101d05d60e1884105fa0bfc4bb413d83263202085c2f10665037606e8f5f047a3c3a06ec24104723c12069c41b1bb2008c90040af867a3b9a032cbe317c1005e20f8f72801f05b415e40038006034c007806501e6112c6e6844f1b96033c08586d0801f000c03280cf001e28da001c13d1b72034c69a815702ea000c6df801701a634d40348209217d005e0328017012e026404a8dc11b9a36ec0ee8f111cb6138c0574003827a36e40698d3502ae04f46dc80d31a6a01a46398c7701ba370c105831f00061adc35e86bf0e161cec14190ff0b821e1404a83828007034c69a807b0006088a105c1750416088e09e8db900ca03440698d3500d21e143be90bf105e1adc882800722ea081c1d7838d0ad60eac6e540dd82ea3714193820b00ca03c46e780d31a6a01a43c286b701b9082e04b80951f6505d609e8db901a634d46e381571b06034c69a8175041301046de81d500ca06ee06790ba82eb034c69a806902ea005c007820b217d05d609e8db91b8e40c46df82b110b504360ea8e9681bb0f4483640cb875e1b42032c0650196373a032c1bb1b9a02640868dcb08aa05d403b80dd1b7e003c03289cb041215c2032c10d1b9601942b58c28841305d406e8dbf01a634d40348017001e41c482a800705621e5c85f4065821a372c03283dd1f1906ee06e800f0376371c6df80d31a6a005c0a78e6a837704346e5834b08aa003c4a18aed1ba505d60868dcb00ee03746df80d31a6a003c21e813d1cd63bb46e38ec11b8211146e78175202e112c6e48dcd00861c0c03d83dd0d6e48b46e94175801e04346e580770896373421e80dd1b7e034c69a813d1cd6371c7608dc10ad643bc36890ad0d6e08ca09ec017001e053a086c0d31a6a03746df83bf122503760328ff901ba019408683af04f2370404b80d31a6a179c6e983dd07c6372c6e4844f00862c9a086c0651f1a04348298dca821b043409e82cf1b9904f606e82791b8216bc086827d1b8e019413f813d06422e7209ec1d51d4104360698d351b920edc08680dd04f23704032827f1b5a43346de410d81ba113c13c80e300ca034c69a856b041a04346e683a11b92010c19d83b70d3d04366e0827f01a634d42d78a65076e37247508dbd04ce08dc4fc40dd80ea003c0658dcf21ae373408680dd1b9504360658dcf00ea003c22a80e5006200946e9857907ba05ea06ec0cb1b9e01d400780dd1ba2115c58d80e5027a370206ec33f088e02640698d3500d2005c007877d21d203744ba839e81bb034c69a80690e461adc00b800f0ad63d546de820b22e1032e032827f1d2901966e181751ba6032c0328dbf0af2386a032cdc3019601dc032800f01ba46b4086843d08b236f46e681cd013241c206ec0dd1b9e370c0328dc121de44146e0809701a634d403489c0827b16bc441410d8376370a06ecdc3001e05d46e980cb08aa04f46df80dd00ee46b46e081d107ba122c0868af500ca0a2c594823504121c5c87889691d39082614590991b7a09646e291b9057d04f613a8579202103760ba8dd3019611541ee8c750596003c03b91ad1b82043457a840500ca074414682770412371c20c84251b9a372422585af067a0fec3c4878b220a457c3d88d7f04460bfc2f040cb80ca05d46e98c751b96032c06e825d066a121c08683a5027a101422780d31a6a09cc6e08209083210946e68dc90b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf41364a5b94ba12d452d4a6983720392533c4c3096a262a532c5b5153d1ffe32d8a9e8c4f13fc34a86270ffe14c417b8461021609fc3f44a6189fa14c24d8c0b90a0206a2085c695021509e6414827912851ffe56387fe9303010441941e383c608c244dc61d1f8d222e31f82950c31144e289868884c70bcc1314885a3b609a243cc1b1034d21d652d8a67096a2972439c50f211121be31586d68037006c4d8480d8036203213cc01b04f115c600d8570852b006c14a43ff80360ffa0c3c01b030d21ae00d8d0690b3006c7fa485380362b7a186c01b0619060600d8180909b006c4c041898036062241ac01b17f920be00d8c869023006c68d437580360dd23cec01b2359184e00d8ec08a6f006c6d044978036475a072c01b01c900e600d8038865b296c53085bd14ba28745328a05092218e429b432b8a1e184c37884f085ab0c8c10c827f1c55098e2e680b904dd036e2de886c80ef0d8c464407380e61964534407589f21e02039c02900e3297c52d84b114b9019e17690d0805313dc014402b8bce0c8a014c50f1691009e00d889b1a9a089c24b401b803601d401382bb10e5009e8ac8b051021006e013801b21e9009e00d88111a8a0b0c00dc88510a6006c43c807300e221640b6862d052e044c3ce401b803601d4582832d0656009c06d887509fe1d7c8e3401b803600a4015888500ee01c416a901b00ce214c42c83ef08f60a5c43585bf04c51e762c9876884c70d4c429811315da21ba06dc4c710dd00ae16180db102100a62c5807300e200a40b6888510a6044c42c882f0fd500a6014912900ea0b0c5814029910a009c43784cf1021006e4298859110a019c03b807300e218b414b8b8b0fc61cfc3ce83ed06a6006c1b8886f10d616fc576888b0226098a00dc8350c5a2e2c3f1873f003600a443c81fd244a2134418802a906b18b45c587e30e7e20d4583886e971701dc03886450b160fc2581c69505e20cda563c5031285244e220839680eb01d4439c81110de12dc439488b823a3d1243dc5d1142501d603a80668e631cc47554863852e2b1a418c2f3017217341384075804e01d415f912906222bdc43d85d70a1e222a413d09b178d009e0398071004e006c09a816c8b87170c29a8b0280eb21bc8ac8075160a12d4413407580ea4564039807102e220c206dc07300e2009c00d81331aa9036631e865280eb019c810888b10b2218c06d80d906360ebc17e807700ea01c47d08d8b12263cba56ccb8b1d4d232630e911c905f18ac31688c88c5318a43168a288c0320bc15485fb0c024452567c54303aa158a155c2ab15b212d45674b9580a6022a5c4c5ff14192e1e5b88d109707064c7094a55a00e008452a4b7196e2164c6ab4b718b2a299a5aec5211fe5295685d80e3209504460ea8055022206ea4e5c40d00920ec419d831d0ee20d9a4bbc44f0739244617582de91cb174c5ff48a18c5625da3b0c43f081211cc89c80aa856f0b2c15b4731895212ac7e74111822236b2346c5d707f9044634681108d5301bc22790ea8d1b36b402a86a889331a3448844978932125c01c41118222075402a81fd0a7e2e1a354c1d5215d04465b881111b590cbe25a84c7151104460ea8b7507b607541f380710d5200942ac83750afe179419783e7022205ac5c1411187ce1cc4088432f87ce1aa43a7908316ba228488f832f0ec2272c19085e51f051d863b08a54914340746d6473196e20ebc3a78731114238dc1ed8e77095605445bc8e55012e113c4724b838d521d3c88f8b778bce3e0a4fdc9fb05022952398c8a10d520f6c3a783af223e36b42b585e71d323e5461884ab0e612286354802503aa01540388b768d531d3c45086a917063af25bbc10716ed2e0e3a78b5d1f811aa688f8b89075e0f6c4508b830d5217a47c246a99b5a15ac220806f16ba3aec04c86a921f12e260ea80552176038c0fe834506e2100a5c1ceb716ba3ee2398c44f0e6122861ed874f17062de488f9083171201ac29080111ee23f4404b8321088a428c4504b8397060f6c3a78e7f1fde054c07b84ab16f23de404b844f1d5d2e265ca8f9697070f6c3a7911f16e2420c499816b065e2e0c75e85e91d352e0e7dc8b89172a12ac5c14b9580223e725c4c0111fb12e0e1908a4a96ef0dd40fe4b7580aa07f25aec16916e12bc638e80e315e12d4e0828d7096931a342954b439ae22f742b34b3d80b607f210fc1d1043d2cee03f891d007e000a597c621023e08aa590c4a9178d2c7e06680e109152c6e4fa89ef06c227aa586c6591b5d06ee0dd808a930b261450b4b09a08e2f1a57ac03f02ba01ea578c0f109152bb641782a895d7289451684c714411a7633886650a61100634e840095cf253c8d78b1895c3129c2548ea68fa318743e84ac78c5a1da255fc61b224d16762ce918a947b05646a149b1957a26c251bca370e1126d657889b5023e2cba3aec0630eb928de8698bc69367417c5ee496f875e01fa4a4c9491366046c08c8b0c929326344a4811f12dd272e7d285e91ef5270651e89a9023e3eaa4cac61f0c4228224c9c5b517dd26262de85b513111bf67ff86fc931330cc62184c7182519f617f867c8fab0bfc3ea49778c5a189c5b44475808611d24bac0971951253e223916687a70f4c15749438d2a389a0f0c44103c124ce0b28b74923b00f403f491b88a6) (ReplayFast.packedGroup 6 0x135e7518fa505623cda1e7c4d707aa0f241e78da285b30b644058564923f36946f18e7089af135c1e583c31b69135e6d383d11fcd12fe25f84d690b300d41bf447188e211b45374809861a1a22314c6291ae5036634980d88fb715bc2b68f328d573f047d8840d1c251a0601183a88c533ccc1dd8f368beb3bec6f9823d1e4116e6141873922024414571457d807e00f4001456585b21f6a26bc96b09822b72261c4570a550bd617a880888cf119c5ea8bcf09622f6a233c467204a12cc61144679ede30321b4c5bf16a1031e3558a2b018e15f4355891f0c5618a45aa872d09962d1a063c57d06d2196c35584c30032031c2fa86ab0b722d3425a8b4a818f196c06386810c36135c3da86d70f9e15945f240c78c4a196c2e582f3018e16d423345658c562d1c2b28b4c8afb0064355865b0afa17d42db8b588afb006426186ab06d22d6432d85b70dae135c2be45f58dae18ac2fa898915e621745aa44d78dae190426b885915e515f6315861b168e15f45aa485982262afa1b4c6ab06d11da604f809b1f791aae42c8a13052e1aac31680190ed227664d5811f150527462818356939b197437548a1995609c2355c9cd0c5a006432287e30986216439f88a10c82135c35549cd939a21648c049cd90b22a0a4e4c65d0dad271e6558d72936f1eec57c4825904a1baa48fc019123d25ee655834f04e1247e32d85b50dad135e27f84d71d06069c0d18669103614ac29881b71d02007c0a748a1a48a284a43bc65b0b6e1baa430c5bd153d21662da865b00321baa41cc26f23de09c2409d08d1fc606b2340c5bb0b722ae20c2c61d0d0100b601681849023188471e402790ee009a2b8c02f0ae11fce2a088108f271a540d5476b89fe2df23a0c65b142515062a08b9c844718c411143a18c3a0e8238cc069217d1b76035897a8d0316dc60f465180922c52114c02f0451190e02081228ae300842b843c782c20f1a31bc45b1811171e31086368b2f1104340458f82c21b72171c65d1025061e17181868acb2aec2368ffa8a67272426389c686930d24824449d8a620ada233c8a10dad006600c87328657196c51540198032164c53f84b51c0e00662cb858f06560064197432b8b6a2a943968b30803300642cb849d0e5a119c27f8be714ce060c2a3832a88cf127400c858b0c361dac3a082970a7e0aa490f811303d242948c58d3f08cd127600c858f154a196c5628b03052e18b42c5861b0cc243ec3a38113093a487c80181e90a6634fc2b184670ac912ee332866904d10a4e12d8292893305c44b9912a87ef19444f740a58c5a288a00cc76b00322b142c789a9154a28a414b865b10c100661fb85970e5a0cbc00c861b1662029424c86610e8e487c0f4869d0b3912660148a66814b165c1fb872d1662186c2c5899b144228ac32d8d9b0149120634a853087ef164c53f8a9f134e289c532811f03d7196c87d41158d2a206a00cc59710b212040148018814b2cbc5e487188033006400dc91f1419006600d84810932029400c89a0814b196c9208c0c8033165c230858f14420a5c3218593104a0ebc30d87b50fe643ec2e3874b0f26012c08a81e9057212ec605887d15a230545f681eb014a38c41fb80188977162c2cb863f107214fc85283d70afd126600d8825098e12d424c89c9023e43ec1b444998cb6308a1b4c64115d5006600c877706d112062408597093211ec25d44998ed6163c00d8825090211842c58499136e27442e99165139927464ec84b513a126de4db86590cb6123c25a8c2e936f0a5c30d866110ba1d1c90f81e9160a174c60a8bef136e2b4a582cad717e2305c4dbcbc31c6126264db84b51371126624c85d316b612d45b2449996d212d45af44818c82393c00d85930822186c53386610e8e2e7c5ac401b8b2e009400d82ef065e120434a8479093218942e58989061a406434449898b2e126419785cb08f62cc44c48a130ba6285a4c4ca670e66165c30d8661160a1d1c902859c8933165c197847b00361904012898917e611e4240830d093126266b5864114ce393c2c98a7f134e2f34513485988f6216425dc72d09752166320859313122164320861b16c61dbc8358b9f1c9d2d669138b5896c72dac2638b5892ff18ac3168b6290b3196c5f0401b80362c122b0d1bb1759006e26185970c820afc012858b10b214fc2e5801b0ac21d3c4b9c17301fe05c242cc59312e629fa112c4c7248106161758035003e21644178225030a039246ac8d512fd2f9e32e865b147d2f8e90a923697c3304c2638c3297a747ec16783ee925721a449545c7a43e1d1c30d85c70cc1299e32c8a66979b0a5c42e4a5b862e3ff428e8e848b2f165c52d44678ce61a744938466979307a45e1c35321492b062da85c115812f0639e874920c12ea614a8580973f29fc58389a68ebf0bcc3af468384d61a0a5cec36f1e55264e2df8992973313fc34a906495d316d42e08ae8971716d42df8bf89693196432d8c48960b163c54084b51519130e5828a7b09862552582c4b5099e255a581c58f14212b162c78a8094cf196c55644bb8b1e299c54a432f865e12ea4e9c3db022242da2e3cac5098e171a4e4c9d31391299e2638a809323299c4c88c0295db05bc0b8805323a92b7e0b781710256022a209c0cd082520e641c84bb94f612ec53e4ac79d46055c6c9426d84d2)) (q (ReplayFast.packedGroup 6 0x5f6345863b245239d43424119993219da06bc6230d161eba064c9a1141204644aa40a18c4a215c72982f31362040404e80b90192394c17989b10202027405c80d7106209cc17989b102fa028431281830e3a3bda0bece5305e626c4080809d014202e4312860f0c22183457d826305e220c43f9825904e6191c1a7837106de00e411381dd02fe070c274903f0b56222c0be80c7029e1f6415f8a2d04363e9c56c8e0d0652362a0e1c5010386125c27642f19ca60bcc4d88101013a02e406b42639ca60bcc4d88101013a02e4064c0d704c5028605c80c90142394c17989b10202035e1ac81f48193032405085010c4a0bcc2e588311ca626c408080d705e221ac2b3837112f614a40bf8d8481af0bcc4d880b9060e150c0c1873281931b5c050c0a10192035c41484628daf150417986d71ca604044d8446383861ee41b8848a85ab394c089911b0e7a1cfc3a8876705aa118a300c61f0c01254632c923e92972a4c54584b114fd24862538920928716b45c34921876620843bf87a909b5242e22b8a688583190408582c091c31c1c854822090ef07ec5fb8cc68df71bec65648738d22194a3d1c63d12411d9629f859b0c7a160484080e32096436a299c55319e9144e3b28a4e83eb07dc0fa8038876314cc28942e7906a0b9a14dc40d07621b1c3ba90e906760c741b3856b0f4508160e6829b040909be0e6829b040d074e0d681a902022d9a0a6c26f04e209cc6af414b829a052c06681d2814b029448548598cd2199414591450f3a09ba41cc59b1a7d0b66061822e82f70f3c0bd82d8904b030c4c7472f8b7a1cba115c6210455099602d8e81181e099480c4811887e101c8d344af812e1e12192d0c50ef212bc22688e1064920260af816314790ace1598682897b12dc25e8a7c8e632b8439847eb9dc209dc89e47e993e20a0452547e581c646523e9c01f10b1171e2e38a4e8f7f09dc63447938f6231a23c8cf33089a3ce23b2c28113e91d264a5828112a11cce2e588388daf2af401c81f70fe5150e2e5854303ea159a352c6230d16215a34accff0f2108f611e8f5a8d1f1f4c63446898a02172433b46278b8216d44fc461b823e2a12262c4b1098a29722fcc62f0c622a322e3ca4906c229122e2ca1303da27e22e1c95306c6255219bc6650ce60cda2dbc61d0b850bc617881888b271b4440a84388a9f14d430e854f1c521efc2fc91208a5b174c509450f844e30fa23bd00108650ffe02b837e86e7042c063430781720bcc2808e53060e06a205ac501016a0dca085c59302150c1e0808800831304ac183410b865e006c085835f0a1e20a434a8afd0a5a11dc404410b86be006c2db89430a0202e45db81b30b9a20a41ff84e91c56042c13d81888b6f006c1af85490f2611ec19684cb0b6e171456b85bd0c4d16de2de8627161d144601b908a89473f442b98f4286db14d42e3435f8b260d7c1b684a310ee16dc32d87651441128e1af887713350db61af85b70cb61f921afca13145618b44ec87ea84471cf47fe874904450c3e1b184a28617006c06342e98b7a16fc58042ab8a920d7a112c65914b502961f389d2803700641b4801b1ad60894515865b014a1b5a112cd6b0c5a19143f1861b242e08920c2c5bd0d49006e00d818506d235ac17482ab17ce186c375876f1456287c4db8a2085d335ac51382ab0c5a272451d42ab85d20c2c6b3868f0d120c3c288885280371ccc1b6801b0b8a0aaa1b6c73306d21fa41b688110b8a279c4e689e490230da41b687e9140227344ff4299852e0a6450c47e990e60612399c36917c60da40c2836d10e61cca174c30b05d21a3c1994733947619744bf86d6830b00643f4873314f22a1c556836303091fa6399836915451cce1b48d6b168908961128a9686bf0d7c19644c3898614c2247c13502e50e963e38b4286d31ccc19783690c4a13fc1d285cb1fca031a1d2c3690032031c24783a500522acc41243a5818613fc1788183188a0e946ec8792891f18945cc43698032123c1b4832b0fd21b5c3158b548fd30cac1b4899b00321d943f2caf30dad1d9608f8abe86d316d41b4448f818e006430d862d0c8a1f8c3f287650fd2264c3b78f750cb6123c4398b8c8fd3006431686450fc61cfc5628b0713862b1400c862d0c8a1f8c39f8b070fca186c92689aa8ecb006431686450fc6031c30d881113263dd436b865b091e277c5c6868f06161fa41748764938716d42df89c29023006431686450fc6131c4084ac5942616d400c862d0e821b5a408ca0d14de204454b4a8f9f1e10a2133ccab069e099a430c67504e11c7638e84eb038521462da886081bb027c012809b01ba2142149c05b0525277e606846f17dd029631580a48b870d8c2e149dd986a277c0e08bbc93af0cbc54c8a8f09622a124e7c14f02d9144e4ee89cf0962275a187c68f061e144a0c4c189205d2aee2da8f288e5f1cbc3b746af8d5e1e2a55cc61d23bd0e7e1cf8530871b08043424319a3ba0c6427741bf871a06fc5c04a658c3a38a24c4c363232e0cd24b5c97906370b7c18d82e585be06c4172421181c60842472c8e517f5109621285ce917312cc4e748b592463612424c0e323e9202e2e990b28adb15bc2b68f3c871b2e4c5dc82f916e50bfe45a838d05fe21245bf47f9a48e1fe47f383b91fc11fe61e183b31fdd159645c8b370ff1) (ReplayFast.packedGroup 6 0x3a2c1228071045212a42558f391e66115c1ef84d102e204b415b901d23e113466b98f35025e3cc41228463031619446f98755032e05c415b89d50ca908a67458f35025e3cc41228071075e118c11483df1e662c643bd877f0d8a41145e38ec709a2062c0cb8df300922242268c071048a0f7c799812f1e621344202840b072237ca268c071075e2b9a114ce8b1e6a04bc7988071075e118c6b980430452142435b90c5178e1342284cd7308cb118c03e4229825e3cc40218071075e118c0c586511be6065c763882700fd04be1228071075e118c1f283d71ae63ccc0978e8b095608a479a8509163237cc3bf885b208a065c29442299ae63ccc74584ab08ca1b5a097c245000204bc20b86ca825f3cd4038824501fe0f5c79983e51ae601841d784630452216c0978df30a12129c307422980e209141eb8f331e6a0f946b983af03162064114860f916a3ce2114c4a704521c82122cf370a420912192c4091be509161228f311e6e01c4000832507b6021c799801180223a2a2d5c779218a0e5c00a813e88bf118c0008393080a107c79a843f070e11ca192c4630b5603fc19287cb1e710c9679b80010c1e062c1928e8b010e23ec6b943258c1e062c03883af08c612a41928d730d52431409f800508bd0c96307818b1e6e09147988071075e118c1ed83251e651aa61d784630d6e45d2307cf370c1e3a2c254851b1511183e79b84430a3609147988071075e118c00080871ae601a43078473080a1ba46f98093174a08fc35b460f88c60e1e66b8798848b3cdc03883af08c600041c38f390a36110c1228e8b010e35cc57284750d82062c3cd845b234d0916221851b08c612a41228ec701fa2c843f786ef03161e6c22d8472848b118c122845b0dba11ca122c18b032e09146f94387870e3a2c0db8cbe870f3cdc29086a908b601c41d7860f0f320e1a307cf370c1e35cc03890e9163a3ccc3b0c3e10e07179479d46a99e6e118c0c58d210e0e1b144f08df3032e2384763460f82723cdc290846300f216ae0b889588aef2c240f043258a3e0c94853445b8002101420683931be5021614b8bc1107501c65e880711e6200048108085051e15dc79b8b9508c635cc57286b70eda352c79a845b1246145a042c0851e7110865ca8d72810b19040388f3108c6000428e89211e661b4479a833d089202146b98043079601f435b876d08420fe479b84050fbd021614780711e6205948008e8b1e6e12a41e18a5c80e3000403080711e6616ac79c84a7010916ae5e89021051e01c479985771e6e0ee452e84ab1d1606dc28b852108b624245ef8f35067e175c3544577a042076c0db8aec89a33d4c763446588c6109c20b8df30b563cd2114d0b11631021652e83bf0c1d01c60308ccd233601c45ee90150a7e1f1c31e8bd080e301841a1837b23361404566806123360d0c1bd80a100e21be4094803300c2466c1a1837b0142118c042853f018608c43818dd512bd0216030919b06860dec2e48ccd0f8e158c2bb83a880e301848cd834306f61d84763803910d6028403881cb0a9202142b88001051a037c071827304ee08a42328f211e5e1e8c16484d11481021677d84051e4e2f646f98427010901c6000875d1e7622246b983d500e11d86030919b06860dec2e4809d020221ac5a1806123360d0c1bd85c90a02065c40a473380c204043998adf02651cce030812f111205c238ec4a9072a3ce238dc00107860f447988d7300c2022a372c4ab0e360594745443388661b94889471b894e12ac79c915d1d151c361ef8d728daf0004365c4530911183e0458d728bdb05948e745ab877e1422294cbc71d8d14266a88ba4892f2ebc799446382a200042318d73092e3a2c0a991171c9513b620686ca892f125c0af8e4a892f118c6b98001010d118e03c815d1c9643cc38d436fa29202b2122c40d048a27821acc70d038d0bc602981348003000424b417f887e3cd2000c36f1ae600f4000835902fe3cdc290807f02c61ae435e86c10d8a1c2c3cd8f3f1d8e0bc4204826285e30d640bf8f37015211cc21f82f086df05fc79b80ed0651070e2f68f26800305fc79b8f390a3e3ce40008f3308c637cc1b78f2701da01bc049817f1e6e0d64066823f0d6e070a24bcdf308c703a41b78f2686e31edc5d2400182fe3cdc0008df301d20ca21b7c17f010b17a479b400182fe3cdc79c844301260004745806b0db21ecc25485088003024c0bf8f371e72110c1ac80cf06de08fc03480011ae603b479380851e6a1d8411a824104723bec4bc8f20810b01a46b986d1010a052a1b7c35902fe3cdc35b879508e610342048f311e6a1b441ed891d1ae50d660bf8f3701a20ebc1e183b91e6247ac79942f185e23cd212fc19304be2bfa194c5e91e4d0c1e2af8b1085e3063c12cc4e91d8d070e6b98ba502a2070a0bfc17f1e6203bc6b9806901d637cc01e8093079601fc35b825922f63ce212cc0f101de03ac6f9817f1e6235cc01e83cb00fe096435c86c51e4e033c1788ec7031e203c0538f21046a25e2178c6b701de35cc03480eb1be6024c3c2844b04c713a479a42598d721b148808f271ae601a477d87e123c2102c0c78f351d8e3bac27484511e7105fe5d78f33089e03bc6b9806901d637cc01e8093019a3bac880871915ea05440bf871a84373a0c74541c38e3605740bfd0cf1c95))) (q (q (ReplayFast.packedGroup 6 0x3ccc0088f31199a0ebc1e183c900cd02260088f31000202241d783cb0841022609c800501123b1c10d82f11ae5070e0e18f3a84370044798800500e214642318079010e05c435e870b1e7e47b46f9420b800a118c5d2812f9a7637ca044c08902720124799800500e200041ab812f02e204c2097c05316ad022609c806b00923ccc0088f31000a00042748f35013204c40b8805301160f7c79b843f1175021e021807e809300140438df3009208a474540498092000400280871be6495c2e6807109fa004479883b308c612ac52e847b1e6e10c42bb8ec709d20d5a043c04900223cc41d98071010e3cdc23d8089009201c40438f3708f6004405184fd1e620ecc10584390b920cb2024c0111e620ecc002846300020e4c6f9812f1e6a102c0248e8b1aa635cc5d286b70eda253a024c12f1e6a111c0008005072637cc0088f310816012419d83b300e2146423184ab19f21dec3bf87730f520d9c1af84da825f000400283931be60e14038851908c6082c74584ab025e1e4412c820f946e3cfa105c0111e620ecc00284631aa635cc5d286b70ef2208479c84e9041504be0088f31076601c428c8463095633e43bf87a90616136a043c0111e620ecc00280710a320004220845b00b211cc6b98799010e43a458e8e8a8113083c745401180223cdc0448f330e9e35cc1df80111e6e1d3c6b9800510b637cc0448f3300c2118c5d286b7218a04d407f81011d163b1c2558bc680230224799800508c6000422083b900221e643ca910104363cd40978df3174a35cc0438e8b095616aa097c41f072500460448f3307721104038851908c600446b9812f04a611cc6f98f35080a2e9435e870b0f520c2c26d84a704423ce2008c0891e660004043801084a701c428c812f064a11ca10dc3b9000a01c428c846321d2440458c86e51ae62e9422f8df2811301840008343043635cc1ed808902ca3a2c38e82531e6e1c6c52e4253843635cc1a1900c8437086c5d78f368437086c6f98343048a102479a84590bca339c79d424588c60f445d286c10f361af438580710a3211cc221843f1e723cd4110c4e91e7e3b1a10dc00508c6216c79b821b1ae60f441c3812e8437018400083db011504be002885b1e6e00041c980710a320f440bf40fd87b20f5c79d85e51e6d019e79b8f3b08aa410202cc00500e21464231845b15ca45fc8d3400588c6019c79880591e6e00146f981971d8e01c428c818b038e1c248808ae51ae61c1c85480010442086a02cc0671e6201c40c5851908c601646b98043038e1c2488083cb00f901660028df3032e3b1c0cf8059031601c4000812f08aa0f7c04481651d16121c07e8519199a106c2158f3520323ce425484490f5904be0028df3032e067c03884ff199a3ccc097841b08564064278412f80ce3cc40028df3033e01640c58071000202fc11a851908c6000466681c70e1243a438888211e72099422b90191df6121c12b804f07d23c8479d81cf2435019e0028df3031601c40338baf025e06ae3a78d72825f3ccc28c8463038e1c243859101025e3bec1df8bd6825f249c2138ccd04a60994790879112e9019e0c580710a32118c0e387092202019c0978d730c5245d2097cf3700ce3ccc22080710a32118c0c58001077204ba033c00100ce3f5c6b9406780e21464231818b038e1c24880806722e905fe202841f02fe11ca033c3d11e6d001603884ff0316146405180671e6200146b9824504c60ebc0d586290cca0d0c40a8ada84c7118c1b84245800a35cc0338f3100e2062c28c8463175e3ccc1df8370800b001479b807100ce3cc4000818b0a32118c1ab812d1e660ee4220812f825e086e0438e8a825f071c25585ab0e0904b61ed86a0800b01c40338f310002062c28c846307ca17b474581c70e12434c0028f3306861ccc38e8528800b019c79885ed1d16062c23180710a320f940e387070d8a1c24869870500d6024c255813f000a02a42028adb068a3cd4223878480cf00040338e8b025a04bc105cec700e2146423183cb174a1af43858f3e825f021c6b9412d8436019e024818b00e21464231812d095612a47998f3900ce071c38386c50152102c131406780e201240c5851908c61cd409c82790092028c0c58463199a332c667840d08163cdc79a90510a4a1b446b98029188a05c403383af0ffa2ed40ba85dc825b01240c58463025e1dfc364812d13c202a47998f37080a102c79a824504163b1a122c455031600042748f3908ea1c34243412f831601c428c84630e16071a096c33b0766113c1cb407188c601c41d78245025e3cc409682b703161194202841b1be6012435d8d7307d20f7c79d8f33067602a436390e91d19119612286d702590ade096824500020adc20d8392856f0adc6b9800100e209141ef8f33010e3a2c25583e91346275c544900f0382292a15bc0711be609140968453056e01c41d78463048a04b42298001091210147c982350a790ade1d78df308c62e9435c86c500023bec24484051f261f8411a85f51e4e46143ce412d825e3cc4000812d010e35cc0218071075e142435b8001025a021c6b980690e463cd2114c0ff1a7504b679a812f1e62091403883af1d1604b41ee83e91e6635cc255804316321e0c3608464825b3cd40978f3100e20ebc79d812d00b2014c02f8df31ae63bec2a68c2c825b) (ReplayFast.packedGroup 6 0x43c43828365080a102c6f9805107222b0c0c58235237e3b2c79380131e2e25a4790407180d20f2c8438086802b3ce400081b9002a115c3098f2100e23cc403d8d7300d20f2c480808680f7001472580711e62013479c81b90002005422b8613001a3cd403d8537013a026c76381a30dee37cc403840b219101ee0068f351e4216bc79880011e4e01ec1f482171df63a44395878d236a02ba03dcf270bce3cea038c0150356005403883bf092d01c60028e4b007e3ce400a807f220201a40dc800108ae184c82c8f20802b003479a80051c96118c0008f37002214846f980151ae600fc02483d100fe3cc435b86c10bd20174886879b1e4e05fc05f8f17052608d47908efb039e25a200ac0111be63cdc79c800d1e6a001472580711e6600547988407015201ea00acf370bca3cec1f3801480f7101c589401580220052038c001013606e422e80e504ee0ca202dc3af07860ee479880598d423cca00accab1be500460028e4b03260052006c0711be601ec0288059001a3cc420f83db1b610036044805900e237cc03d805100b63ce40068ec7000a392c2318001017a106c20f8f371e620f0c28d84a1019613743208011031a0ec2065c0051c9603e423187a5212a0634765405980e237cc03d805100b63ce40028e4b00023ccc2538059017a101420d841f1e6e3cc40f087711625016602d8f391e66129c03d80051c96003476380f908c6062c02c8f31025e3cdc065851b14ba0f9c79d87db0b060d5c610407b80b601ec79c405b800a392c0068ec701f201c46f98103083e3cc402d8d73031a163a02dc10300e237cc20f8f3108363cdc20280051c96016c79980a91625016e08180711be6016c05c80051c96107c79884a1009a106c79b83c3080a003476380f908c6049477d81271d9626fc37183e10eee3cec2a6836a824f00140c68e4a824b040c0388df300b602e420d8f37000244b487281c280b700140388df30206107c79880011c96003476380f9080a106c79b805b011202ea02dc0051c96128402683c308c6014402d8d731df62b9435c8773212a0dac24681268207001472581031e62003476380711be604940288d7307961782092c1031e6201c46f98001017a02260c580051c96003476380f908c63b2c36f8088820700340388df3000a00047b984df05b61ba2006c00d09d23ce2054c7750f32165a006c1251e6e01c46f983f508c6146c09d8103038e1c140068f31083e032c0548402801b146c23181c70e121b7c38280051c961a5c005800d047d04ee0388df3024a3cdc03d851b08860014725846303160e44202841f1e62013425083c308e61e643ba87a706d60d7c26e412580e237cc20d84e91e7204940c5839100f504960388df309d23ce420d84530806040e28e80051c96118c1a2834b1e623ccc25083b3094e1362038c0711e7209640028e4b0326005407c80890dbe040c38390a902f101c603d80051c96118c0c9851d002a071c09787091e6243a4410807081531eac3bc84430a363cd422c8f33094e0e742eb850680f700147258d73007e118c03d86b7218a05547458e8322e63b1a033c2351df6090479380a30bea09cc000828c802b0014725801501ee3a2c07c8066802b005479b80051c9601142318125068a032c0548d730d761ff42028235034e04ec03181ff06f6157c1f841a7800a392c02284631e6e049406580a91ae61aec20291fa827708d4051800102763c2c2fa40a9802a00047eb8f37024a00541a280a9080a015c1bd83e70e0502a679b8f33000a392c02280a90d9a1e6c2cb40cb8772032c7994125802a3cdc0028e4b008a118c0008f35081202a436386df024a069c6b9820b075e2222105c01508c6001472580451e6e3cd420481a71ae602a4366879b087e000423984b10da63f5c79941a787a21aea00acf371e620f0c79b8f3108c6001472589e10d8e1b7c2508ecb002a13b209dcd731df6118c33f8f2682070014725818d01f2118c0818ecb1ae604bc7984089800a392c07c8088825f0d1402b83e505ad040e0028e4b0d363cdc39083c71e723cc458b8f33077e1782044c6f502f101c68288f3280b320842698eca80233cdc38180111e6e0d0c02c86d11e6a01c480a904b0a8e117407180010bd23c9c044810306f20da42cd88e4820713f409d859281130d0c02e837b09fa149c1484071880a10241bd805d1be5016679b83d90e050126572917f102100460028e4b1e62013479b84a10786004474580f706ae10640c680491d8d00467988f370786001472584a1009a0d5c00884ff0a6219a40d3804989d23bbc79a401186ae3cc40028e4b094200440b989a1000a392c0008193031a37cc7638051017a13dc2748432802300147258463130625140c68ec6800b00140088f3100b23a2c07f80491e6e116c6a98d73048a04ba024c04900b23a2c07f80111e6200146a98d730796082a024c0491e661154038904b000a40a2038c001000a01c423d83931be61af438580591d1614642318f3f00cf3a0c763405980923ccc0088f31000a01c428c84630002022401a81011d8e019c0818d730086016479b85090d6e1af4862870b178e1c7423d83931e7e37ca02cc1031ae60044798844500b1040e04480491e66040c79b876100923ccc038835708ba3192081c089006a01248068f3280cf041408180350092)) (q (ReplayFast.packedGroup 6 0xd7e348881b065f0cbc42a4335927e174c49e432f86120bb457b8503065e0cd446f88db0966238a19ac33511ee23bc25988f2866b024c04b8324865f025404b88991146225c449863911a600a4457432d912618cc46943298126025c40f8817103a0c963fa831d8eae0c3e367813a8613091c3e4430581b2221a17ac0990126320c6fb42f1848e434216ec57304dd0b6e4e28ba103822fd216bd15b04e10b3601c88351a81098e0ac82628577143c06142b780c601541f6429b992219da056c29b01590ab60ea8b3c854f0d8c483426784ce0e52149c21501c62c8a13ccba30a55099e22e826b0b3e1fea12cc1d30261036606c82bb0346096426084b700b212f4188826595021744541426382c6358212ec6350c7228a20e9d0c703a5096606c8a7b0576068c3498259151a18f4327859f04a509662eb84c9152200a45444253899a0162122c3350bfa0c3a0e2c163038908fe036878484771f3480a83ce8453431c8f48270844328342588a08843736dc89a421188c20bd402c420b8b7a43ea081c3a9075600dc10840d9a042036408180d92042441a063cc2b182e12cc5f440518616031c25a8a83018e16d432d8050818f00640638c050cb616d43758b54818f0cbc2658a5d022a031a0ffce8f0ae63ad20f0c66115721d1c15341c38c7a0c2208dc0190c890326064811b023a26620d5cbcb034725540d18961096a255a0d1c1ff0386256c2e181a30fa2257a0d1c58b1156258c0d581e1034504b632c87b510061dbc3a6812c835718f40d541ff8386256c0ff837312c107862c58b388387255c0e18961096a25520e1c1c312c6261c0f041ff834609240f0c05912ae12cc4aa41c38346255c4aa84b300b20c440d5c5d712b9069e2598058834725644aa84b112ad061e52881c1135105fe01e86ba814b02942ce417980da12ba0b9c53f107105561f38266827717046724073875e12fa02cc875065a298c2cd863d00b22dec2e48a590a7e34fc4f586730ce242941a98ac1143a01cc50286211672297c23790fb1c5a38c408980a3035a267a02cc59b0eca150402c87f0825f18843b7860120d60d4c87082ac825b0a5c7428b0d20c2114466a412796da30e417e8bb2824b170434a41078502295a081c00d07f903f62f58ba681f331c4065cd2b076e349a05fcedd167502ee4a4835f128d02de22e91a4815f13f43c040a996f2420c134409d805e007446381f8811326d4156408793da158a03dc9ff13ca07b45134071930a2a8a033c2eb04e212ec05b82270071016e748804112f901662e586ad16f6436c031917680a30064437404d8502280a024c04906e6144c145804d058a256c0af816302b2395c6be89331d25013602885ad075e1694289804d00920a2c02d8067057e15ac0fd8f071afa010403f83050d6e00043bc85791efe01644bb4067857e05cc0898863141d016e02885ad075e16942b5851303f60a2c1f383e907c20afc7838f7d1f063dfc02789cb063a0cec701877b24462b0a028c513009a0a2c0284059896a29fa028c2bf1f09013600c8049851627ec0fd8bf7057e3c1a00ac5fb0599004e14c82a8802314745ae400d8bae174c552400b819e3592002c3bf095601f42d586b6800300540088df30026000403489c68003002c00a8f370a3e003479a84490132001472584630efa42d490e90d321e2062c0c68ec7009a0124798800b000a392c1a1800102aa3a2a000c001002a00446f980491e62017405d82350136041c1c58039030e0b1c16e81cb22863c82026c0151e6e3ccc1dc800d1e6a0cfc87480151e6e01644894049802600540088df300163cdc28f800d1e6a118c02489c68027002c00a8f370a3e003479a8449000a392c1d780131e62013419e840708e61e643ba8b0a8027004c07e8f3280270ebc00a80111be6002c79b851f001a3cd42318001067e014479884a712261dfc874870b0f32004c6904051801a3cd419f800b002a3cdc28f8449080e11cc3cc805921d2244a00ac0511e62003479a80051c96002c02d8ec7002a003479a809900a23cc4005844900e235cc0028e4b09420cf423183af07be138c7994015813211240388d731d06005202dc0f9031a1a5c44e921880b3129c005405180a21d3c6b98069001a3cd400584490132118c28e921c80a30014725818b0326216c6f9400b801a3cd4225800a802b001472584a1001a3cd42318e8b02de03dc84680511be5002e0068f3501320014725800b1e6200546f980450022016459381aa80b3002c7988f39075e016c6b983bf00b1016e00a8df300220014725800b1e623ce40068f3501322c5c799806f077a42d479d86c5042e019c252401580163cc479c8001199a00541d7805b1e6e115c493885b084e01ea00ac00d1e6a02640028e4b002a35cc034803f231900560058f311e720004666812d1e6601bc00a8f3708ae249c42d842707ca01ee179825d2032121200ac00d1e6a026423180010a421b6490e879b0027062c0bf86e88017003479a8099000a392c23184a100e235cc009800b00de3ccc0288df3002a01ec2038f3707be240a03dc00d1e6a0cf40028e4b009a418a028c40b0475004e0068f35013201c46b980051c96004c00a8df308163acc85a4015875e32aa009c0151e5e003479a809900e235cc19e80051c96128402684630efa42d439186df0eea) (q (ReplayFast.packedGroup 6 0x399c04b8fc301223ee419d815109420ecc27140918116014c7338889004632ac5c180912095025e0458023012e0e547dc409791123ec4049c3b300b1024600b843d1f62384c22c84551f7e3f04355833d13c21b0c3b683fb1ada08fc0494027804e024204ac2d716e9024e5bc80008123431c177887f07060cdc138402781b2068c0498027050e415c04881432156014c72780950132047404b8e53019102667228e5f0a9a2a8400d84d5099e11ec53e4095812a179473240958346047404a809780362a1204ac5cd016a0322013c09305de0cdc11480ef004d024e0d18093050e03bc7c285e91f81024e855805302be399a048c28720ae050c86140278bca2dda00fc61b1429005e00b801f0236005c316862b1195007e3f188810cb616d43cb8017802e0c144324017803e213c0498097002e0c3c37f4017802e02540498871195a215200fc01f004e22fc013802901b62832013c305012a024c00b8099004e23cc656811f0df9009e00b81c1012200a404c8017012a024c05987450e02009a059c029160e29f2048c017003e0c1447f81c1012224e204cc01f0166024449c8925096224b2048c099003e23b41758091110d02ce01488cf118a12c44654017802e20da04cc01f002e02644258029108a20fc00b84b11085026604c8095012602cc0148a0d01a629f2059c01f012a024c49280b30eb21c0465688be8167007c05940998382026206dc8b3096222da04cc017060a025404980991079034e37d87f4818b187412a409991621fd43ac8701195a23ca013ccad14f9007e2e98305003e005c04a8093012e211c47488fd1b221d6438081951425007e443801705d6007c01385d3126a024627b82472371009e2e981c1108d007e18285d311f9005e4438305003e005c01380c2802f005c04880270132024c04b8315018a034c44b88ed11820bf47b28e1705023e24139914e81a7009c04880c5012a024c04b80db115e235c17c831d0539031604a88d911fe23e446187dd0eb6201433e88f6802f025400b8503018a034c46c88c30fba1d4c3ea40d3804e005c28180c501a604ec42f40d3812a025c1968896818b009c04880d2802f024401380d3012e005c062809101b6236418a88c105fa3d9a06dc0270122031404b80db012a066431888d30351066647b8091004e031406d813b85f604ea06dc095012e226444b832d115d03160488027018a036c0cc88a70a0a228a0ccc0270122031406d8199147214144714199804e024406280db012a025c16887570f8a1b3c3ad86590332066a09dc095012e0b443ab86cf012604ea0cdc093012e04ec47e41998132025c2dd85b10be2198206dc0950126025c47f88af01b623b2062c091004e0bc444685050189036e18e82d081a7024c04b88ff115e23b419288be802f034c04880270c46024c39491e509d6078c31e8b6110fa005c0cc80db1bea15cc70a40db8cf623fc47682f911ad005e01382d90462079406788250122026404b8931002e159c19a8fcb01b5034e013819b0e52024404a809305b2209411880cf01c600dc0f2882d10fa2d840ce820104f615cc0698ddc84f7290c3948095040215cc76685e91d89080611881e50402025404c8093012e37947728931002e19ec2b3827a833b3b3c2b98ef28337025404b88831db2246c76b8091004e147c062c0950126025c47c89391472229c18e8d908123009c0c580c5012a025c33c863b0d16066c0ce8091071a220c76c80d31dae147c2858a7d12521ecc25b83588123024463441a9916217044364091812a025c0ce8027033606a444180d31dae06e4717863b012213ec15183510162039413b85e91da10a8e27286230c32025c04a82a30aea3b0c416887d16c215cc76941a98d1618ec1c6419d833613a4914419b804e1a2c31d80950132025c0cd838d1da9066e01381a90d16188c0cd819d05e906a6345863b0132024c04b838d1bfd009e01382f309f6484c0d486a501420b4c0d480a10ba6036e04a8097127a23a406d8a1285a7026404b827b927e3f2c4a041a985e6188c13d84fb004e0bcc0d4832905a6025404b890f127228e453e85bf0cb2364430f8f1c85e323dc49682fb11c5009e1798623004e09ee34582f081671fd445f4027861202e427d835f065e13ec05980b9012a026404b802706520d9c1b48ef51dae3ba413d8d19063203843784369812a025c237891911ba36443ad88050d4624321b3c0b906ce11bc48c82fb11b90d9e1798623012a025c76b8257049e434476f85e71dc6193477c432f92360f145584329812a025c47888d90b7e21b44584027804e140c19488fd0ba623fa194c329123216fc4a088bf1af6196c31090dc86530ca46bd85d30f1e4284468430986121a2c05c835f05a70cbc0c182d286bf24d42e9893885a7025404c8093012e345c3c7875105a623a447e8d9112810b4e04c80931a2e1e3c3e187510b7e025404b85d30b620b4c476432f92320ca62e9891486130674179862305eb091c33b401f803e0bcc18441999bf615cc712401f860a091c1af832f062221f427f86910132024c04b87c905da1dac295801f0332066c0d98e7b06520fa41ef84e91bfe3da417a401f89fe1a4429582ed06220d9c0cf8ac31bb2007c3e5832982da2024194894c86cf21f404a8093012e377c3948ddd0ae615bc6f283dd1bd5) (ReplayFast.packedGroup 6 0x42c2c7816d1d060402085c0f702fe3292072c0b701520f7463881611c7612840f486250c46262c4b082a1129902a605b80e507de019431286230b4a02a4161810b027205b2085c6250c0e181408540a98c4618942d286070c0a02a4085cc3d0b1102a6311862500ca16942b581fb046a007433786630cd6042c64782bf05860c7c0a883330b7202a4646410b8c4618940328db7003a19bc331818d058a042c8878332821718943118ca1094205844c6810b13150636032816d02ff18946db801d0cde198c31182bf22560cca072c0b7075e0194312862318c63184638833b1b6e16942b580e518aa05fc6298555094e1f2c637417f8c4a059c10d40e58c4a36dc0fd801d0cde19ac25585550736314c3bf821b0db635c4822815105ae2f1c0cb8c56816f016478d818d0c4a1154288904a80cb0194681808380c60074312866f0cd607ec28884950702109c16b406583d2189430386050c46317c0328d110b5a16941ee856b1a0a1624336866f0cc619ac041829b089e05841d64065803a33b42f586230c4a393c6278623003236bc516401d81ca007402c86250c4602dc2d4806518e203b4447808b1a4e008c1d483b31a5502de05b817e8373006c5fb417f81ca007431286070c0a188c2c088a902fe2dc4638417f81da022c0118a5481cb05fc00e80e51e3606d602c8baf0369039600e817f0da219b433581b901ca164a0dcc0b7003a01e402c862506f20f3a0dbc5ad1a6105fe00e8f1b003a01640bf83bf1a5505fe00e83d500b1032e03c817f019506d61ea83cb1a4d06be0218041196d063607c817f82fe0a24631417f876a0f0463040e591d610c205bc01d1e35009e312862316e10076013801d013e00bc04d8ef11f01020e02f8d48804f009c05b80830cda188c07283e90902275a072c6050cc6188c11486850177014455585d3155d02de05b82750c461894337866b0092476412540b78c0a181c8a28083004e189431185a50b120f8415f8d84810719b433780b703a6188c16181a3010606da05bc1310cda19bc33186230cd602dc161829a816f189431180ba8107317c336866f0cc619ac169815d035e0a6c07f8082804f014405b80e5228a188c4b0818d0cde198c0bf81b9004e0cc40da82d28373188c16141b785ea317a072c0b7031a06dc072862312c219b433184c3059506de303860501c6002c178418d8c4619b433180f1093904561618cb4816f02dc08a818c836716145f9418d831a06cc02882ef050a02dc0db88a9042906de02880b71a56181c30286230b0a33742b98aa6836702dc0d8c6250c4622a45f9418d80a20bea08ac0ed01e20fc2080c18d195d02de028830d063e054433686250c0e1814305866f0cc6188c3358abb020205fc14280b701ca0a1c0d88481022a14ac1ef81b705c205b42c08113187a092c1cf818b0366393c8ce8a4083670f7c1d78e3b18e2331c02781c4816f18141d180b705b106c61868151020205fc1428287036218943118e4f050e05fc14280e51576181c302860b0cde16045bc82e514822e3c8ce41b181ca19b430386050c1208042c081b3037206c427741b38c46182c3378d1d16f20b94675828d059232bc0d98d330cf62aba146cb9b0ba62e5a100c6050cc60802143c6050cc6080416c417f8c4a181c3028623230a468c14682ef00162fca080c3af0c4a188c06680d101da03c4074828705f22fdc6608c5918f204048fd8305081232f2080cc79174a1ae4362866b080a13d40bf89050316063c6458ca702022f72186c2fb1aea0c2631189d6860b188c53b42fb8fca451430386050cc6039413b800b0d0a0b6208dc78302350be63128fbb10a607ea169c2d3193d0bd6336866f0cc619ac0ae81570536433c64f42f18c0a198c31182770d0a1002177c6250c4621da16cc62308010b4e0ab8c5e85a32fdc64542a98cf601c2111c2fd052e088c15442a38bc648f20b2c7b50cc2200c0b2413b8122030a07dc61d0cc21d1c3da88030e9618bc29a815b107624ec74280fb0bbe054c256813a853b208c2ee427b8c42175c00b427384820a0a03aca8300ea0144555407593b616f4028922b0d16188c30e82730e861d1c83587bd0cc20e842fb865d06c615442e28a3f00ea29d2139ca1304e6047c4d54273942620ec515425580a2095431d8aaa84ab18ec31f85d1154d091e2e88a2a847f11c402c423199560c0c61d4229864e1262104c973091d0806186868483cb487c8168b2c83531cc40d48a8c83c728242588a0a82cb3a1422882970e8e1acc90f816520c106a62b684a2833b166c31e8b3880271d1c009419b8606223c2b4412d8c4a0e9200bc0170259066600b8cba832b005c38c4181802e2c9a0b2c01719a9050e00b8aee8277005c757411d802e1a6208dc0170db1041e00b878481b7005c35340d3802e41c2064c017218102d67d6855f1e2502ce08389fc8157212410440158cbe005204bc2bb0301024617687c8811f08e41208f0081070d0409840099956384c04780ef01da3f047c280b3016a020c04b81650122005c752806b1c261b447df843f081242d43c386c507f200240554097811e02d404180ed01de32ac73380971706384c73384a50d921c2c34d8fc0816b108c059cfb9011e03bc7e080998772016204bcf851c26024611a8241122e454478a408f811e022c44480531f62))))) (q (q (q (ReplayFast.packedGroup 6 0xec31281fb046a0194041866b0cda10ec31286230bd232146918c950a1a0ebc05f8051003d019600e8cfd18b631ec677836f02ed013e024856b008e009c00e801b19fa316c6588cc9039a013c68081a507a5006e0138083008e009c00d85e919b1006e024862300ca01042b580270c4a424c38b90ad0d8a1adc03f83af0b2a02dc2d68d31003605dc4758d2680cb009c2f48cc0809f01242b586250c4616b41d78065008e00742f48c5b1962013c664406f8c4a188c0374065808e009c6358cd91982013e11690928093009c00e86250c460122023c027003a18943118047009316945f9809f1a01011e03280270106013c05680b7008e0194013804900e502de01386250c460ebc2d68de08093188c3128049063e07ec2b585e91a523304020807f0d6e1afc3bc873b175a09cc6968bb1190901ce05680650ad6009c2f480731a5102b6032804f004e15e404fc5e91a61011e0328027008e020e2f48c6a808f019401380470bd234a2023c0650ad6009c31286070c0a188c2bf85ad075e011c03985e900c901ce3118d23089e0eb40a882c31a19011e00e866f0cd6011c1388bb10bd2330469680410ac201fa032c01d004e013c680857919e633f40398c7b00ca32c4013801d19fa316c67983bb00b20fb45d88cf7067e03e2039c01d1a0233f40328cb10c4a19bc311866b014609c4037c05117ed019600e86250c46011c6a482ad03f633bc01d8c7b046a02b2027c01d0bce009c2f28cfc808f018c6a44027808e009c032801d009e32c4677805b8a9a18943118b32809f179c023401980321662013c047004e0f5c2c581b0804f009c023c073008e11e41844047810601cc03280b700b6027c1f1804f008e0ebc03f86b70ef242b406583af212601bc0608cd0808f01940398047010602dc02d809f07c6013c05e81dd217902f605e86b712dd02f600e866f0cd609a41f183af0ef2032c05e8ce10182338a065c3af197232dc060c33b019502f63bc8069075e00740e780bd19e633bc19d8d87023a12ac07a912b193902f61d786250c4608dc03f86bf0e760a0c18f8048813f0ebc66383ef1a56010403f86b70ef22eb41678d2e80b702dc0418073075e011c032801d07ba0f5c6808cc7009e01fc35b86b9218a42b4362909319ba027c675805b017a16bc697409f84fa331c00e8d010cde19ac0ee809f01d609c46448e5b23c2063c657409f813e242c376880d1a6632941318b21195d02f600e83dd1a022f4c49784050fc2322205bc08300e60ebc0238065003a19b433786630cd615ac05b83dd07ae38ec027807f0d721dcc5b091f11a5e008c19c80c1023212841b284050816322407580bd1bb221e43098268818334bc3368609239640a40a8818b0ca232240cb84f28037331c00e8d010c4a19bc311866b04e232240248bf7003610143f040b780e603041f7856b008e0c2423d8bab12ce02da060c56b01c9020e63886250c0e1814311884100e6019462c801d0c4a19bc311866b061211ec62f8b7904d206e415f407380ca189431185ad18e2331c0da807280df424c6694047810615ac03286230182011c1d7806f18b2331c65c806907c6013c65b8101198a042c35b8779175a361c65e84ab1936275c23d86368217188c03e815102290406226811b104101be080804718e2020c0608c6307c6318419d806f075e15ac227811b0731040602383af01820074312866f0cc6188c020810119e6345403f86bf0e760ccc0854101808201a402383af00fe1adc227810681f301041d7856b12de1adc3bc80cb889e0e62023c0c100ca0164065805900ca0074312807318b6318c03783b318c20de420b8427080a319c6288447008e090438a407380b20074312866f0c4619ac1e583bf1a3e33cc1bc8427080a09c463f8241151e054403940cb98b20efc65c40c180ca0304312862307ba16b2060cc71036a0f5c71d8309198e01041d7807f0d7e1cec35e87a90e1619b433786630cd6146423d80c1023212840b0830b09b903060898041003a340468e866f0cc60ccc06040838106198c065866d0a55032e04180650196040424140cb80ca0074312866f0c4619ac065827101d6109c09180590916168c22a80f88247020c03281018c4a188c1d785a518e2331c699804108a20602065c08300ca189431185a50cc618143438625198e34741548d32810700740728d0118e2019468e8083009e189433786630c460ccc06581010d7e1cec085c6f3046a0122080c07f075e090a065cd2b0196113c0c040e58c4a188c2d240c182c6189431183210246072452482730316146426380c113ba0b6c24d854b131103066898c7d02461bcc0c582350181013e0d78c61009e3162041c6250c46405c04183e30b45020e0328cc71a3a34ac6388041003a340433686250cde198c3358083088e34bc5d88345082e3224824813d0231020e63883bf030101960418064816f25c46a340a99d0605b2032c06502fe02a4089816d016d02a605486250c462fcc054858b0c0e18142c0801d0c4a30f42f38c8e816f019405b80e50202057c62941018c4a086a072c163016f1894311896105822642054c0b7075e19b433786630cd602a41ee8e3b18e2010c072811900fe1adc856810100d22d843918d2e8203189461e8cdd0ad6081c0e586da81cb039405b80a900ca0f7471d811318e2) (ReplayFast.packedGroup 6 0x2c016853f16de0a2c3f281af23d62e12005c0d900a200b429f863d0ad6152473f828b0fca172c69f800b014a44ec6a7857d04860062016c0d9005a05643f2878a805b014406c81591cfe00946af8b6f01da0a2c3f287bf04ee394455e8e6d0ade027c1ba802d11a9027e5c286150c1a027c1f5415981b205640cd85cb0515056606c8e7f1a9e06bc0cc8e730fca47f2098c13114fa01443b5802a826303640818a490c4228840988224805700ac4d040ab81b202aa0a3c0d9028d055606c8a4a828f054415e80008207078c05940f98abe03e480481fa816728344ff8051029a1a4421a81030ed602cc30f8633028e0ba44e886b4829b175c508414780a21a44530410393fe0bf405ac0d9140502ce01589ae80030144000902102b61c9c0064095808201f2000c05101b202cc31e87a30ca619943348001195602540a6805101b202cc3d180010c7a194c3328669012a3c4c439828b171208a47c14095812a07ea000c051016640746c981b11f6a15e400081ad1f5a1e8c2b581590eba466c789805d2126384485686b7085102ce05980b502ba364a05ac05101b202cc81081030002051c78980b507560ea40708849006a053c26b414781660eac06891cc816b32ac7088d0b1a1e02d40768f830bce081205ac0b30d02022a059cfb50362364c6558051034a06c46c980932042384406c8fc11f5a0d3c7c18d0b1a1e169c05a855f05ba00040a38155001a02ca0aec1ad202a3eb20acc15902ba364a0acc15902be3a8c4998e6482bb01e40a8815d158e448c7324227906a089c488415b950e2a4403b84b1153501de5338051049229e40ad8aa304ba0c445548077150d097654381a71521056e028824914f21a4421a8aa90b7e2a1c5488a2f04ba12445338aad0a76056c50b424980a22a1c5488249034d097e2df85bd169d00ae01580d91492070453e419d82fe29f2015c029150e2824015805114fe0674405402b81b229240158a2081b3036402842598aae04b2125c9e703da28ea031c41100c509160248a1084871d8c360896e84832b2c241423d9492292c2588a4c82ef05dc511423b8476024c0d68d988477365c0d88fc4847300343468aa8846f362c0d881ad1f4240547cf4091834e2a22041c0510122020c241422d9afa06b47be422982fe1fa210dc9a7149e0704549420d80a2408406c8c2702fe0bfa100d1f1022107867f681b11b650586028864f0c7a05820e9c48302210196815806481bf037c83c40bb8fae1dbc3de879f0489014605d80510a32275a028c02900a1036e3b480db03ba0834442405b80b6120a0e2c3530c0106be6a78e7f035e39da047cd390362023a084c363038901960848064838b18740f041b99452163451341b7809228a200ec83b05fa007203ec3af00f906d61d7917480330ebc00c41b3875e0e5a02cc35500b106c61df8058835f0f0402c41ad879601620d2c3bd00b106661e68058831b0f2402c418187a201620bfc4b900b1002e06f800a81af00a406b406b80d60662005c0d50015054e0a9825e82f71874397414b8b7a3422047c14b011e37f411b8e04811f023c11e4177944212c4512416b94962a4417e8a2282cb0fac3fc805882c308ec02c410b82160e9a0a5cf011bda08e4784405180a22a6209ecb7904261ec461f409599560c0c04a4089a43e40b40444139a43e40b455b413382f60162098c5b51505048e1ae8058818303041bf411da1f62882026c1ed0099046e4568a1b149e280c1bb8a50823305ac7f1411582da20243a441118fda0fb402c410d8ce2218200dc01b081d042e00d871e8203006c15940fb80361a2207cc01b0691039600d87ae81b7006c08640cb80362f12060c01b105502fe00d8bea817b006c42b40b780362c92057c01b053d02b600d87c6813f006c1a340838036401203fc01b20f901ce00d903480df006c33b406580361862031c22b21f601ea02dc59308aa2b22027c8f501b500ae2de86590c4200aa024c59100b1011e236805880770d8402c402b81f6059200fc01b015d007639f87670055006e00d801f0cda19bc12c801d0cc6188c24e401f803600ec336866302d6011c00ec01f003a006c33686250cde198c311866b07d20f7c4548bf31a56329469e8118803f007400d866d0cc6007c1f480478a620c2200fc01b0296007400d86250c0e181431181691a220c245f990cb003d007600d801d0cde19ac02488a1008d012678c801a808f006c655801b0076011c0b5805900a219b43378623035a0124027806f18f2064c45c8554809f00746458c8f0482000a024c0590c462b542598adc808f014401d801b003a19b4312866f0c4619ac1c1908d102609c44a482d1003605ac098403b80760c2201fcaff0a5e241201dc01f0036189430386050c4600ec1f483df1a2206cc00d803b07d234441f28d030222016c65a403b8c4a188c4a140278786016200fc66d0cc614c200dc047003a189431180490ad6007c00d8c5b19be332487790ad0d6e009c1d785950b5a3402013c01d0c4a0abc03f9175196200ec01f81511b6e04cc647401b8c46007c024856b008e009c00e86250cde19ac00d81fb1b6e08d413680210396013c2f48cd9040e441485687390d6e0a0c18f8063075e16540db406380fe45d401f815102662e42027c0270105007e0279153004e075c24a806300be)) (q (ReplayFast.packedGroup 6 0x1a470d8c3d016e3c34020807d0d6e041c39184511f3213947cd40239dfe386c786401381b201442cf85a10b16001400980230b0e1d9c3e785ef0b7a293c54e83230bae0bdc634815a8047284450785bd0a2a38d2009c0d90002004c38786b922320252009c0d9039a01042c58005002607cc11a828b0249004e0e685bd0082162c00280130b7a17bc3e7873f0c3a494c6f7401381b207c411a828b0d2900160288005002601040e6896f0d6e1ae4856870f0046168401680d90016000415e8167009a424c0368ca30bb20322016c0d903e608d4289402381b20014009804112de1adc85690930ad601e400082bd02a21e2c21e81428027036402880790002004c28c869100520c4403b80b30cb204c415e8151103606d41ab86bd0e161abc2d08d6b165e071a009c0050016004c0ad810301b208f40bb801f85462c32009c05100f2000431d868b11561cdc2d0859f00261b6c01181d902020442009ccc31d1245b44a585bd1b5e05ec508400580a209fc005801f002601840028033006e11f45ee81510ed606d435e870b005a22ac0ad8659020602040ee80430386199425d8acf00c5010e028800b003e004c030800500662f7423e81510ed606d435e870b006e00b4455808102b6040c0c5805f008502060c58eff0c861c847a080ab1ead017e0ad8659027a0a6407e40439eb23c7c3d886431fb100b602880d906a609fc2c585a10b3e0e04418851307ee104408d82810a9e27da002c0510016004c00f802d0b3e0f64109806100023bfc7a6804112de1adc862804302a2059c74784ab027e001407a8447109a3d42016c0510016004c030801f04fe01e4000802d1dfe0374020896f0d6e1af4862870b008605440b388ab07e23a3c0ad8343020604c401c80f5021e461c04284b10391010e0d1880101fe055c747402d84260144005806100f218f485d83f101aa0d0c2bd80ad0071004e03c83f300a2007c0098079001600042cf811104263d2477f804312de1ae4362802d02ce3a3c02f90291ad2032202fc0510002059c74780430c9a062c094812b23c220cc34f8df90502026c0cf81970342032436a803900de112c2ea834b04ae0202016c1630345004e0288079001611f41f9859f0066008409a81110002059c0a8801f036a1ae435e86c50e1e1c2c149858b0316072c01b8033005e00840058f491dfe336c74780431302478432190ff1bf21ac40cb81f103e61b5406282cd0025007e02880790016017c00f802d187a14446db8f49026a0fcc088818b0b3e11d41358f56805b014403c85a107e5007e005800104fe007c01185e71eb1008e028864b0c9a45bc2d080cb03b203e45a9401f80a2075461e91110b9615646d6863d025a02b4179809d06e9002e028801f0032002c2cf8238803f014400f80190016167c2d080010c963eec2888db7011639440168d4f07c20f9c0578e771ce602ec3bd88211cfa139473c8023013e1b0a05dc051003e006400585a10b3e022c728802d1a9e14446db80010c963eec05786c5004639e4272922880470144000801f0032002c2cf808b1ca200b46a783e11cee0f9c739833b004608d422384930006431c1c481511c6e12ac47381b2813f014400c800b0b3e007c0458e510b4200b46a7805503fa075c72a800107ce39cc1f08e770a2236dc3258fbb015e1de44108e7d09ca39e4223817881171a3c028402d803e008c11a800100160064045809f005a395204fc0510b4214442cf864d0c96075c0fe8683056d022e0b181b4805b074435b910d215a087c2e88206803f00b400f815a805b014400c800b1c92008c11a859f192e00b46a7804112de1adc35c90ad0e1e01b43c98e5080db01040e685231d92082c0f9402d80a200640058e490b3e0f841f38e771ce600b46088e50805b1e4c028401f80a20064005859f0b42007c2eb8a9c803f014400c800b0262040c011859f000219342c58c93192e16f405d85d7003e2a542588a8c803f29cc729801f1381008e06c80510032002c2cf85a10516397428981fb1c9222b414089f713c61b5492880290d19002e028800b1156056a005c05101b2040c09886791cfe006464b800100462ce4188860d057a1dac0058e5d0bd600b409781b8805b036414b801d10ba2672005c0d91cfe0064000800b228a1f9470d81b90a8a1e2c7288e6d02d20ac471b402381b2008c0168e7d0a0a040c526805d84462892016c0d90cf239fc06f84130522179c72e402380a239fc455815b02060364525801d1445006600c8e7f005a39dc0d88d4f004632ac001834f1cba324c64b80571ca20c1c16e8e4880af014418080cf00ae06ec10a859b10cd00b6011901500a2036400c8e7f0af239442cd856b004600b46a783431926325c1bf91f906f201747248405000609bc8498e5d0e2e0a2c36282350fcd00b618080d123d5008e0288001003239fc73980931cee06b46a781411ca200b472e8cab000601b4325802301160d341a58e79123e1c8c22586c308d61f8411a80bf1c91022e73981ad1a9e022c0688093209639da011c02d1cba006473f8e73035a353c6558003012639dc0a08e511926325c01180551c920644137402d81b239cc00c8e7f035a353c0498e770fee008c3f2904a8033006401685e71cba03643f291ea805b069473b4019831a39ca005c051005a18f429f858101b2) (ReplayFast.packedGroup 6 0xbc0198021052a034401b810480ff01fc05585cd003a01e40fd807f0156173406780c1045e0074095808500f200bc0198021052a079c0be8579011e03cc2178110811f033c0758425011e050c11d40c180fe0214339802f0066008414a80d1006e20d416f81dd020902ae042807f003a01e401b802f004202ac11385ce8157007403c803700420df40058085047602ac0cc4085810a04a4055c01d00f200dc010837d0052002c0e94085834204a406b807f0166199402180cd010901fe06880372096007403c8867022201fc0558129047603040cc408f96f2420404740c18252185c017803300420a5406880cf006e04045bc816305ce19a433a84eb09ce14ac12040ab8222033406780c9005204b4241817d01ca02160198021026a003e0a7800e80ff00bc0198021052a02cc068803700fe0412030c19904750076059802f0066008414a80d1006e412c2bf401783c2060404c8daa801703448054007810a05e43988a88800b002c00080050232018481480070182005c0b080bf0156044400e8395020d0306030800b000a03140148a6113660072055d02904b21c92003c69d000d0186002815d00c202460488a7c80c30014262817f14f5001e2d980050002002c08c866502c202ac03c80d302a201840ad8131038a001a030c5b3000a000400581190cca0584055807901a602fc2c5806101be030417b850d035e1ac42e68b1a81833494081811c80c301843e980c10269040e0028d25098a43ec51240c186f2035c06040d3800a22f450640ab800a000400581190cca058405580d302062822069c0ab000a000400581190cca058406981038b4e1c4c2e5806d098a06ec7c840d38b66001451090fb0e263492055c0050002002c08c866502c200942c585b30a1a172c0368ab500ba048c4f781bf0249017650f81eb14e900962e485a6803b00040058005023204440ad8025003a0574062816106ae40a44b28079000d00961298130803b056c00280010016046400b8161003a001e00081190222169c2b58579004a368c7a485db01a6001c0ca4025800204640d68d770bb6034c0e581cd0db635ba00ec15b037a003200bc0c902b6001409884c5135900160008005003a005c06280c90196056c0128db4802f0074087815b00ba02ac02f811b020626545308d6b0bae018c00b8a288157046c357835680bb043c0ad810301b202ac02e8a8882cf16fc53740ab82b604c400e80050016000426484b10346059c0b58d5d1b3a07240558db2821f00a4002801d18da043c4a581770b7a43ec1108a0a839312a428e8a88803b007400540d981b208f20e3c0d9043505ae06c816a822b036408a4051853a014209dc13b00a1005600a8050838703643f441bf81b20fda0dec43500a106ee06c893683732ce4028412781b2049a0c3c0d9030d003e06c800e81af035c028417382e601420dac0d910b105f606c817d00a106ce3b28050835f03642e341a181b21b820cfc0d90fc9066e352805083330364495419781b225aa0c8c7a300a1063e06c8af082f703643b4417981b206fa0bac0d905fd058e06c831a82bb1dac028415981b221a20abd0db00a1051e06c8174828703648de414181b206f209fc0d90ac904f65bd8050825f2df4028412da0420142095c0d9165100c606c8030825303642a9411b86220142087c98700a1041e9148050820b20b40284101a3ee014207fc6ad00a103f606c90d881f322ac02840f581b2398a06fcc6900a1037632b805081b7407402840d5a0460142065c64d00a103263458050818b1a4402840bf8c96014205dc64900a102de3238050816718f402840af81b22eea053c0d91375027e06c8bbe813b0364527409b81b2292204ac0d9148d022e06c899c810b036418a408181b20c4a03ec0d914a501e62cd805080ef167c028407181b22d02036c0d9051501a606c8a4c80c70364528405f8b420142026c65500a1010e3298050808303644f4403d81b22cfa016c0d91655008e06c8a30803b000406c8ea88027036415e400581b2000415e80510026001403c83f107e60d0c01181510002002c0b388ab006a00b40ad8103003a0144348826706ad00d606c8532805b3d6475e919f1fb1001606c80510046004c0028079001600047ce8f2d1156056c0a381a302ce0fcc1f88e990686467c7c588490ff61a44012c103003b03640bb801d0479008e00980050016008c02880d900f2386c819863d0066077c32786650cd20a2c06d83f28047014406c8079000222ac15e802502ce008c74c402580a2036431e88ab1f3a009467d864f0cca19a41f983f100c20d0c2bd80ad007207540ef80db159e3c34456841100e2254403d4023840636b4011815b0bb60322009c0050016004c02880d90b3e1684000864d0c960af40a88167005a3cb474787e5051600f40658023008201f435b86b9218a1b14021803501ea461c25591f11e99010e02880010c9a01e40218d3b033e0684130806e8087014411a859f1bf2029c0c5902917ba080201ec0d91e5a0a2c11a81050086096c6fc803d1ae201f40c58edc80870364796828b046a01a4011804100fa1adc35c9101221a1b140268f250086073c3f582c72285013611a824f04a209346fc806f014e063c2708ecc80873d0411a8f25039e416410e8ecd09ce11447ab402d80a2167c2d080010c96))) (q (q (ReplayFast.packedGroup 6 0x144407c85cd1ca602e40c486db012e00d416b40138a7e02cc05680a502da05140324011839a013a007c0e301c2020406f400d8ba628aa000c0cb0001002e05f80008013004c00040059c1e27fa001d1cd1c721fc437c8055000600e2000c00b0166036c03b8043018a00140cf818f0012000400791eb0421002e00680108013067c00d40058166036c03b8043018a00740028cab025a002c01080090132005c3c4800080431b4423b40179956026404981a500023ec47d78f7d01de085c253848b0386114c086835a801300140058fa9004e0634000800908d2014c73080491b01002e3a780010a420242002c00500922a342e88466800b02cc02186670cca002c02d80010bd20012005c0b3008606440058b11025a08440008b1f03b6002c334866502b600742138271004206c46ca80171af900867bf80171f6d007611f84830001006e0768303195606d200cc15b0a0a2a5200bc1c30a0a06ea008c12d02b5003e01381811b19002e0058d8f035a3ea2005c09303623632003c09b144228d40df8d5a800b00040c08d7c8007003c00280ef000e005c00180190326002c0228021002241fc0a880cd23820074024801b004a03dc57f81530dce1314046401b83260004065803707fe416c02b8079080a107401f81ff1351003e01b80d120960014077800301ce001c1638017003200cc0668037004200bc41a801d009247046ed8aff0dce42a47ea8de90022388c0498e1f07fe157c02b886b03ce006c07a8e188007033400280e701de001c00b91c1003a002c007800301321484024815f1bae283453e8f2315fd005e019800501de008400e8135002e04a415d400f806600140778007006e00840178835003a00f42908a7d04a6012404c80270022039c02683ff20b6157c435840520fe015c0b781e7019610740078e3303262692007c20f007e003c07a8e40809b3ab40a98e6e807b001400380ef003a004407380ed004e026429082f7006600840248a0d14fa094c15d8135009a00f402c80571cdd00f601e8a7c800f033c0be8006807b013402c8e591c9a0c84158803c80b3054c08f896d1c0a45048df404d9d5a375c719905b080a225200dc00501ce03b4077801b1bf238246ed82b10642026c262803c803700140778019004241fc0a8801b0093069c0ce401b808a064c00280ed01de072c00d840520b600944b680f700d6434c02c8709237e3e42012ceb501263ac200dc03f112a3a6426283210135003e007801b0a42225200dc0991cd1003e04c8e14800f033406780810022001407780d1006e001c03c83ff2096003c09f81a702e9003e00d8fcd01263f22003c005004241fc007816901de034401b83a7000e007627b812e8037009c04c8fc4800f033c06880cd0102145c0038c27098a04fa007c005004241fc07780d1019a00dc019904b029e05bc09a815d0a2e003a008c01b01f2001407380ef01a203340678037004241fc0b48129002200741d3821502ca0ffc82d85710b9200945308084804b03e40948667017610dc03984e500c1004600e80f900360014010907f025200dc0178227106a05a407780d1019a033c1d3821502ca0ffc82d85710b92065c09d866914c2145c0d480250022012412281b715d22d2406382fd21f6026c08f80a6804b2a6c2eb8126803703e400280ef01a2033406780370066037406a804d2096145c33286690c2205940a783ff231e058c0074017823204b2007c12d210a08340034005801e01fc2d3800501a200dc03f83a7006600bc010886b00ce044407580170ace006c0c18c448037019c010802f006621ac00b856700fe001400780d1006e0e9c0888025090600a433980cd026a04a401b8033004220bc05480b0802f01fc002800f00ce034401b83a70222023c2a18021006615740418135003602ac01b8021005e00140eb80cd09ee14ac00b800f05ce139c03980bf1b0a09e408a822c815700a4094401b80ce034401b807f074e0444007855d090613e41208543004202ac12a810709ca006a055c07f01a2019c01b83a70222003c2ae848309f2090405580cd017e361414740ab806e008400281d7005e26f4275812905cd023e010802f006621ac06886650cce19a406280b70ace090482e84eb1379019e010802f0066003c00b8005006e416c2af855b011e11fc05580cb00ce030c10481a304a600aa055c033019a02ac058c149002606aa055c0330042001482d808f08fe039409a80cd139d023e82d8017019a00cc079808f1a7610b409789cf0281005e007800501a200dc03f83a701e203a408888670abe156c03682eb2485003e03f80370266416c00b8abd004200cc00280cd0b9204ec09a80ab001e0352055c033002e00840028abd005e03e406787f3006e20d43348196800b01fc00280f901a2033c8428037074e0334019814f042a02ac042c51700c306640d4401780fe00dc4338132800b033c0be80cd019e0204068803700fe0e9c01980ab00c2053c28b808502da001c00b81130a3e0012047c0a1016201b40794061811e02ac2418021006600dc06880cd019e020403f83a7029e145c042817102da032c09a80fb0a0204dc27882cf00c102ae06280d1006e01fc1d380ab019a033c04080d1006e01fc1d3847f20b60182055ca6120b60442047c07f0b4d021600982371796051a03fc07f03be) (ReplayFast.packedGroup 5 0xa403480050bee131400a805f0139000e01480130012000c0078a0d003a00b4018c5b5152d00760148a0d0336059c00e402d800a009632d8a96801f000c007819b004a07044cc40258006003c0cd802b0026002414b81c1098a01dc02f81871e06269a007c00f005600942588a6c804b16fc0e08999000a196c4d5400f8006004c0048025005a003c00182f30052004c00480010016281c0f28a33003a1cf439f85b31ad61d443b3806f1ac6017c03c8ff70abe120c085821904620442016c9950b1616fc00e8a090e821dbc3dd82a7004f283c02f84c4804b000c17980130012162c598801d1412281c2378a130042283c03c85d1142100861b18415014613ec909401d9b5e00042fb865b002a13ec3af8a9e800700a44ca800900da000c36a89f2800701441408cb30c0607ec678805f035a000c62e40138656004a00dc08b017a0252009c01313fd006681d8a1100ee00ea009c0090b16004c03c82471451004e0c28a268013006c32c802103d200740128009000a16f42e08019144e004c4f240198036196401081e9003a002400285bd004a007c00b80130139002600e801b004207a4004801f005d005e31080410466487a004c009004e030c00e8a2100120bb407c8031004a009c00d802103d219640098017144e35ac0848a1e800b00ac310866104561d1c90f800480270024175803280130074310801b004207a432c80090cc20b8c3a3921f1431002600e801b004207a42de85b5001200b400f80ae80130064004803705e616cc0bd85bf0072007401081e90142004c01a81e4805b16f400c8039006e007412f807105aa2cd2009c0a10025006601c8027003a006c01081e90cb203e40fd86f91c72006401685c1027200d4059853f010e07e40ea8ba8805b188433082e30e8e487c09c85dd0059006631086590b6619943da8803037a006201cc159003500de00d8159004207a400e80890036196431087470cc216d439f87670bc60c8c03e40358036196400e86210e8e19842da873f0ece178c19180fc8033175c2fc8a8d003241ca019c0210012172c07f815702f60d0c019801383ee172c07f815706860dec00981f480671cb40d940218042009e0dc80b3004b03e411c4021803600840128027003a00cc0b980a10bae2e2c13d85d3013d00ce012801d0036214413d802f8ba601f2013c01b0a5a189c31080250042006c13d80c3008201f444f8022804b003400d40218042006c51289a514fa283408f865921f616cc2de85b5038e04f43d04021805600740108025004e12c44dc4027803609ec2da89aa804b022c010c1c10962055200ec52d003703e40ad40178012)) (q (ReplayFast.packedGroup 4 0x174454b400b80f20992000c0090002002c0158a7f017a29ac541858b0fa2174415580771501002e005801300520024006819b134a26ac2e884c500ee26a2006c0090b16287c538805d14de29d414b84c50fa201dc24f88cd14e5002e00480030026162c00a81ef06c618043e88113054a045c00590df1355002e5f380290012162c1b180030002002c3da85b711361d2c2f98539001a0ae400888a505690036512800d14510056014894a8027047c0098a270ffe43ea009c02902ee00a408f818b21f6196c03a400f800a00a406c400d80ee1312002c005005e056a002c003000a00340ad400582b6265417e82970cb2177413d85d7000a41842f1838e800b16f417e81cd0bc6424c19187170ece1c3c39f81f3009620ea001c0130006056c002801f0006056c32c80090b1628240078a0f0bae0062007c00302b6002403c814c800b02d404d800302b619640098297000a003c42e40058006056c32c8013002e08d404d80090002162c00d8005013a0d8c15385d70f82018c3a38077238a011c090841520ea052a002c01d0011000e00980090002000c002808b002a00a403480b505c6008c06b809508de0bb404d858b003a008404e401d80f2018c2e8807c802b02d432f85bf0036005a002c00300120014007c5b500f9001604d80b50316) (q (ReplayFast.packedGroup 3 0xec03b887b142100162de8029141a28242c584c500ee28443a08a64800714b4000c009000a00a400085bd0006017c4a540038002214400480050052000400584c500610006007800500522654001800900020034003801100ee017c03d85ff0026197412580d70382265a009c051062e43ec4fb89f51192127c1b64011932a001c0148995098a27cc0128050800f00ac06b8006801b2654002800100da00a400180090b160044009848d037e29ac53f846f00be0032009c02900060024262805f0daa07b44a5401180da000c004858b171229bc0dd805f008e00362418694800300a4004800100be01e400584c5152a) (ReplayFast.packedGroup 0 0x900022824001815b005228340138a09000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31656 : (runProg 6 (evenMask 217) (s31656,get4 s31656 0) p31656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h23 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h106 h107 h109 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u45 := (R u109 Z2295 109)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u109 Z1902 109),(R (R Z5754 u106 106) u107 107),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u56 Z1197 56),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2074,Z6077,Z2074,Z2074⟩,⟨Z3247,Z7181,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z418 65),Z4469,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5367 u90 90),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u126 Z2394 126),Z6526,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z7505,Z3456,Z3456⟩⟩,⟨⟨Z631,(R Z4839 u106 106),Z631,Z631⟩,⟨(R Z1763 u106 106),Z5514,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2661 u119 119),Z6832,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3649,(R Z7691 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1047 u23 23),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1960,(R Z5797 u107 107),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7016,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2151 44),Z6202,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,(R Z7251 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z460,(R (R Z4574 u106 106) u117 117),Z460,Z460⟩,⟨(R u16 Z1614 16),(R (R Z5404 u90 90) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u44 (R u16 Z2472 16) 44),Z6606,(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,⟨Z3517,(R Z7568 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z696,(R (R (R Z4911 u20 20) u84 84) u106 106),Z696,Z696⟩,⟨Z1792,Z5606,Z1792,Z1792⟩,⟨Z2706,Z6857,Z2706,Z2706⟩,⟨Z3713,(R Z7734 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5113 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨Z297,(R Z4315 u91 91),Z297,Z297⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5254 u117 117),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2251 44),Z6382,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨(R Z518 u15 15),(R Z4719 u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1680,(R Z5437 u91 91),Z1680,Z1680⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7600,Z3566,Z3566⟩⟩,⟨⟨(R u16 Z774 16),(R Z4998 u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1828,Z5646,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6889,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3783,(R Z7761 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4136 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R (R Z5132 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7130 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4384 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1496 u125 125),(R Z5294 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2328 109),Z6462,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R Z7356 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4766 u20 20) u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1726,(R (R Z5474 u91 91) u107 107),Z1726,Z1726⟩,⟨Z2607,Z6762,Z2607,Z2607⟩,⟨Z3610,(R Z7646 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R Z5053 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1854,Z5693,Z1854,Z1854⟩,⟨(R u55 (R Z2851 u23 23) 55),(R Z6922 u28 28),(R u55 (R Z2851 u23 23) 55),(R u55 (R Z2851 u23 23) 55)⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1928,(R Z5768 u106 106),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6987,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z189,(R (R Z4184 u20 20) u84 84),Z189,Z189⟩,⟨(R Z1229 u84 84),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),Z6094,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7210,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4487,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1582,(R (R Z5377 u90 90) u106 106),Z1582,Z1582⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z6546 u28 28),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨Z646,(R Z4861 u106 106),Z646,Z646⟩,⟨Z1770,Z5525,Z1770,Z1770⟩,⟨(R Z2665 u119 119),Z6837,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3665,Z7699,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4016 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1060,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1060,Z1060⟩,⟨Z1965,(R (R Z5807 u107 107) u117 117),Z1965,Z1965⟩,⟨(R u57 Z3020 57),Z7025,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z269 u8 8),Z4231,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5186 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2196 44),Z6269,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3326,Z7259,Z3326,Z3326⟩⟩,⟨⟨Z467,(R Z4595 u107 107),Z467,Z467⟩,⟨Z1639,(R Z5417 u90 90),Z1639,Z1639⟩,⟨(R (R Z2502 u80 80) u108 108),Z6634,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3524,Z7581,Z3524,Z3524⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4916 u20 20) u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1815 u107 107),(R Z5615 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2716 u84 84),Z6864,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3729,(R Z7741 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5865 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3104,Z7090,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4334 u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z5264 u117 117),Z1461,Z1461⟩,⟨(R u44 Z2255 44),Z6406,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3376,Z7325,Z3376,Z3376⟩⟩,⟨⟨(R Z541 u107 107),Z4749,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1695 65),(R (R Z5450 u91 91) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3572,Z7607,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R (R Z783 u8 8) u15 15) 16),(R Z5014 u106 106),(R u16 (R (R Z783 u8 8) u15 15) 16),(R u16 (R (R Z783 u8 8) u15 15) 16)⟩,⟨(R u44 Z1832 44),Z5658,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u126 Z2815 126),Z6893,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3809,Z7771,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R (R Z5137 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u56 Z2036 56),Z6007,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3203 126),Z7138,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4407 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1530 126),(R Z5303 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2336 109),Z6471,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3425,Z7365,Z3425,Z3425⟩⟩,⟨⟨Z580,(R Z4780 u117 117),Z580,Z580⟩,⟨Z1736,(R (R Z5480 u91 91) u107 107),Z1736,Z1736⟩,⟨Z2612,Z6795,Z2612,Z2612⟩,⟨Z3616,Z7660,Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R Z5060 u20 20) u84 84),Z864,Z864⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨(R u56 (R u55 Z2888 55) 56),Z6927,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,⟨Z3862,Z7818,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u46 46),(R Z5773 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2957 121),(R Z6996 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,(R Z4190 u90 90),Z194,Z194⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z6130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),Z7232,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨Z1595,(R (R Z5383 u90 90) u107 107),Z1595,Z1595⟩,⟨Z2435,(R Z6562 u28 28),Z2435,Z2435⟩,⟨Z3491,(R Z7525 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z657,(R Z4870 u107 107),Z657,Z657⟩,⟨Z1777,(R Z5558 u107 107),Z1777,Z1777⟩,⟨(R u56 Z2672 56),(R Z6842 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3675,Z7707,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u117 117),(R (R Z5102 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1971,(R Z5816 u107 107),Z1971,Z1971⟩,⟨(R u57 Z3030 57),Z7044,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z288,(R Z4263 u90 90),Z288,Z288⟩,⟨Z1358,(R Z5196 u90 90),Z1358,Z1358⟩,⟨(R u44 Z2243 44),Z6358,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3335,Z7267,Z3335,Z3335⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4651,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),(R (R Z5422 u91 91) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6682,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3531,(R Z7589 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R Z4946 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R Z5624 u107 107),Z1819,Z1819⟩,⟨Z2744,Z6871,Z2744,Z2744⟩,⟨Z3756,(R Z7746 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4124 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R (R Z5122 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5954,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3119,Z7102,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4355 u91 91) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1471 u30 30),(R Z5272 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2259 44),Z6418,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3384,Z7332,Z3384,Z3384⟩⟩,⟨⟨Z546,(R (R Z4755 u20 20) u84 84),Z546,Z546⟩,⟨(R u65 Z1704 65),(R (R Z5460 u91 91) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6750,Z2582,Z2582⟩,⟨Z3589,Z7618,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5020 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1836 44),(R Z5670 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6898,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,⟨Z3828,Z7780,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1128,(R (R Z5142 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z6022,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3207 126),Z7146,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4427,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1542 126),(R (R Z5313 u90 90) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6503,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3441,Z7378,Z3441,Z3441⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4799 u91 91),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1750,(R Z5492 u91 91),Z1750,Z1750⟩,⟨Z2623,Z6807,Z2623,Z2623⟩,⟨Z3632,Z7671,Z3632,Z3632⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1869 u108 108),(R Z5716 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2935 57),Z6957,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3873,Z7835,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3988 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1023,Z1023⟩,⟨Z1953,(R (R Z5784 u106 106) u117 117),Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u125 125),Z7004,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6162,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3317,Z7243,Z3317,Z3317⟩⟩,⟨⟨Z452,Z4551,Z452,Z452⟩,⟨Z1603,(R Z5398 u90 90),Z1603,Z1603⟩,⟨Z2454,Z6578,Z2454,Z2454⟩,⟨Z3501,Z7540,Z3501,Z3501⟩⟩,⟨⟨Z684,(R (R (R Z4905 u20 20) u84 84) u90 90),Z684,Z684⟩,⟨Z1788,(R Z5583 u117 117),Z1788,Z1788⟩,⟨(R Z2690 u20 20),Z6849,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3691,Z7718,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4052 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5108 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1975,Z5846,Z1975,Z1975⟩,⟨(R u57 Z3034 57),Z7055,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,(R (R Z4280 u90 90) u107 107),Z293,Z293⟩,⟨(R Z1365 u28 28),(R Z5211 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2247 44),Z6374,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3352,Z7278,Z3352,Z3352⟩⟩,⟨⟨Z493,Z4671,Z493,Z493⟩,⟨Z1659,(R Z5429 u91 91),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6717,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4957 u91 91) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1823 44),Z5637,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2780 62),Z6884,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z7752 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5127 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z5974,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7121,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4371,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1481,(R Z5278 u107 107),Z1481,Z1481⟩,⟨(R u44 Z2264 44),Z6430,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3390,Z7340,Z3390,Z3390⟩⟩,⟨⟨(R u44 (R u16 Z553 16) 44),(R (R Z4761 u20 20) u84 84),(R u44 (R u16 Z553 16) 44),(R u44 (R u16 Z553 16) 44)⟩,⟨Z1718,(R (R Z5467 u91 91) u106 106),Z1718,Z1718⟩,⟨Z2596,Z6757,Z2596,Z2596⟩,⟨Z3595,Z7625,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z5028 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1847,Z5688,Z1847,Z1847⟩,⟨(R u56 (R u55 Z2831 55) 56),Z6911,(R u56 (R u55 Z2831 55) 56),(R u56 (R u55 Z2831 55) 56)⟩,⟨Z3835,Z7789,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1167 71),(R (R Z5147 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,Z6046,Z2061,Z2061⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R (R Z5353 u90 90) u106 106),Z1554,Z1554⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6511,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3447,Z7390,Z3447,Z3447⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4822 u117 117),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1759 u106 106),(R (R Z5504 u91 91) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2649,Z6818,Z2649,Z2649⟩,⟨Z3642,Z7680,Z3642,Z3642⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u45 45),(R Z5743 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2943 57),Z6966,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R (R Z5075 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨(R Z1920 u117 117),(R (R Z5755 u106 106) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2948 57),(R Z6982 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z178,(R (R (R Z4176 u20 20) u84 84) u117 117),Z178,Z178⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2077 u120 120),Z6079,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3258 u119 119) u125 125),Z7182,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4473 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2401,(R Z6538 u28 28),Z2401,Z2401⟩,⟨Z3458,Z7506,Z3458,Z3458⟩⟩,⟨⟨(R u109 Z635 109),(R Z4840 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1764 u106 106),Z5516,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2662 u119 119),Z6833,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3651,(R Z7692 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4010 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u23 23),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1961,(R (R Z5798 u107 107) u117 117),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7017,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R Z4219 u107 107),Z247,Z247⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5182 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2161 u46 46),Z6215,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3322,(R Z7252 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z461,(R (R Z4575 u106 106) u117 117),Z461,Z461⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5407 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6610,Z2482,Z2482⟩,⟨Z3519,Z7572,Z3519,Z3519⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1797,(R (R Z5608 u106 106) u107 107),Z1797,Z1797⟩,⟨(R Z2713 u120 120),Z6858,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3725,(R Z7735 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4087 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,(R (R Z5114 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u7 Z1986 7),(R Z5858 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u44 Z3079 44),Z7062,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z298,(R Z4319 u91 91),Z298,Z298⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5258 u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2252 44),Z6383,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3372,Z7320,Z3372,Z3372⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4733 u20 20) u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5438 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6731,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7603,Z3568,Z3568⟩⟩,⟨⟨(R u16 Z777 16),(R Z5008 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u44 Z1829 44),(R Z5648 u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2789 62),Z6890,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3800,(R Z7766 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4138 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5133 u20 20) u84 84),Z1119,Z1119⟩,⟨Z2031,Z6002,Z2031,Z2031⟩,⟨(R u126 Z3200 126),(R Z7131 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4387 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1497 u125 125),Z5296,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2330 109),Z6466,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3420,(R Z7357 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u44 (R u16 Z564 16) 44),(R (R Z4767 u20 20) u84 84),(R u44 (R u16 Z564 16) 44),(R u44 (R u16 Z564 16) 44)⟩,⟨Z1729,(R (R Z5475 u91 91) u107 107),Z1729,Z1729⟩,⟨Z2608,Z6768,Z2608,Z2608⟩,⟨Z3613,(R Z7650 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,Z5696,Z1856,Z1856⟩,⟨(R u56 (R u55 Z2882 55) 56),Z6923,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,⟨Z3859,Z7803,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3923,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z943 u23 23),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1931,(R Z5769 u106 106),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6990,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4186 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z6114,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3291 126),(R Z7217 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4516 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1583,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1583,Z1583⟩,⟨(R (R Z2425 u15 15) u45 45),(R Z6549 u28 28),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3472,Z7516,Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z4862 u106 106),Z652,Z652⟩,⟨Z1771,(R Z5544 u106 106),Z1771,Z1771⟩,⟨Z2666,(R Z6839 u28 28),Z2666,Z2666⟩,⟨Z3668,Z7700,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1070,Z1070⟩,⟨Z1966,(R Z5810 u107 107),Z1966,Z1966⟩,⟨(R u57 Z3021 57),Z7037,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4238 u117 117),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1312 u28 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2198 44),Z6270,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨Z477,(R Z4596 u107 107),Z477,Z477⟩,⟨Z1643,(R Z5418 u91 91),Z1643,Z1643⟩,⟨(R (R Z2503 u80 80) u108 108),Z6646,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3525,Z7582,Z3525,Z3525⟩⟩,⟨⟨Z703,(R (R (R Z4917 u20 20) u84 84) u117 117),Z703,Z703⟩,⟨(R Z1816 u107 107),(R Z5616 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6866,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3750,(R Z7742 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1103,Z1103⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5868,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3106,(R Z7097 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4335 u91 91) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨(R u44 Z2256 44),(R Z6409 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3378,Z7326,Z3378,Z3378⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4751 u20 20) u84 84),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u65 Z1698 65),(R (R Z5454 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z6741,Z2570,Z2570⟩,⟨Z3574,Z7612,Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z5015 u106 106),Z811,Z811⟩,⟨(R u44 Z1833 44),(R (R Z5663 u106 106) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2816 126),Z6894,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3823,Z7776,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4146 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1125,Z1125⟩,⟨(R u56 Z2038 56),Z6010,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3204 126),Z7139,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4408 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1535 126),(R Z5308 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2339 109),Z6486,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3427,Z7370,Z3427,Z3427⟩⟩,⟨⟨Z586,Z4782,Z586,Z586⟩,⟨Z1738,(R Z5488 u91 91),Z1738,Z1738⟩,⟨Z2613,Z6799,Z2613,Z2613⟩,⟨Z3617,Z7661,Z3617,Z3617⟩⟩,⟨⟨Z869,(R (R Z5061 u20 20) u84 84),Z869,Z869⟩,⟨(R Z1865 u108 108),(R Z5704 u117 117),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2891 56),Z6930,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3864,Z7821,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3980 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1949 u46 46),(R (R Z5775 u106 106) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2961 121),(R Z6999 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4195 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5172 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z6149,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),(R Z7238 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨(R Z1600 u91 91),(R (R Z5384 u90 90) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2437,Z6570,Z2437,Z2437⟩,⟨Z3493,(R Z7526 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u16 Z663 16),(R Z4874 u107 107),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1779,Z5571,Z1779,Z1779⟩,⟨(R u56 Z2677 56),(R Z6843 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3677,Z7712,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),(R (R Z5104 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1972,(R Z5839 u117 117),Z1972,Z1972⟩,⟨(R u57 Z3031 57),Z7046,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z290,(R (R Z4275 u90 90) u106 106),Z290,Z290⟩,⟨Z1361,(R (R Z5199 u90 90) u107 107),Z1361,Z1361⟩,⟨(R u44 Z2244 44),Z6359,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3339,Z7272,Z3339,Z3339⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4658 u117 117),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1656 u80 80),(R Z5424 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2507,Z6702,Z2507,Z2507⟩,⟨Z3534,(R Z7590 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R Z4950 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1820 44),Z5633,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2772,Z6875,Z2772,Z2772⟩,⟨Z3757,(R Z7748 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5958,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u108 108),Z7112,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4362 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1472 u30 30),(R (R Z5273 u106 106) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2260 44),Z6422,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3385,Z7336,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4757 u20 20) u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1712,(R Z5462 u91 91),Z1712,Z1712⟩,⟨Z2585,Z6753,Z2585,Z2585⟩,⟨Z3591,Z7620,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R Z5022 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1837,(R Z5673 u107 107),Z1837,Z1837⟩,⟨(R u56 (R u55 Z2827 55) 56),Z6899,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,⟨Z3829,Z7782,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u8 8),Z6029,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3208 126),Z7147,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4431 u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1546 126),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6506,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3443,Z7380,Z3443,Z3443⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4800 u91 91),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1751,(R Z5493 u91 91),Z1751,Z1751⟩,⟨(R u55 Z2632 55),(R Z6808 u28 28),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3633,Z7673,Z3633,Z3633⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5066 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1870 u108 108),(R Z5734 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3874,Z7846,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1032,Z1032⟩,⟨Z1954,(R (R Z5785 u106 106) u117 117),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7009,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5177 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2138 44),Z6178,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩⟩,⟨⟨Z453,(R (R Z4554 u106 106) u107 107),Z453,Z453⟩,⟨(R Z1604 u91 91),(R (R Z5399 u90 90) u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u44 Z2459 44),Z6579,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3503,Z7546,Z3503,Z3503⟩⟩,⟨⟨Z686,(R (R (R Z4906 u20 20) u84 84) u91 91),Z686,Z686⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨Z2694,Z6850,Z2694,Z2694⟩,⟨Z3696,Z7724,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R Z4060 u90 90),Z35,Z35⟩,⟨Z1080,(R (R Z5109 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1976,(R Z5848 u117 117),Z1976,Z1976⟩,⟨(R u121 Z3045 121),Z7056,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z294,(R Z4286 u90 90),Z294,Z294⟩,⟨Z1439,(R (R Z5213 u91 91) u107 107),Z1439,Z1439⟩,⟨(R u44 Z2248 44),Z6377,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3353,Z7281,Z3353,Z3353⟩⟩,⟨⟨Z503,Z4672,Z503,Z503⟩,⟨(R u1 Z1663 1),(R (R Z5433 u91 91) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6719,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7595 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z754 u80 80),Z4986,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1825,(R Z5639 u117 117),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6885,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z7754 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7122,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4375,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1484,(R (R Z5281 u107 107) u117 117),Z1484,Z1484⟩,⟨(R u44 Z2267 44),Z6431,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3412,Z7346,Z3412,Z3412⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4762 u20 20) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1720,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1720,Z1720⟩,⟨Z2598,Z6758,Z2598,Z2598⟩,⟨Z3596,Z7636,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z5038 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z5689 u117 117),Z1848,Z1848⟩,⟨(R u56 (R u55 Z2833 55) 56),Z6912,(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩,⟨Z3837,Z7797,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4170 u20 20) u84 84),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨(R u55 Z3231 55),Z7161,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u1 Z396 1),Z4447,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1557,(R (R Z5354 u90 90) u107 107),Z1557,Z1557⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6513,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z4825,(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨(R Z1760 u106 106),(R Z5508 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2655,Z6823,Z2655,Z2655⟩,⟨Z3644,(R Z7688 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5071 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2944 57),Z6968,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1924,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6985,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z185,(R (R Z4182 u20 20) u84 84),Z185,Z185⟩,⟨Z1210,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1210,Z1210⟩,⟨Z2078,Z6082,Z2078,Z2078⟩,⟨(R (R Z3259 u119 119) u125 125),Z7208,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4478 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5375 u90 90) u106 106),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2407,(R Z6542 u28 28),Z2407,Z2407⟩,⟨Z3469,Z7510,Z3469,Z3469⟩⟩,⟨⟨Z637,Z4842,Z637,Z637⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨Z2663,Z6834,Z2663,Z2663⟩,⟨Z3661,(R Z7695 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4012 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1051,Z1051⟩,⟨Z1962,(R Z5800 u107 107),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7019,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z267,(R Z4220 u107 107),Z267,Z267⟩,⟨Z1296,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1296,Z1296⟩,⟨(R u44 Z2193 44),Z6226,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3323,(R Z7255 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z4587 u106 106),Z462,Z462⟩,⟨Z1633,(R (R Z5413 u90 90) u117 117),Z1633,Z1633⟩,⟨Z2488,Z6611,Z2488,Z2488⟩,⟨Z3521,Z7573,Z3521,Z3521⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4914 u20 20) u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1813 u107 107),(R Z5610 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6860,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3726,(R Z7736 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4095,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R (R Z5115 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5862,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7085 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4331 u91 91) u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5261,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2253 44),Z6390,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3373,Z7321,Z3373,Z3373⟩⟩,⟨⟨Z520,(R Z4741 u106 106),Z520,Z520⟩,⟨(R u65 Z1692 65),(R Z5441 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z7605,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u15 15) 16),Z5010,(R u16 (R (R Z779 u8 8) u15 15) 16),(R u16 (R (R Z779 u8 8) u15 15) 16)⟩,⟨Z1830,(R Z5649 u117 117),Z1830,Z1830⟩,⟨(R u62 Z2790 62),(R Z6891 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z7769,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4139 u20 20) u84 84),Z87,Z87⟩,⟨Z1121,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨Z2032,Z6005,Z2032,Z2032⟩,⟨(R u126 Z3201 126),(R Z7132 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4388 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1498 u125 125),Z5297,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2332 109),Z6469,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3422,Z7363,Z3422,Z3422⟩⟩,⟨⟨Z574,Z4772,Z574,Z574⟩,⟨Z1734,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1734,Z1734⟩,⟨Z2610,Z6773,Z2610,Z2610⟩,⟨Z3614,Z7654,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5698 u117 117),Z1857,Z1857⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6925,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,⟨Z3860,Z7806,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3974,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R (R Z5081 u20 20) u84 84) u90 90),Z956,Z956⟩,⟨Z1937,(R (R Z5770 u106 106) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6992 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4187 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z6118,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3293 126),Z7221,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4519 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1588,(R (R Z5380 u90 90) u106 106),Z1588,Z1588⟩,⟨(R Z2426 u15 15),(R Z6550 u28 28),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3475,Z7517,Z3475,Z3475⟩⟩,⟨⟨(R u16 Z653 16),(R Z4866 u106 106),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1773,(R (R Z5547 u106 106) u117 117),Z1773,Z1773⟩,⟨(R u56 Z2667 56),(R Z6840 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3670,Z7705,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,(R (R Z5812 u107 107) u117 117),Z1968,Z1968⟩,⟨(R u57 Z3022 57),Z7041,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4240 u117 117),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5189 u20 20) u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2202,Z6271,Z2202,Z2202⟩,⟨Z3328,Z7265,Z3328,Z3328⟩⟩,⟨⟨(R Z487 u90 90),(R Z4619 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1650,(R Z5420 u91 91),Z1650,Z1650⟩,⟨(R Z2504 u80 80),Z6654,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3528,Z7583,Z3528,Z3528⟩⟩,⟨⟨(R Z704 u80 80),(R Z4933 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1817 u107 107),(R (R Z5621 u107 107) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6867,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3752,(R Z7743 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4122 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z5120 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5871 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z7100,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4336 u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1469 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2257 44),(R Z6410 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3380,Z7327,Z3380,Z3380⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u65 Z1700 65),(R (R Z5455 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6742,Z2576,Z2576⟩,⟨Z3575,Z7613,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5017 u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R Z5665 u106 106),Z1834,Z1834⟩,⟨(R u126 Z2818 126),Z6895,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3824,Z7777,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4147 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z6011,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3205 126),Z7140,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4419,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1536 126),(R Z5309 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6494 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3428,Z7371,Z3428,Z3428⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4793 u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1741,(R Z5489 u91 91),Z1741,Z1741⟩,⟨(R u55 Z2619 55),Z6800,(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3620,Z7667,Z3620,Z3620⟩⟩,⟨⟨Z882,(R (R Z5062 u20 20) u84 84),Z882,Z882⟩,⟨(R Z1866 u108 108),(R Z5712 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2897 56),Z6952,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3866,Z7824,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z5779 u106 106) u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2962 121),Z7002,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4198,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5173 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u57 Z2097 57),Z6150,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),Z7241,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z446,(R Z4539 u117 117),Z446,Z446⟩,⟨(R Z1601 u91 91),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u109 Z2441 109),Z6574,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3498,(R Z7529 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4887,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1782,Z5580,Z1782,Z1782⟩,⟨(R u56 Z2678 56),(R Z6845 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3689,Z7713,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4050 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1076,Z1076⟩,⟨Z1973,Z5841,Z1973,Z1973⟩,⟨(R u57 Z3032 57),Z7047,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z291,(R (R Z4276 u90 90) u106 106),Z291,Z291⟩,⟨(R Z1363 u28 28),(R Z5202 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2245 44),(R Z6362 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3341,Z7273,Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4659 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1657 u80 80),(R Z5425 u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R Z4952 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R Z5634 u117 117),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6876,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R (R Z5125 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z5962,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3121 u108 108),Z7113,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4364 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1475,(R Z5275 u106 106),Z1475,Z1475⟩,⟨(R u44 Z2261 44),Z6425,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1713,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1713,Z1713⟩,⟨Z2586,(R Z6754 u28 28),Z2586,Z2586⟩,⟨Z3593,Z7621,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5025 u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1838 44),(R (R Z5676 u107 107) u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 (R u55 Z2828 55) 56),Z6901,(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩,⟨Z3830,Z7785,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,Z6030,Z2057,Z2057⟩,⟨(R u126 Z3209 126),Z7152,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z387,Z387⟩,⟨(R Z1547 u90 90),(R Z5340 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6509,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3445,Z7383,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4812 u91 91),Z599,Z599⟩,⟨Z1754,(R (R Z5499 u91 91) u117 117),Z1754,Z1754⟩,⟨Z2642,Z6812,Z2642,Z2642⟩,⟨Z3635,Z7675,Z3635,Z3635⟩⟩,⟨⟨Z897,(R (R Z5067 u20 20) u84 84),Z897,Z897⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6962,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3995,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u23 23),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1955,(R Z5788 u106 106),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7010,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4214 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2140 44),Z6190,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3319,(R Z7248 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z456,(R (R Z4556 u106 106) u107 107),Z456,Z456⟩,⟨(R Z1605 u91 91),(R Z5401 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u44 (R u16 Z2461 16) 44),Z6594,(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3505,Z7552,Z3505,Z3505⟩⟩,⟨⟨Z687,(R (R Z4908 u20 20) u84 84),Z687,Z687⟩,⟨Z1790,(R Z5588 u106 106),Z1790,Z1790⟩,⟨Z2695,Z6851,Z2695,Z2695⟩,⟨Z3708,Z7725,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5110 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z5849 u117 117),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z7058 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R Z4288 u90 90),Z295,Z295⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5220 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2249 44),Z6378,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3355,Z7285,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u15 15),(R Z4679 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u1 Z1666 1),(R (R Z5434 u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6720,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,Z7598,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z770 16),(R Z4987 u117 117),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u44 Z1826 44),Z5641,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6887,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3780,(R Z7756 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z5987,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7123,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4379,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1487,(R Z5283 u107 107),Z1487,Z1487⟩,⟨(R u44 Z2268 44),Z6442,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3413,Z7347,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4763 u20 20) u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1723,(R (R Z5471 u91 91) u106 106),Z1723,Z1723⟩,⟨Z2599,Z6759,Z2599,Z2599⟩,⟨Z3608,Z7637,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z849 65),Z5040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,Z5691,Z1850,Z1850⟩,⟨(R u55 Z2836 55),Z6919,(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨Z3841,Z7798,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4171 u20 20) u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u71 Z1172 71),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z6070,Z2069,Z2069⟩,⟨(R Z3234 u64 64),Z7164,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R Z5356 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6514,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4834 u117 117),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1761,(R Z5511 u106 106),Z1761,Z1761⟩,⟨Z2659,(R Z6829 u28 28),Z2659,Z2659⟩,⟨Z3645,(R Z7689 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5072 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u45 45),(R Z5749 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2945 57),Z6975,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3898,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1925,(R (R Z5759 u106 106) u107 107),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6986,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4183 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1222,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1222,Z1222⟩,⟨(R Z2079 u120 120),Z6083,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3260 u125 125),Z7209,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1581,(R (R Z5376 u90 90) u106 106),Z1581,Z1581⟩,⟨(R Z2422 u45 45),(R Z6545 u28 28),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4859 u106 106) u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1766,(R Z5522 u106 106),Z1766,Z1766⟩,⟨(R Z2664 u119 119),Z6836,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3663,Z7698,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4014 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1054,Z1054⟩,⟨Z1963,(R (R Z5803 u107 107) u117 117),Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z7022,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z268 u8 8),Z4227,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5185 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2194 44),Z6238,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3325,Z7258,Z3325,Z3325⟩⟩,⟨⟨Z464,(R Z4594 u107 107),Z464,Z464⟩,⟨Z1637,(R (R Z5414 u90 90) u117 117),Z1637,Z1637⟩,⟨(R Z2501 u108 108),Z6622,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4915 u20 20) u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1814,(R (R Z5613 u106 106) u117 117),Z1814,Z1814⟩,⟨(R (R Z2715 u84 84) u120 120),Z6861,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3727,(R Z7738 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4107 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R (R Z5116 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5864 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3102,Z7089,Z3102,Z3102⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R Z4332 u91 91) u106 106),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨(R u44 Z2254 44),Z6394,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z540 u91 91),Z4745,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1694 65),(R (R Z5445 u91 91) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6739,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z7606,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u15 15) 16),(R (R Z5012 u106 106) u107 107),(R u16 (R (R Z780 u8 8) u15 15) 16),(R u16 (R (R Z780 u8 8) u15 15) 16)⟩,⟨Z1831,Z5652,Z1831,Z1831⟩,⟨(R u62 Z2792 62),Z6892,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3806,Z7770,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4140 u20 20) u84 84),Z88,Z88⟩,⟨Z1123,(R (R Z5136 u20 20) u84 84),Z1123,Z1123⟩,⟨Z2035,Z6006,Z2035,Z2035⟩,⟨(R u126 Z3202 126),(R Z7135 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1499 u125 125),(R Z5299 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2334 109),Z6470,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3424,Z7364,Z3424,Z3424⟩⟩,⟨⟨Z575,(R Z4775 u107 107),Z575,Z575⟩,⟨Z1735,(R (R Z5479 u91 91) u107 107),Z1735,Z1735⟩,⟨Z2611,Z6794,Z2611,Z2611⟩,⟨Z3615,Z7657,Z3615,Z3615⟩⟩,⟨⟨Z859,(R (R Z5059 u20 20) u84 84),Z859,Z859⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨(R u56 (R u55 Z2885 55) 56),Z6926,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,⟨Z3861,Z7810,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3976,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1945 u46 46),(R Z5772 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4188 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1232 u120 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u126 Z3294 126),Z7222,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4527,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R (R Z5381 u90 90) u106 106),Z1589,Z1589⟩,⟨(R u109 Z2430 109),(R Z6551 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3489,Z7520,Z3489,Z3489⟩⟩,⟨⟨(R u16 Z654 16),(R Z4869 u107 107),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1776,(R Z5550 u106 106),Z1776,Z1776⟩,⟨(R u56 Z2671 56),(R Z6841 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3671,Z7706,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5101 u20 20) u84 84) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,(R (R Z5813 u107 107) u117 117),Z1969,Z1969⟩,⟨(R u57 Z3029 57),(R Z7043 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z287,Z4251,Z287,Z287⟩,⟨Z1355,(R (R Z5192 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2207,Z6286,Z2207,Z2207⟩,⟨Z3333,Z7266,Z3333,Z3333⟩⟩,⟨⟨(R Z488 u106 106),(R Z4620 u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1653 u80 80),(R (R Z5421 u91 91) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6666,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3530,(R Z7588 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4942 u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z5623 u107 107),Z1818,Z1818⟩,⟨(R u55 Z2735 55),Z6869,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3754,(R Z7745 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4123 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5121 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5915 u28 28),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R Z3118 u108 108),Z7101,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4343 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1470 u30 30),(R Z5270 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2258 44),(R Z6411 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3382,Z7329,Z3382,Z3382⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4754 u20 20) u84 84),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1701 65),(R Z5458 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,Z6743,Z2581,Z2581⟩,⟨Z3579,Z7616,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R Z5019 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1835 44),(R (R Z5668 u106 106) u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6896,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3827,Z7779,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R (R Z5141 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z6018,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3206 126),Z7145,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4423,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),Z5312,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6502,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3430,Z7377,Z3430,Z3430⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4797 u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1744,(R (R Z5490 u91 91) u117 117),Z1744,Z1744⟩,⟨(R u55 Z2620 55),Z6801,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3627,Z7668,Z3627,Z3627⟩⟩,⟨⟨Z884,(R (R (R Z5063 u20 20) u84 84) u106 106),Z884,Z884⟩,⟨(R Z1868 u108 108),(R (R Z5713 u106 106) u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6953,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3868,Z7825,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3983,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,(R Z5782 u106 106),Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4199,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6151,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3315 u120 120),Z7242,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z450,(R Z4540 u117 117),Z450,Z450⟩,⟨(R Z1602 u91 91),(R (R Z5388 u90 90) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2452 u107 107),Z6577,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3500,Z7533,Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R Z4904 u20 20) u84 84),Z683,Z683⟩,⟨Z1787,(R Z5582 u117 117),Z1787,Z1787⟩,⟨(R u56 Z2683 56),Z6848,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3690,Z7716,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4051 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨Z1974,(R Z5843 u117 117),Z1974,Z1974⟩,⟨(R u57 Z3033 57),Z7048,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R (R Z4279 u90 90) u107 107),Z292,Z292⟩,⟨(R Z1364 u28 28),(R Z5208 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2246 44),Z6370,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3351,Z7276,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4670,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1658 u80 80),(R Z5426 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2512 57),Z6714,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z7592 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4956 u91 91) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R u62 Z2777 62),Z6881,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,(R Z7751 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R (R Z5126 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z5966,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3123 u108 108),(R Z7118 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4367 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1476,(R Z5276 u106 106),Z1476,Z1476⟩,⟨(R u44 Z2262 44),Z6427,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3388,Z7338,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z551 16),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1717,(R (R Z5466 u91 91) u106 106),Z1717,Z1717⟩,⟨Z2589,Z6756,Z2589,Z2589⟩,⟨Z3594,Z7624,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5027 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,(R Z5678 u107 107),Z1845,Z1845⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6910,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,⟨Z3833,Z7788,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4164 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,Z6031,Z2058,Z2058⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7153,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4435 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5350 u90 90),Z1553,Z1553⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6510,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3446,Z7386,Z3446,Z3446⟩⟩,⟨⟨(R Z620 u15 15),Z4813,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1757,(R Z5502 u91 91),Z1757,Z1757⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3641,Z7676,Z3641,Z3641⟩⟩,⟨⟨Z909,(R (R Z5068 u20 20) u84 84),Z909,Z909⟩,⟨Z1877,(R Z5739 u117 117),Z1877,Z1877⟩,⟨(R u57 Z2942 57),Z6965,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u23 23),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1957,(R Z5796 u107 107),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7011,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4216 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z6194 u28 28),Z2145,Z2145⟩,⟨Z3320,(R Z7250 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4562 u106 106),Z459,Z459⟩,⟨Z1606,(R Z5402 u90 90),Z1606,Z1606⟩,⟨(R u16 Z2463 16),Z6602,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3506,Z7559,Z3506,Z3506⟩⟩,⟨⟨Z695,(R (R Z4909 u20 20) u84 84),Z695,Z695⟩,⟨Z1791,(R Z5589 u107 107),Z1791,Z1791⟩,⟨Z2700,Z6856,Z2700,Z2700⟩,⟨Z3710,(R Z7733 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4083 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1086,Z1086⟩,⟨(R u7 Z1981 7),Z5852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),Z7059,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z296,(R Z4311 u90 90),Z296,Z296⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5249 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2250 44),Z6379,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3357,Z7313,Z3357,Z3357⟩⟩,⟨⟨(R Z515 u15 15),Z4691,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5436 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,Z7599,Z3564,Z3564⟩⟩,⟨⟨(R u16 Z771 16),(R Z4992 u106 106),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u44 Z1827 44),(R Z5643 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6888,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3782,(R Z7757 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4135 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,(R (R Z5131 u20 20) u84 84),Z1116,Z1116⟩,⟨(R Z2024 u119 119),(R Z5990 u28 28),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u62 Z3181 62),(R Z7129 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4383 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1495 u125 125),Z5293,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2323 109),Z6450,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3415,Z7348,Z3415,Z3415⟩⟩,⟨⟨(R u44 (R u16 Z559 16) 44),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,⟨Z1724,(R (R Z5472 u91 91) u106 106),Z1724,Z1724⟩,⟨Z2602,Z6761,Z2602,Z2602⟩,⟨Z3609,Z7641,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),Z5045,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1851,Z5692,Z1851,Z1851⟩,⟨(R u55 Z2842 55),Z6920,(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨Z3854,Z7800,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4172 u20 20) u84 84),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1182,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1182,Z1182⟩,⟨Z2071,Z6074,Z2071,Z2071⟩,⟨Z3243,Z7165,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z415 65),Z4467,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z5366 u90 90),Z1566,Z1566⟩,⟨(R u126 Z2390 126),Z6515,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩,⟨⟨(R u109 Z629 109),Z4837,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1762 u106 106),(R Z5512 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2660 u119 119),Z6830,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3647,(R Z7690 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u109 Z1899 109),Z5752,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2946 57),Z6976,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31656 ok31656)
