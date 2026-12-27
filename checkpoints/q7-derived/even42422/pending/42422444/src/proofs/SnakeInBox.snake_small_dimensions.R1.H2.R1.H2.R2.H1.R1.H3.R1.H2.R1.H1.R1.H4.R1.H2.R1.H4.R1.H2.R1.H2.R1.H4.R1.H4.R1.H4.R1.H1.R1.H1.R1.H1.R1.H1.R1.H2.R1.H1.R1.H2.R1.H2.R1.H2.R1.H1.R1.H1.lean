import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38193 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408201) (lf 8781316788803793485836) (lf 155653)) (node (lf 6644129827) (lf 10469851164) (lf 999907980068044838) (lf 6644129827)) (node (lf 127007486189767) (lf 918844280784126024) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 1103509463195516966) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 828753600833699860) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 8043681230626878980140) (lf 1044942878038360132) (lf 26941055131685)) (node (lf 121509793849541) (lf 1026940568922259546) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944113) (lf 1103490773510832196) (lf 7449944113) (lf 7449944113))) (node (node (lf 29139004465171) (lf 109955995041803) (lf 999907978994302998) (lf 29139004465171)) (node (lf 105564995960976) (lf 5772050484) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 792714901499052040) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86322065875085) (lf 981894675969933323) (lf 999892586770808868) (lf 86322065875085)) (node (lf 141300197744825) (lf 15033172052) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 138001058578458) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211543) (lf 1044928579017981960) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3359063) (lf 828750301761896460) (lf 1204363)) (node (lf 6778363941) (lf 85769021210652) (lf 8560181056392919564330) (lf 6778363941)) (node (lf 57730333745161) (lf 1008916274808094792) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608659657) (lf 1130531061228175402) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647185) (lf 3441023) (lf 7969876226739257507860) (lf 647185)) (node (lf 103915728511141) (lf 1116987273641639980) (lf 127558248497256) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 138000118751274) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13651122103079349665842) (lf 134705074192454) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 86871553228934) (lf 13422878792) (lf 828755800259641370) (lf 86871553228934)) (node (lf 1531963) (lf 1026943867054456884) (lf 1531963) (lf 1531963)) (node (lf 136354476007624) (lf 1103464382010146836) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007277) (lf 1044917583901540360) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 123154362794068) (lf 1044936279626416164) (lf 1302559)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 138001058627616) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 127555697704968) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 999892585160196108) (lf 4630814725)) (node (lf 127005338427555) (lf 1008900880973856812) (lf 8560145030894435418160) (lf 127005338427555)) (node (lf 1044953874296258756) (lf 1026932872340865100) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 893035) (lf 134705074012208) (lf 893035) (lf 893035))) (node (node (lf 1695903) (lf 837755296490422283) (lf 6493974572352735019030) (lf 1695903)) (node (lf 4228259887) (lf 688180) (lf 936857587298123844) (lf 4228259887)) (node (lf 114912858317001) (lf 137999849668616) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056518695862450) (lf 16846143696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118759605141652) (lf 15436144742) (lf 7231871362397781671968) (lf 118759605141652)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 138002669142036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 114359946969096) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 119856096428122) (lf 1071971071530221604) (lf 14966841503)) (node (lf 42336097181763) (lf 918836585679126586) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074085041039229124) (lf 1130496975964553252) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 972886377069330440) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899086345) (lf 3506539) (lf 7453367388276404027404) (lf 4899086345)) (node (lf 1333122667527847972) (lf 136350985551916) (lf 999917876343930928) (lf 1333122667527847972)) (node (lf 120410416439491) (lf 125351439925332) (lf 120410416439491) (lf 120410416439491)) (node (lf 909419) (lf 16846028984) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 11543863340) (lf 936845489583030294) (lf 1204243)) (node (lf 16040452263) (lf 918844280247222324) (lf 122059750948934) (lf 16040452263)) (node (lf 6107619411) (lf 16846028808) (lf 6107619411) (lf 6107619411)) (node (lf 16645021926) (lf 675616911396012040) (lf 16645021926) (lf 16645021926))) (node (node (lf 8043492070650799079562) (lf 981886979388424203) (lf 936853186835628064) (lf 8043492070650799079562)) (node (lf 11732417495893935505438) (lf 13422477384) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269275294) (lf 1103490770423824406) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178765) (lf 1071946878649925640) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 774704904928591900) (lf 891813892429758502) (lf 10805813393)) (node (lf 918844288368394372) (lf 918839882871832640) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 1103512761596231716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 5534689831825006821388) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 936831195260567564) (lf 548883)) (node (lf 15235063971) (lf 837755298369716252) (lf 1044949473900167206) (lf 15235063971)) (node (lf 1035941177416278150) (lf 109956934828104) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274569) (lf 1130500274902138922) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479126669) (lf 3187075) (lf 8560036929110215540756) (lf 112710479126669)) (node (lf 59926672416781) (lf 8412634126500250615852) (lf 122059079745606) (lf 59926672416781)) (node (lf 121510062301381) (lf 1026943867457142880) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522370608) (lf 1130522266879852612) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 10182981046450943836164) (lf 9060401204) (lf 1044949472826425366) (lf 10182981046450943836164)) (node (lf 3557187619) (lf 126450682986548) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 1130507969470382092) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854496202495295672) (lf 122055722958856) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230797) (lf 1035937874786959432) (lf 7231916400593078714404) (lf 121506572230797)) (node (lf 106115557105825) (lf 16643981396) (lf 106115557105825) (lf 106115557105825)) (node (lf 8302034753247350751392) (lf 1130512368456482842) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162395) (lf 891809487940616200) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3277145) (lf 8560009903114404757516) (lf 1597587)) (node (lf 55528894341157) (lf 1008892085552283676) (lf 855785096081817648) (lf 55528894341157)) (node (lf 119310502125765) (lf 9150620998433449492552) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 134702523875376) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187979) (lf 85770966892555) (lf 936859783100186644) (lf 1187979)) (node (lf 130304007577741) (lf 8412724198492798189612) (lf 936856487383826494) (lf 130304007577741)) (node (lf 7449731143) (lf 137998104625160) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1103512763877933126) (lf 2007251) (lf 2007251))) (node (node (lf 12416458903) (lf 1106004) (lf 936857584479551514) (lf 12416458903)) (node (lf 1414164371814629418) (lf 1035953265466703924) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 190221619183642) (lf 1103473178103300116) (lf 190221619183642) (lf 190221619183642)) (node (lf 1941693) (lf 891797393312530440) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 136348502523988) (lf 8560145024297365651492) (lf 2080595991)) (node (lf 6644359235) (lf 126459138850916) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304280644) (lf 1130512368859136032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 909831583300042760) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 7305703363693911605260) (lf 11074183301)) (node (lf 126455515504774) (lf 1116987273641361452) (lf 999906881227489328) (lf 126455515504774)) (node (lf 50033081294923) (lf 119852807929940) (lf 50033081294923) (lf 50033081294923)) (node (lf 893029) (lf 1130531061630828592) (lf 893029) (lf 893029))) (node (node (lf 1140957193) (lf 85770967351324) (lf 999887088273063958) (lf 1140957193)) (node (lf 7449468971) (lf 15301640244) (lf 936859786321412164) (lf 7449468971)) (node (lf 114912724066449) (lf 16443179016) (lf 114912724066449) (lf 114912724066449)) (node (lf 958549) (lf 134706148016238) (lf 958549) (lf 958549))) (node (node (lf 50031738724379) (lf 1106026) (lf 7305676353091263610912) (lf 50031738724379)) (node (lf 12953559227) (lf 109964048269376) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 1130531059751780372) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 747687700647411720) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777233) (lf 1117015861950873696) (lf 828755801064947750) (lf 53328528777233)) (node (lf 55530505183301) (lf 1116994970223034426) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041038983332) (lf 1130507971080994852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 114362765885448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221195) (lf 3408241) (lf 8560181039900245147660) (lf 221195)) (node (lf 90068884478223274941366282) (lf 837764095804915756) (lf 8781695110963702595632) (lf 90068884478223274941366282)) (node (lf 981896882577490058) (lf 1008926169741606998) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909359) (lf 134705745166440) (lf 909359) (lf 909359))) (node (node (lf 3422740499) (lf 94567060373548) (lf 855785094336987158) (lf 3422740499)) (node (lf 4362477615) (lf 1008916274136809524) (lf 8781695123058330501190) (lf 4362477615)) (node (lf 119860928987282) (lf 16443490312) (lf 119860928987282) (lf 119860928987282)) (node (lf 1693419988264583256) (lf 747674506507681800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286173) (lf 102261695397899) (lf 8560181050895361425440) (lf 1286173)) (node (lf 105565935583390) (lf 13422641224) (lf 105565935583390) (lf 105565935583390)) (node (lf 193520556769312) (lf 134704134275094) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293453) (lf 855775192826560520) (lf 3293453) (lf 3293453))) (node (node (lf 123705863938193) (lf 981870486713958428) (lf 122058140074022) (lf 123705863938193)) (node (lf 1026932878649892996) (lf 918839884214009920) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143526599) (lf 1130500274633703462) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 828747003226963980) (lf 1138821)) (node (lf 12013887651) (lf 8043681221830785957916) (lf 8781623047872106397734) (lf 12013887651)) (node (lf 57729259987013) (lf 1117002666804412488) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 1103490771766001706) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552966797) (lf 3416479) (lf 936845489448812564) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 1008900880974118956) (lf 1044946176573243466) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 1035953265735155812) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 1130534361507938372) (lf 958563) (lf 958563))) (node (node (lf 85771907383428) (lf 9060565044) (lf 936836693758312474) (lf 85771907383428)) (node (lf 102266595197074) (lf 123151745466420) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769429) (lf 114358605488140) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 747680004065902600) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 981896874993221643) (lf 8560081973902582349860) (lf 103914386137229)) (node (lf 141300197630113) (lf 15435874390) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746396616225063072) (lf 138003608715290) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293467) (lf 122057602236424) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3473755) (lf 6494001588452941152268) (lf 872488965)) (node (lf 125355869642914) (lf 1116978477548781596) (lf 972878686393663536) (lf 125355869642914)) (node (lf 128107668906183) (lf 1035940071327039564) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076801099) (lf 1130511270421233712) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 112159246352395) (lf 1071971070456479764) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1026915280154820652) (lf 7969885257028256448574) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 137998775795720) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 138002669584458) (lf 2023635) (lf 2023635))) (node (node (lf 14563942549) (lf 14630838362) (lf 122059750588442) (lf 14563942549)) (node (lf 105016045559979) (lf 136347495776308) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 134702523645972) (lf 122610379350171) (lf 122610379350171)) (node (lf 25636552814) (lf 738678302235164680) (lf 25636552814) (lf 25636552814))) (node (node (lf 10805829783) (lf 123151745466379) (lf 8560172045895129923620) (lf 10805829783)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132963) (lf 138002669240352) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408169) (lf 1044939574134423560) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3539301) (lf 891813890684928012) (lf 73735)) (node (lf 7046750245) (lf 112161729380396) (lf 999907980739133488) (lf 7046750245)) (node (lf 58829979639883) (lf 136347495612500) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 134702926594110) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 981870486713761803) (lf 828753600967917590) (lf 3288473609)) (node (lf 11879702699) (lf 900822184887795764) (lf 1044949475913433156) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 134703328296968) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 138003609223256) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 16643981323) (lf 936845490254118944) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 119859653066816) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1130493676490096662) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 855774093314916360) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225564) (lf 126453166194790) (lf 7010555472807673069606) (lf 10625756967207516225564)) (node (lf 97926681079912863791333380) (lf 1026922976736215098) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1103492970386636836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 14899871752) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1269899) (lf 3506545) (lf 999881590580625428) (lf 1269899)) (node (lf 102815948431523) (lf 8043645201829859950636) (lf 972881985465417790) (lf 102815948431523)) (node (lf 1495254455082893380) (lf 123152416637014) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7449927759) (lf 1130512370872401982) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 94567060553772) (lf 1071957876451164182) (lf 14161191059)) (node (lf 532529) (lf 1117002666804314164) (lf 1044953874765250648) (lf 532529)) (node (lf 12544308434414017740820) (lf 134706147213320) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956299961) (lf 909804095508938760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888187405) (lf 105558753935371) (lf 828753601907441700) (lf 18143888187405)) (node (lf 1581121) (lf 119860458373196) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1103509462121775126) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244303) (lf 114360349671432) (lf 3244303) (lf 3244303))) (node (node (lf 8265006124671624773776) (lf 109961632350236) (lf 999903582021468198) (lf 8265006124671624773776)) (node (lf 56630687883331) (lf 981890277923536960) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 1130507971215212582) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178821) (lf 7010429357724455305228) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 936833394283855884) (lf 1138823)) (node (lf 3557072931) (lf 1035913683047972892) (lf 114361558712362) (lf 3557072931)) (node (lf 57729259986953) (lf 8265123239698251857992) (lf 57729259986953) (lf 57729259986953)) (node (lf 991337) (lf 138002669322282) (lf 991337) (lf 991337))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 122058139926548) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 1116987273641623596) (lf 130855843856494) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 137998105485324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 138002669551686) (lf 974899) (lf 974899))) (node (node (lf 1252047976952643590) (lf 12483387450) (lf 828753601236353050) (lf 1252047976952643590)) (node (lf 11363716796102272647188) (lf 1026940568519524404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 122055186882572) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105589) (lf 891795194289242120) (lf 2105589) (lf 2105589))) (node (node (lf 8117414157133615939732) (lf 9060401236) (lf 891813892295540772) (lf 8117414157133615939732)) (node (lf 9445602264933595480224) (lf 125358956118106) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181492323) (lf 1130494776672829472) (lf 7181492323) (lf 7181492323)) (node (lf 3473693) (lf 108863999754248) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 999890386136907788) (lf 1409392645)) (node (lf 125355869642884) (lf 918828887084269612) (lf 7305766433879904206896) (lf 125355869642884)) (node (lf 128107668971721) (lf 981896876067078220) (lf 128107668971721) (lf 128107668971721)) (node (lf 13355938164705535475754) (lf 134704134488112) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302663) (lf 85765396856843) (lf 7231817313704694988822) (lf 1302663)) (node (lf 8707709976289488437388) (lf 12482723892) (lf 1044949475510779966) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 137999446966280) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 1130534361910591562) (lf 2056371) (lf 2056371))) (node (node (lf 118757994446996) (lf 15033171979) (lf 7305649331493499338784) (lf 118757994446996)) (node (lf 105015911276699) (lf 12482936890) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1130512368053829652) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 855771894291628040) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 1008926169741606923) (lf 8560199067492894195748) (lf 12819095707)) (node (lf 14161633475) (lf 864793390150582330) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1103509462792863776) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260715) (lf 972885277557686280) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1071957875780075532) (lf 1237127)) (node (lf 3288637449) (lf 123156845821996) (lf 972891880533196848) (lf 3288637449)) (node (lf 99740291233317385855918090) (lf 1117012562409111636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 138001998348358) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 94567060111404) (lf 7969741119849947774998) (lf 14026940557)) (node (lf 11745452199) (lf 981890277923356724) (lf 1044957172494827588) (lf 11745452199)) (node (lf 1008921229187940496) (lf 134703730999304) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974951) (lf 130856782831726) (lf 974951) (lf 974951))) (node (node (lf 120407060603027) (lf 918836583665713163) (lf 972878685319921696) (lf 120407060603027)) (node (lf 35738356244527) (lf 12885770304) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373646) (lf 1103478675795738646) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211529) (lf 114360215437320) (lf 3211529) (lf 3211529))) (node (node (lf 10805829789) (lf 94568469331996) (lf 7969786164642314584102) (lf 10805829789)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643271) (lf 1103500666968145956) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 1044953867785797640) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 936838892378947604) (lf 42333143965709)) (node (lf 837765199746654346) (lf 864785693569187884) (lf 891820490707484740) (lf 837765199746654346)) (node (lf 114912724082885) (lf 126450951569494) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040706222) (lf 138003609010238) (lf 16040706222) (lf 16040706222))) (node (node (lf 12013756563) (lf 1138740) (lf 7969876227838769135638) (lf 12013756563)) (node (lf 864788446912544912) (lf 1026932871938015284) (lf 1044957173837004888) (lf 864788446912544912)) (node (lf 12618104419557713788998) (lf 1130485979237498892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956185305) (lf 1044912086343319560) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1279039888305586188) (lf 1026926274868150283) (lf 999890387747520548) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 13691076684) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 1130494776270176282) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 1071947978161569800) (lf 3178773) (lf 3178773))) (node (node (lf 2886000675) (lf 119857237147676) (lf 7969876236634862157862) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 8486511185782886891584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 134704134406182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 936830095748923404) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 6124994649384040972300) (lf 286725)) (node (lf 11208532131) (lf 136349911810076) (lf 8560181054193896308774) (lf 11208532131)) (node (lf 927851487757353094) (lf 8265060189303468556360) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498697) (lf 1130531060959739942) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 936839991890591764) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 900814490588217388) (lf 1071964475802632260) (lf 26941055131661)) (node (lf 130305886871749) (lf 9150612001129799385178) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726385) (lf 1130512371275055172) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801122323) (lf 112155286732811) (lf 936859783234404374) (lf 46732801122323)) (node (lf 105564995944592) (lf 119852807913524) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 1130496974353940492) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 101165002031112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186389) (lf 1008916276754251848) (lf 8560054952304818077732) (lf 103914386186389)) (node (lf 106115691323553) (lf 15301640276) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 1130507970409906202) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 101166881308680) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7231844329804901122060) (lf 1335435)) (node (lf 3557072901) (lf 981870487788011548) (lf 972891880130543658) (lf 3557072901)) (node (lf 12101532535098123534404) (lf 9150593976835685220424) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835915977) (lf 1103512761998884906) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 3473791) (lf 999906879348441108) (lf 647199)) (node (lf 97318390243469) (lf 8486484153190006341676) (lf 130856783380590) (lf 97318390243469)) (node (lf 1695823) (lf 138000521404464) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 138003609075782) (lf 2023669) (lf 2023669))) (node (node (lf 10805764245) (lf 13422911560) (lf 114361558581274) (lf 10805764245)) (node (lf 34638576115739) (lf 1035951066443415604) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 1130485979774369812) (lf 1794139) (lf 1794139)) (node (lf 2007261) (lf 720660604922314760) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 125353386082388) (lf 1071957877390688292) (lf 2214846491)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130507970812559392) (lf 15504007363) (lf 15504007363)) (node (lf 3244321) (lf 130854232637448) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 8560054939110678544396) (lf 10000375941)) (node (lf 95668720124038) (lf 1026915279751774252) (lf 7305793455477668479024) (lf 95668720124038)) (node (lf 1044953874766045382) (lf 9150611993433217990732) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315742821) (lf 138003608895536) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695919) (lf 900805692213133323) (lf 7231844335302459260950) (lf 1695919)) (node (lf 7449485359) (lf 704564) (lf 7969885260326791331908) (lf 7449485359)) (node (lf 123709085573325) (lf 138000118136840) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 134705745363048) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 15435874315) (lf 7305658338692754096160) (lf 1269787)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 134705073782804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 972865486348091400) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 1117012562409111559) (lf 999917875538624548) (lf 8191210140627843104918)) (node (lf 46734143692867) (lf 1026922976333430842) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074085041039229092) (lf 1103478676735262756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 122059078811656) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205138888510980100) (lf 3539307) (lf 8560172032700990390284) (lf 9740205138888510980100)) (node (lf 1400875) (lf 7084387488397454164012) (lf 8560262124484747264048) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1117018059967332436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960527) (lf 134704671424600) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 837764097751072812) (lf 7969786155846221561878) (lf 1543675923)) (node (lf 16040583343) (lf 109956800512052) (lf 1044949476047650886) (lf 16040583343)) (node (lf 5839151171) (lf 134704670638088) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 693631310173929480) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 981886982677020730) (lf 7305793446681575456800) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 123158724870216) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 1130512368188047382) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195149) (lf 765703198936973320) (lf 3195149) (lf 3195149))) (node (node (lf 12953329821) (lf 10469408796) (lf 909828290939273254) (lf 12953329821)) (node (lf 8412634141899923931268) (lf 8265060184905422045248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 1130534359360454692) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 8559964867118130970636) (lf 548899)) (node (lf 11476983971) (lf 837755299711893532) (lf 1071971071664439334) (lf 11476983971)) (node (lf 1035941177349128326) (lf 981894675970031688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860263) (lf 138001058709546) (lf 860263) (lf 860263))) (node (node (lf 95118293049477) (lf 3219847) (lf 936842190913880084) (lf 95118293049477)) (node (lf 59926403915789) (lf 918828889097732140) (lf 1044943977549987910) (lf 59926403915789)) (node (lf 130306155323589) (lf 9150612004428334268512) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337840) (lf 138003609059396) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 10182981059645553156114) (lf 5771788299) (lf 999917874599100438) (lf 10182981059645553156114)) (node (lf 3557187603) (lf 7114227764) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 1103490769752735756) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 1044916484389896200) (lf 2056411) (lf 2056411))) (node (node (lf 88521223348365) (lf 112159246417996) (lf 7305703376888051138596) (lf 88521223348365)) (node (lf 106115288670369) (lf 14630469718) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 1130514567479771162) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195163) (lf 909823886718533640) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3359067) (lf 6493992581253686394892) (lf 1597603)) (node (lf 125905692565667) (lf 1026906484061798428) (lf 882806693846089776) (lf 125905692565667)) (node (lf 128106595147973) (lf 1117002666804592712) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 138001058758704) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 94567060045835) (lf 972891878654148628) (lf 1187975)) (node (lf 103915460010125) (lf 8486511174787770613804) (lf 7969876249829001691198) (lf 103915460010125)) (node (lf 14027448523) (lf 134700106678280) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219))) (node (node (lf 14563942551) (lf 1138772) (lf 7969885237237047148570) (lf 14563942551)) (node (lf 1414164371814629402) (lf 125351439925300) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 190221619118106) (lf 1130494775867523092) (lf 190221619118106) (lf 190221619118106)) (node (lf 1810621) (lf 909811792090447880) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 136348770959444) (lf 7305793448880598712356) (lf 4228112411)) (node (lf 13356277955) (lf 15301689444) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1130514567882424352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 114361960480776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 999895883695128588) (lf 13221666949)) (node (lf 1035923583015338118) (lf 102266124582956) (lf 8560172052492199690288) (lf 1035923583015338118)) (node (lf 58829174317131) (lf 123151745466452) (lf 58829174317131) (lf 58829174317131)) (node (lf 893005) (lf 1071953476190060592) (lf 893005) (lf 893005))) (node (node (lf 2214731789) (lf 85767544340491) (lf 8560009908611962896406) (lf 2214731789)) (node (lf 4228243495) (lf 15435874356) (lf 8560199085085080240196) (lf 4228243495)) (node (lf 123709085556881) (lf 16845832200) (lf 123709085556881) (lf 123709085556881)) (node (lf 958517) (lf 138004682899566) (lf 958517) (lf 958517))) (node (node (lf 85231410240267290920763402) (lf 868363) (lf 828759099197227040) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 112163071557696) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1130534358286712852) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 765702099425329160) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 1117015862219309152) (lf 936842192121839654) (lf 53330676293661)) (node (lf 55531042054213) (lf 8486484160886587736122) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1103489671851704356) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 972888576092618760) (lf 3473717) (lf 3473717)))) (node (node (node (lf 352267) (lf 3441009) (lf 999910177346502668) (lf 352267)) (node (lf 90068884532267570048622602) (lf 7527136367765052981292) (lf 882809992917844030) (lf 90068884532267570048622602)) (node (lf 981897982089117834) (lf 1026940568519524438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 134706147819630) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 94567060389932) (lf 114361558548502) (lf 10134659219)) (node (lf 4362477613) (lf 1026930672914726964) (lf 972891882278027338) (lf 4362477613)) (node (lf 48933972254741) (lf 16846143496) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988130267224) (lf 765688905285599240) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143888236565) (lf 102263910383674) (lf 972891879459455008) (lf 18143888236565)) (node (lf 864796144299262110) (lf 136352864600136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 23623114784) (lf 1103500666028621846) (lf 23623114784) (lf 23623114784)) (node (lf 3326221) (lf 882796790993436680) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454621) (lf 1026906483658752028) (lf 1044936279760633894) (lf 123708011454621)) (node (lf 1630279) (lf 1008911876090396736) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 101166210785318) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 6272559594774731063308) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 7010456379322219577356) (lf 1204357)) (node (lf 15235113123) (lf 8486421093999130017820) (lf 1044957170481561638) (lf 15235113123)) (node (lf 40136939708425) (lf 1008916274136924232) (lf 40136939708425) (lf 40136939708425)) (node (lf 860261) (lf 1130512369530224682) (lf 860261) (lf 860261))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 8560081965106489327636) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1026915279752036396) (lf 118761215950936) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150621013826612281444) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 1130514570432561222) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 7113965579) (lf 999887088541499418) (lf 1237015)) (node (lf 29140480991253) (lf 125351037157428) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 134704134193164) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056429) (lf 792716001010696200) (lf 2056429) (lf 2056429))) (node (node (lf 121506572181645) (lf 1008918473160097803) (lf 8781442902787499622436) (lf 121506572181645)) (node (lf 7121298999747529801888) (lf 868438) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 1103509462390210586) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 1044931877552914440) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 828753600296828940) (lf 1409359877)) (node (lf 1026915284114751620) (lf 11543150636) (lf 122058140155952) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 112157300260940) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 1103490772168654896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 9060384779) (lf 999917874464882708) (lf 1302667)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 999907981678657598) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 134700509380616) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 1103500669518282826) (lf 2023603) (lf 2023603))) (node (node (lf 14564139157) (lf 14630469643) (lf 6125057710773940551712) (lf 14564139157)) (node (lf 105016045559963) (lf 105565599039546) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 138001058529300) (lf 121510733439131) (lf 121510733439131)) (node (lf 210014640652350) (lf 747685501624123400) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12819112095) (lf 7114244107) (lf 936857585150640164) (lf 12819112095)) (node (lf 13624729795) (lf 16643981418) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 1103500666699710496) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162411) (lf 891820483057057800) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3359079) (lf 114361558466572) (lf 188423)) (node (lf 3288653833) (lf 11543412780) (lf 8560181059691454447664) (lf 3288653833)) (node (lf 58829979607107) (lf 1008926169741606996) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 138001461477438) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 1008892084880637963) (lf 7231871356900223533078) (lf 3288604689)) (node (lf 11879702695) (lf 900825483422728244) (lf 1071971073677705284) (lf 11879702695)) (node (lf 941365585509941392) (lf 138001863180296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991351) (lf 1103509466550960216) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 16644137080) (lf 8560081971703559094304) (lf 102815008792731)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1103473178237517846) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 882795691481792520) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 1117019160754192486) (lf 7231916401692590342182) (lf 87046201075363972919820304)) (node (lf 125907571876035) (lf 9150611983537613340730) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1130514568150859812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 127557308317704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1400971) (lf 3539313) (lf 828747003763834900) (lf 1400971)) (node (lf 102816082649251) (lf 8265006130714777223212) (lf 122058542874686) (lf 102816082649251)) (node (lf 1495254455082893324) (lf 1117015860944044118) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040902862) (lf 1130514569895690302) (lf 16040902862) (lf 16040902862))) (node (node (lf 10403111059) (lf 94565113888779) (lf 999903580947726358) (lf 10403111059)) (node (lf 401425) (lf 112155823800372) (lf 1071975472529522776) (lf 401425)) (node (lf 12544308436063486509076) (lf 138004682096648) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775456473) (lf 114358604627976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1279039888305635348) (lf 105562176667712) (lf 7305658340891777351716) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 123158993305676) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 1130534358420930582) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 972868784883023880) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 112160655638556) (lf 8560145025396877279270) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 105560230510656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1103490771497566246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 7231790286609372577804) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 999883789067042828) (lf 1204359)) (node (lf 29140078338083) (lf 85769021194268) (lf 1044936280029069354) (lf 29140078338083)) (node (lf 57730333745221) (lf 981894677043822664) (lf 57730333745221) (lf 57730333745221)) (node (lf 860233) (lf 134705073963050) (lf 860233) (lf 860233))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 1044936278552674324) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 1008900880974135340) (lf 122060287705176) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 137999045009434) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 1103500669249847366) (lf 811091) (lf 811091))) (node (node (lf 1252047977422446598) (lf 12886007872) (lf 7305658335394219212826) (lf 1252047977422446598)) (node (lf 1387172460461588500) (lf 1035947767908483124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272265) (lf 138003608600588) (lf 15101272265) (lf 15101272265)) (node (lf 2105581) (lf 114359275798536) (lf 2105581) (lf 2105581))) (node (node (lf 8117414157133615939724) (lf 5772050443) (lf 114361558663204) (lf 8117414157133615939724)) (node (lf 9445602264933327044768) (lf 126458467762266) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106993846205060452603936802) (lf 1130496975696117792) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3490077) (lf 13960151048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 8560036924712169029644) (lf 2483134469)) (node (lf 1368103) (lf 94563637559340) (lf 936853187909369904) (lf 1368103)) (node (lf 8560262142083443769540) (lf 9150566957436944203852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13355938164705535279146) (lf 138002669371440) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433735) (lf 10470088732) (lf 936833394954944534) (lf 1433735)) (node (lf 1433647) (lf 12885426228) (lf 999917877283455038) (lf 1433647)) (node (lf 16040714439) (lf 134701180551176) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 134704671621208) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320429716) (lf 15033524320) (lf 8560027928508030550048) (lf 972878685320429716)) (node (lf 105015911211163) (lf 12482953274) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1130514567077117972) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 882793492458504200) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 1026940568519524363) (lf 972891879727890468) (lf 14966579355)) (node (lf 15235375299) (lf 8486403096093294919738) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 1130534359092019232) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309867) (lf 122058944577544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3391851) (lf 7305766414088694906892) (lf 1368199)) (node (lf 7046832165) (lf 125355869110316) (lf 122059750768688) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 1026943867054456916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307430383788) (lf 138002266783818) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879587985) (lf 94561490010123) (lf 999890386807996438) (lf 11879587985)) (node (lf 12819226795) (lf 1008911876090232884) (lf 8781695121958818873412) (lf 12819226795)) (node (lf 1728595) (lf 138002265882632) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 138004683014254) (lf 974935) (lf 974935))) (node (node (lf 120409073885339) (lf 102260219002891) (lf 122058140024864) (lf 120409073885339)) (node (lf 4362592315) (lf 136352327729216) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 1130500273559961622) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227913) (lf 972867685371379720) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 7084324429206577840156) (lf 8560081975002093977638) (lf 106113677910173)) (node (lf 125907571875973) (lf 900825484228100160) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 134705073913892) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 1071975465952673800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42333143932933) (lf 3375481) (lf 7969732111551181389844) (lf 42333143932933)) (node (lf 837764100167843978) (lf 9150449846254446313516) (lf 114362364133444) (lf 837764100167843978)) (node (lf 121510062301387) (lf 136347495776342) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407076245678) (lf 1103509464806129726) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 102258474123275) (lf 999906879482658838) (lf 14161240211)) (node (lf 105564995961004) (lf 1035940071326974004) (lf 1071978771601277016) (lf 105564995961004)) (node (lf 12618104419557713788950) (lf 1130488178260787212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956185273) (lf 675621309442588680) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223397525) (lf 105560230330379) (lf 8560036937906308562980) (lf 88521223397525)) (node (lf 106115691421881) (lf 136353133035596) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025113761) (lf 1130496975293464602) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 792726996127137800) (lf 3195157) (lf 3195157))) (node (node (lf 3422871587) (lf 123155772080156) (lf 999906880556400678) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 1008911876761583680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 138002669289510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 6493929530858903093260) (lf 548869)) (node (lf 11476967587) (lf 7379535384781250838556) (lf 972891879862108198) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 8486421118188385828936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274597) (lf 1103512761730449446) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 7969741118750436147220) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 918828887621337132) (lf 114362498351174) (lf 24741897609229)) (node (lf 112713566560397) (lf 1035947768177016922) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370664) (lf 134704134651972) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46732801187861) (lf 9060384820) (lf 972891878788366358) (lf 46732801187861)) (node (lf 1466419) (lf 123151745450036) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1130500272888872972) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 114359141564424) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230805) (lf 1008916274136809483) (lf 828759099465662500) (lf 121506572230805)) (node (lf 106115557171377) (lf 15435874388) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 1130511268944838682) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277079) (lf 855780690384781320) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7305631306099873546252) (lf 1597579)) (node (lf 6778429477) (lf 9150566931048665137180) (lf 122059750719530) (lf 6778429477)) (node (lf 12101532535098123517960) (lf 9150611991234194735176) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835899593) (lf 1130534359763107882) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647215) (lf 3506559) (lf 936857584076898324) (lf 647215)) (node (lf 130304007577765) (lf 981879283881033772) (lf 1071984267011932264) (lf 130304007577765)) (node (lf 5302214727) (lf 16846143605) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 1103509465343000646) (lf 2056437) (lf 2056437))) (node (node (lf 12416376981) (lf 13690830855) (lf 122058139975706) (lf 12416376981)) (node (lf 34638576050203) (lf 123152416636980) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1130488178797658132) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 792718200033984520) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 9060565076) (lf 936853187104063524) (lf 2214846487)) (node (lf 6644342851) (lf 15033253984) (lf 6644342851) (lf 6644342851)) (node (lf 15504007331) (lf 1103489671583268896) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 882809985133166600) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 828759097855049740) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1035922479140732972) (lf 936856486444302384) (lf 1035923583015338118)) (node (lf 1044953874766045380) (lf 1035940071595622476) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315742797) (lf 1044931878425788464) (lf 7315742797) (lf 7315742797))) (node (node (lf 7600842271574581133446) (lf 918820094950866972) (lf 7305631311597431685142) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 14630469684) (lf 999907982081310788) (lf 3154468903)) (node (lf 123709085573321) (lf 134701985955848) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 138004280246376) (lf 991349) (lf 991349))) (node (node (lf 32437539397651) (lf 15436177510) (lf 936839992695898144) (lf 32437539397651)) (node (lf 9224218816401005428890) (lf 12483117114) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 138003608666132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 122056528363528) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 123154362876000) (lf 1044957170347343908) (lf 1318945)) (node (lf 46734412128323) (lf 1116994970223018042) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003056068993060733092) (lf 1130500274499485732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 1044943972181000200) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3285391) (lf 936857583540027404) (lf 1138699)) (node (lf 58827831877675) (lf 7379535393577343860780) (lf 8781623053369664536624) (lf 58827831877675)) (node (lf 927853687049044106) (lf 126450951569492) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909415) (lf 16443490488) (lf 909415) (lf 909415))) (node (node (lf 1812111379) (lf 837764092583575563) (lf 999895884366217238) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 109956934729780) (lf 999917877820325958) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 138003205521416) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 720652908340805640) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618171440365453450) (lf 1026922976333217803) (lf 8560172043696106668064) (lf 8043618171440365453450)) (node (lf 864796144299262110) (lf 125357748158536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 1130514567211335702) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 792724797103849480) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 85767544537116) (lf 114361558679590) (lf 15100813469)) (node (lf 1026930679425286276) (lf 8412634137495366893632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288167) (lf 1130496976098770982) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375425) (lf 5903624713299868942348) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 6125012663782550487052) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 864776897476165660) (lf 999917875672842278) (lf 12013854883)) (node (lf 1646665) (lf 1008916274136907848) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 1130507971483648042) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479093893) (lf 3375485) (lf 999892585697067028) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 9150503889449974857772) (lf 1071965575314260038) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 1035951066711900256) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317388120112) (lf 1103509465208782916) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 10537312403) (lf 119852807651339) (lf 828750302701420570) (lf 10537312403)) (node (lf 12550824099) (lf 136347495596084) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1130512367516958732) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 720658405899026440) (lf 2056379) (lf 2056379))) (node (node (lf 103914654638221) (lf 112155823800331) (lf 936845490522554404) (lf 103914654638221)) (node (lf 141300197695665) (lf 15033172054) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 114359545012250) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244315) (lf 114361020841992) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 828752500785184780) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 9150611967044938924060) (lf 891813893100847152) (lf 125905692565637)) (node (lf 119311039013063) (lf 1008918473160163404) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080077512) (lf 1130507971886301232) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302673) (lf 1105931) (lf 122059750539284) (lf 1302673)) (node (lf 130303739076749) (lf 1008900881645305900) (lf 999906882167013438) (lf 130303739076749)) (node (lf 14027448519) (lf 137998641561608) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 114362766237770) (lf 2056439) (lf 2056439))) (node (node (lf 14564139159) (lf 1106006) (lf 936859783502839834) (lf 14564139159)) (node (lf 1414164371814563866) (lf 1117018059967332404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 1103478675661520916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9445858999802391134396) (lf 114359544266760) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 4228112407) (lf 119852807929867) (lf 7453367401470543560740) (lf 4228112407)) (node (lf 13624713411) (lf 136354743648356) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 114359947665440) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260711) (lf 972881979022753800) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 8560081960708442816524) (lf 13221798021)) (node (lf 3288653861) (lf 105564659515436) (lf 936857585955946544) (lf 3288653861)) (node (lf 50032947060803) (lf 125351037157460) (lf 50032947060803) (lf 50032947060803)) (node (lf 892973) (lf 1103512762401538096) (lf 892973) (lf 892973))) (node (node (lf 3288473613) (lf 85770967367708) (lf 6493992586751244533782) (lf 3288473613)) (node (lf 7449468967) (lf 868404) (lf 972891881875374148) (lf 7449468967)) (node (lf 123709085524113) (lf 134702925594632) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 122060287156312) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 1138794) (lf 7231916398394055458848) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 12885590080) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1130488178931875862) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 792723697592205320) (lf 3293443) (lf 3293443))) (node (node (lf 10625612834976808796176) (lf 125351439925259) (lf 999892586905026598) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 981886980462428218) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1103490771363348516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506485) (lf 1044946171204288520) (lf 3506485) (lf 3506485)))) (node (node (node (lf 614411) (lf 3457393) (lf 999917873928011788) (lf 614411)) (node (lf 90068884532267569981440010) (lf 864785692092792876) (lf 891817192172601406) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1117012562409111638) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 138004682702958) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 1026915279751708679) (lf 122058139942934) (lf 10403094675)) (node (lf 401453) (lf 1035937872303685684) (lf 122059750981706) (lf 401453)) (node (lf 12544308436063486623812) (lf 134705744510984) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956300009) (lf 792710503452475400) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143888236557) (lf 900825483422728203) (lf 122059750637600) (lf 18143888236557)) (node (lf 105565935485086) (lf 13690896460) (lf 105565935485086) (lf 105565935485086)) (node (lf 193520556769312) (lf 134705073799190) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 891803990382395400) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 102265050841116) (lf 1071957877524906022) (lf 15100813457)) (node (lf 47834058006599) (lf 1035933474257272896) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 134702523793446) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 6493920523659648335884) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7305604284502109274124) (lf 1335429)) (node (lf 8338730055520019054755) (lf 85767679016988) (lf 828759099868315690) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 109958277021768) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032805) (lf 1103492970789290026) (lf 8121032805) (lf 8121032805))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 891813891221798932) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 1035922479140995116) (lf 14899871928) (lf 103915728511147)) (node (lf 130305886822541) (lf 1117018059967381604) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 114362497802310) (lf 974947) (lf 974947))) (node (node (lf 1252017190627065862) (lf 136348502523956) (lf 7231862351899992031258) (lf 1252017190627065862)) (node (lf 1387172460461703204) (lf 136347495612468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 138002669076492) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056413) (lf 101165136265224) (lf 2056413) (lf 2056413))) (node (node (lf 6936696433977169445004) (lf 1026932874287022156) (lf 855785095276511268) (lf 6936696433977169445004)) (node (lf 9445602264933595545776) (lf 16643981398) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 104465953177608) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7305658327697637818380) (lf 2483101701)) (node (lf 125355399856260) (lf 864785690750517292) (lf 1044936280431722544) (lf 125355399856260)) (node (lf 128107132035269) (lf 1117004865827668044) (lf 128107132035269) (lf 128107132035269)) (node (lf 58830516477995) (lf 1130512369932877872) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 136348502523915) (lf 8560262109091584475156) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1035922479409578028) (lf 972891881472720958) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 137999044263944) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 122059347632202) (lf 2056419) (lf 2056419))) (node (node (lf 14564139169) (lf 14630871130) (lf 6493992592248802672672) (lf 14564139169)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 1130507970007253012) (lf 121510733373595) (lf 121510733373595)) (node (lf 25636552766) (lf 765699900402040840) (lf 25636552766) (lf 25636552766))) (node (node (lf 14966595743) (lf 136348502523990) (lf 7969885242734605287460) (lf 14966595743)) (node (lf 14161600707) (lf 7379562422871689527354) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 122056529059872) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 909834881834975240) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3424615) (lf 972878683977744396) (lf 319495)) (node (lf 7046832167) (lf 11543429164) (lf 8781541988576371720240) (lf 7046832167)) (node (lf 99739700883462732043010058) (lf 1035947767908483156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 134703329247300) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 85769020735499) (lf 7305658333195195957270) (lf 10805715085)) (node (lf 12819243183) (lf 918839882200645684) (lf 999917877686108228) (lf 12819243183)) (node (lf 1008921229322190992) (lf 134703462531080) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 134705745477736) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 864793387331960843) (lf 891813892027105312) (lf 120407194837147)) (node (lf 864795044787617948) (lf 125357211287616) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025195727) (lf 1130494776001740822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 891802890870751240) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 136348770959466) (lf 7305703377987562766374) (lf 10625756967207516225552)) (node (lf 125907840311491) (lf 1035930175990972474) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 134704134389796) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 130855843250184) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1663115) (lf 3359091) (lf 936833394820726804) (lf 1663115)) (node (lf 6862972516324592599178) (lf 8412580083304722071596) (lf 1044939579503476798) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 125351439925334) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902830) (lf 138002669486142) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013723795) (lf 1105972) (lf 7453367393773962166294) (lf 12013723795)) (node (lf 106114751783085) (lf 112155958018100) (lf 127558248693864) (lf 106114751783085)) (node (lf 48934106488855) (lf 1103463281961631756) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 972854491231649800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279039888305635340) (lf 105558888153099) (lf 936839992964333604) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 125358016593996) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490649) (lf 1130491477735243802) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293455) (lf 122056931065864) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 10469670940) (lf 7305793449980110340134) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8486484164185122619456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1130512369261789222) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 7305577262904345001996) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 8559982881516640485388) (lf 1335431)) (node (lf 3557138469) (lf 1008892084881113116) (lf 936856486041649194) (lf 3557138469)) (node (lf 48933166948361) (lf 9150566955237920948296) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 138003608846378) (lf 8121032777) (lf 8121032777))) (node (node (lf 253969) (lf 3383707) (lf 936853186030321684) (lf 253969)) (node (lf 95119232770189) (lf 1026915279752052780) (lf 1044953873154637912) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 137999447662624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 1130522267014070342) (lf 811059) (lf 811059))) (node (node (lf 10256777031044682629126) (lf 12885426187) (lf 936839992293244954) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 119853881704500) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 1103509461450686476) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 972859988789870600) (lf 2105565) (lf 2105565))) (node (node (lf 8117414155484147122316) (lf 119852807913479) (lf 972878685588357156) (lf 8117414155484147122316)) (node (lf 9445602263833815416992) (lf 14630600794) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 1103478676466827296) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 118759604551688) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 828755799320117260) (lf 4630618117)) (node (lf 3154436131) (lf 94563771777068) (lf 7969849220534656024624) (lf 3154436131)) (node (lf 972891882211819716) (lf 1008918473831350348) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13355929156955920744490) (lf 1103500667773452336) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695879) (lf 10469212171) (lf 999883789738131478) (lf 1695879)) (node (lf 3288719403) (lf 13422362676) (lf 1044957172092174398) (lf 3288719403)) (node (lf 16040845519) (lf 137999715434504) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 14899871861) (lf 1859763) (lf 1859763))) (node (node (lf 118759605059732) (lf 15301927012) (lf 6494001599448057430048) (lf 118759605059732)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 114359142359060) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 891800691847462920) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095703) (lf 1035947770123173978) (lf 122059750670372) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 900822187169611834) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 1103473179177041956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 1044942872669356040) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3441003) (lf 999903580276637708) (lf 1630343)) (node (lf 7046733833) (lf 126455380754476) (lf 1044949474571255856) (lf 7046733833)) (node (lf 120410416455883) (lf 123152416637012) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 13960151157) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 11543830572) (lf 828759098526138390) (lf 14027071633)) (node (lf 16040452267) (lf 1026926274868150324) (lf 8560199086184591867974) (lf 16040452267)) (node (lf 5839167571) (lf 13959602184) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1103512766159634536) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 102260353220619) (lf 1044936279357980704) (lf 120409073868947)) (node (lf 4228341807) (lf 112163608428616) (lf 4228341807) (lf 4228341807)) (node (lf 123160269373598) (lf 1130507970141470742) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260681) (lf 122056796831752) (lf 3260681) (lf 3260681))) (node (node (lf 123705863954589) (lf 774704903452196892) (lf 855785095410728998) (lf 123705863954589)) (node (lf 125907840311429) (lf 900825485704495168) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 138003608797220) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244351) (lf 127558247841800) (lf 3244351) (lf 3244351)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 999889287162134548) (lf 42334217805837)) (node (lf 837765199679471754) (lf 900814489111822380) (lf 972885284000301124) (lf 837765199679471754)) (node (lf 130306155323595) (lf 1008926170412744794) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 1130531062570352702) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 8560172038198548529174) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 112157300195380) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511405016791359471638) (lf 1130491476795719692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956054201) (lf 720657306387382280) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223397517) (lf 918844284206678088) (lf 8781397866791225835556) (lf 88521223397517)) (node (lf 106115691389105) (lf 704596) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 1130500273828397082) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227925) (lf 891806189405683720) (lf 3227925) (lf 3227925))) (node (node (lf 6644097059) (lf 125354795368476) (lf 936857585284857894) (lf 6644097059)) (node (lf 113812943986883) (lf 1026926275271098432) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870067985174806694) (lf 1103500667102363686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 999880490532110348) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 7231799293808627335180) (lf 286739)) (node (lf 12013838499) (lf 837755298235498524) (lf 122059750686758) (lf 12013838499)) (node (lf 1035937878814244998) (lf 9150503904843137646664) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032807) (lf 1130534359494672422) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293082253) (lf 3539321) (lf 999890386673778708) (lf 95118293082253)) (node (lf 26941055082509) (lf 8265060173910305767468) (lf 972886383511928902) (lf 26941055082509)) (node (lf 130305886871693) (lf 1117012562409242714) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479536) (lf 1103500669115629636) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46732801122309) (lf 5637570571) (lf 122059750555670) (lf 46732801122309)) (node (lf 3959857203) (lf 125351037141044) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 134702523580428) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 972858889278226440) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914386186381) (lf 1026930675263766600) (lf 7010555471708161441828) (lf 103914386186381)) (node (lf 106115557171361) (lf 868436) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005191888) (lf 1103490770692259866) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293463) (lf 882802288551657480) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3490135) (lf 936836692818788364) (lf 1335443)) (node (lf 6778298373) (lf 8412724189696705167388) (lf 1044949474168602666) (lf 6778298373)) (node (lf 114912455614661) (lf 1035937872572366920) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 101166881873968) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 999907978860085268) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 9150566939844758159404) (lf 7305793463174249873470) (lf 103915728511117)) (node (lf 7449731147) (lf 134699569741832) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130531063107223622) (lf 2007267) (lf 2007267))) (node (node (lf 14563860629) (lf 13690830859) (lf 7305793443383040573466) (lf 14563860629)) (node (lf 32439015923739) (lf 1117015860944044084) (lf 32439015923739) (lf 32439015923739)) (node (lf 190221619183690) (lf 1130491477332590612) (lf 190221619183690) (lf 190221619183690)) (node (lf 1941725) (lf 882790193923571720) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 7114227723) (lf 999903581887250468) (lf 4228128799)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130511269347491872) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 891817184522125320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 7231916387398939181068) (lf 13221601413)) (node (lf 126455045701766) (lf 94565113954348) (lf 7969876242132420296752) (lf 126455045701766)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1103509463866605616) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187857) (lf 918820090991050763) (lf 936836693489877014) (lf 1187857)) (node (lf 4228243499) (lf 15033172020) (lf 8560181070686570725444) (lf 4228243499)) (node (lf 123709085556937) (lf 138000520839176) (lf 123709085556937) (lf 123709085556937)) (node (lf 958565) (lf 130855843307630) (lf 958565) (lf 958565))) (node (node (lf 50029725442067) (lf 868359) (lf 8560036935707285307424) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1103509461987557396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 1044923081459761160) (lf 3219847) (lf 3219847))) (node (node (lf 53328528793629) (lf 123152416636939) (lf 8781695104366632828964) (lf 53328528793629)) (node (lf 46734412161093) (lf 1026922976333447226) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 134702523777060) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 1071965570347876360) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106507) (lf 3375473) (lf 7969885229540465754124) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 1071978768916922416) (lf 90067113590792198824411146)) (node (lf 981897982156300426) (lf 136347495776340) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 909391) (lf 16846143672) (lf 909391) (lf 909391))) (node (node (lf 1812127763) (lf 864785695515344940) (lf 8781442895090918227990) (lf 1812127763)) (node (lf 1450033) (lf 981894675969933364) (lf 8560262136579375169606) (lf 1450033)) (node (lf 14698569875) (lf 14899126280) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 738667307118723080) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618172539877081226) (lf 102261695397895) (lf 936857584882204704) (lf 8043618172539877081226)) (node (lf 105565935583406) (lf 126457259802696) (lf 105565935583406) (lf 105565935583406)) (node (lf 23623114840) (lf 114359276576790) (lf 23623114840) (lf 23623114840)) (node (lf 3260685) (lf 101166210138120) (lf 3260685) (lf 3260685))) (node (node (lf 106113677893777) (lf 85767678754844) (lf 972878685722574886) (lf 106113677893777)) (node (lf 1026932878448541828) (lf 8486421113790339317824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 1103478676869480486) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 6051198665889813790732) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 6272586616372495335436) (lf 1106053)) (node (lf 15235080355) (lf 7527172387765978988572) (lf 8560262118987189125158) (lf 15235080355)) (node (lf 48933166964805) (lf 109958277005384) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 1103489672254357546) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552835717) (lf 3391869) (lf 828759098391920660) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 94563772039212) (lf 114362766786634) (lf 11068532859376786292748)) (node (lf 121510062301325) (lf 1117015860944126048) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 1130531062973005892) (lf 974965) (lf 974965))) (node (node (lf 10537312389) (lf 125351036878859) (lf 7305631313796454940698) (lf 10537312389)) (node (lf 12550824083) (lf 119852807929908) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 1130514566540247052) (lf 53332287332425) (lf 53332287332425)) (node (lf 25502318700) (lf 738672804676943880) (lf 25502318700) (lf 25502318700))) (node (node (lf 121506840682637) (lf 112155958018059) (lf 7969786163542802956324) (lf 121506840682637)) (node (lf 141300197695649) (lf 15301640278) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397715736690848) (lf 138002669191194) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277083) (lf 972874282441244680) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3440987) (lf 8560027917512914272268) (lf 1089541)) (node (lf 94569074278532) (lf 1035913683316555804) (lf 114361558761520) (lf 94569074278532)) (node (lf 128107132035271) (lf 1026932871938080844) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030211084363) (lf 1103489672657010736) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433745) (lf 105562176487435) (lf 1044949472692207636) (lf 1433745)) (node (lf 6936768500368374268044) (lf 8486529189186280128556) (lf 936857586895470654) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 134700240912392) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 134704134701130) (lf 2023651) (lf 2023651))) (node (node (lf 12416458901) (lf 1138774) (lf 972891879056801818) (lf 12416458901)) (node (lf 1414162721943142426) (lf 126450951569460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 1130500273425743892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986864191) (lf 122056125661192) (lf 7986864191) (lf 7986864191))) (node (node (lf 10805829787) (lf 123154362794070) (lf 936856485638996004) (lf 10805829787)) (node (lf 14161584323) (lf 15435907174) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 134704134357024) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309863) (lf 122058541875208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3506533) (lf 882806691430170636) (lf 1105927)) (node (lf 2617548809) (lf 109962706092076) (lf 7969885249331675054128) (lf 2617548809)) (node (lf 58829979623499) (lf 7114244180) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 1130534360165761072) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 85767678558219) (lf 936838892513165334) (lf 2214731785)) (node (lf 7449600047) (lf 16643981364) (lf 122059750932548) (lf 7449600047)) (node (lf 1008921229322191048) (lf 138001460477960) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007269) (lf 134705074339928) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897477251082) (lf 16644104312) (lf 7305703374689027883040) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 12885606464) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1130491477466808342) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 101166075904008) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 1117018061242564708) (lf 828759099599880230) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 9150593969139103825978) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1130512369127571492) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522869) (lf 118761215164424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155211) (lf 3482023) (lf 936831195797438484) (lf 1155211)) (node (lf 102816082665643) (lf 864785692227010604) (lf 114361961480254) (lf 102816082665643)) (node (lf 42336231399437) (lf 1026943867054456918) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 1130511271360757822) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 1026915279751708683) (lf 1044936278686892054) (lf 12013707411)) (node (lf 4362477613) (lf 109958276907060) (lf 122060287901784) (lf 4362477613)) (node (lf 12544308436063486623764) (lf 138004279394312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956299993) (lf 891789696731021320) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 15944730714125) (lf 918839882200645643) (lf 6494001601647080685604) (lf 15944730714125)) (node (lf 105015844126878) (lf 13690912844) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025212121) (lf 138003608682518) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211535) (lf 909818389160312840) (lf 3211535) (lf 3211535))) (node (node (lf 15101075617) (lf 105563585773596) (lf 936853187238281254) (lf 15101075617)) (node (lf 56630687899719) (lf 105560230494272) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 138001058676774) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 7453178237092054122508) (lf 1597573)) (node (lf 1351717) (lf 1026906483659014172) (lf 8560081977201117233194) (lf 1351717)) (node (lf 48933166964745) (lf 1117002666804428872) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 1130514568553513002) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 114361558532116) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 94565114216492) (lf 127557308973160) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1117019159479009382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 134704134668358) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 12482723851) (lf 7305649328194964455450) (lf 10256777031044682629126)) (node (lf 1387172460461703188) (lf 1008926169741606964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900407449987498056) (lf 1103500665357533196) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056381) (lf 882787994900283400) (lf 2056381) (lf 2056381))) (node (node (lf 8117288054694580748428) (lf 112157300195339) (lf 882806693040783396) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 123159932829786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181475939) (lf 1130493677161185312) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 107764488110088) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 936839991353720844) (lf 4630585349)) (node (lf 1026915284114751620) (lf 900814488306352172) (lf 1071957878195994672) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 8486484170782192386124) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535475786) (lf 1130514568956166192) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695883) (lf 774704900767711243) (lf 1044957169273602068) (lf 1695883)) (node (lf 8707709974640019669132) (lf 1116987273641803820) (lf 122059750883390) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 134700912082952) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 138003609108554) (lf 2056403) (lf 2056403))) (node (node (lf 101165808402580) (lf 15033491552) (lf 7231862355198526914592) (lf 101165808402580)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1103490770289606676) (lf 122610245066955) (lf 122610245066955)) (node (lf 25636487230) (lf 792721498568917000) (lf 25636487230) (lf 25636487230))) (node (node (lf 10671579287) (lf 136348770959446) (lf 8560181053094384680996) (lf 10671579287)) (node (lf 15235342531) (lf 8043645209526441345082) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 138003608764448) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244331) (lf 114362363183112) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3457383) (lf 122058139861004) (lf 581639)) (node (lf 7046750217) (lf 119858310889516) (lf 936859784979234864) (lf 7046750217)) (node (lf 99740291179273090748661770) (lf 119853881704532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 134703463465030) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 936839992024809494) (lf 11879456909)) (node (lf 16040468655) (lf 105558753935412) (lf 8560262135479863541828) (lf 16040468655)) (node (lf 1008921229322158224) (lf 138001997414408) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 138004280361064) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 900822184887795723) (lf 114361558630432) (lf 102814874558611)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1130496975025029142) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 909817289648668680) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209168) (lf 774704901304713244) (lf 936845490656772134) (lf 10625756967207516209168)) (node (lf 125907840344261) (lf 1116994970223198266) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 138002669273124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 122060286918664) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155085) (lf 3391859) (lf 936836693355659284) (lf 1155085)) (node (lf 783720904639398026) (lf 8486367059599694495788) (lf 1071961177267748926) (lf 783720904639398026)) (node (lf 1495254455082844172) (lf 1117018059967332438) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 131407076245678) (lf 1130522266477199422) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 425995) (lf 936856484699471894) (lf 14161207443)) (node (lf 106114751766673) (lf 1008918473160097844) (lf 130856783577198) (lf 106114751766673)) (node (lf 47834326425623) (lf 1130484879725854732) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 122055186022408) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279038238836817932) (lf 981890277923356683) (lf 7969741127546529169444) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 126457528238156) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 1130493676758532122) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 1044926379994693640) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 10469687324) (lf 936856485773213734) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 981890278997311552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 1130514568285077542) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 7453151215494289850380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 8781343810401557757964) (lf 1597575)) (node (lf 3020201989) (lf 1026906483659030556) (lf 8560172049193664806954) (lf 3020201989)) (node (lf 57729259970569) (lf 8486511190180933402696) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 1103509463463952426) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385041) (lf 3408255) (lf 936856484565254164) (lf 385041)) (node (lf 130303739125925) (lf 94565114232876) (lf 1071975470918910040) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 137999716098084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 122059079196742) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 12886040640) (lf 999890387076431898) (lf 10671546515)) (node (lf 16644571321) (lf 1117012562409111604) (lf 16644571321) (lf 16644571321)) (node (lf 16711885001) (lf 1130534357749841932) (lf 16711885001) (lf 16711885001)) (node (lf 2105533) (lf 122055857192968) (lf 2105533) (lf 2105533))) (node (node (lf 8117414157133615890572) (lf 119852807913483) (lf 122058140057636) (lf 8117414157133615890572)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130500274231050272) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 14899675144) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7453250294686092181516) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 981879282806980652) (lf 999903582692556848) (lf 10847144907794593103878)) (node (lf 1044949476249747652) (lf 9150593979034708475980) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 122057602801712) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 10470121500) (lf 6125039690877872898070) (lf 1433759)) (node (lf 3288719399) (lf 13690830900) (lf 8781695118660283990078) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 134701314785288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 16443490512) (lf 1728691) (lf 1728691))) (node (node (lf 118759605141654) (lf 15301959780) (lf 828753601639006240) (lf 118759605141654)) (node (lf 9224227824150620029098) (lf 123157785346106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 134704134258708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303889002688) (lf 909815090625380360) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966579351) (lf 119853881704459) (lf 1044949473765949476) (lf 14966579351)) (node (lf 1613893) (lf 8043699252721969889338) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1130494776941264932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391789) (lf 114362497417224) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899020805) (lf 3457387) (lf 7305793435686459179020) (lf 4899020805)) (node (lf 7046832137) (lf 11543593004) (lf 1071971072335527984) (lf 7046832137)) (node (lf 120410282221763) (lf 1117015860944044116) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 16443375800) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 11543085067) (lf 7231916392896497319958) (lf 14027202705)) (node (lf 12819226791) (lf 105560230330420) (lf 972891882009591878) (lf 12819226791)) (node (lf 6107603027) (lf 16443375624) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 666609712007053320) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 981886982408585274) (lf 7305766425083811184672) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 13422461000) (lf 4228341791) (lf 4228341791)) (node (lf 1008928926708908190) (lf 1103489670912180246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326217) (lf 1044925280483049480) (lf 3326217) (lf 3326217))) (node (node (lf 12953329823) (lf 8412490002516081475612) (lf 882806693175001126) (lf 12953329823)) (node (lf 1026932878649893058) (lf 918839882737614912) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777095) (lf 1103509463061299236) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 1071984262045827080) (lf 3277119) (lf 3277119)))) (node (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 6494001592850987663380) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 900814489246040108) (lf 122058945527876) (lf 1417261)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976937) (lf 1130534361105285182) (lf 7449976937) (lf 7449976937))) (node (node (lf 1220629) (lf 109960223064116) (lf 936857584211116054) (lf 1220629)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419007622332438) (lf 1130493675819008012) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136904835801273) (lf 747678904554258440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914654638235) (lf 109960223178824) (lf 828755800930730020) (lf 103914654638235)) (node (lf 106115691389089) (lf 14630469716) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890896033) (lf 134702523695130) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 114360618139656) (lf 3162391) (lf 3162391))) (node (node (lf 3422904355) (lf 126454307012636) (lf 7969885243834116915238) (lf 3422904355)) (node (lf 127007083520195) (lf 1035933474525855808) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 138003608813606) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 8559955859918876213260) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c3b687430f3e52249f28d98a9131c34385836706e207542b285591bfd521e38584a7095237dc9be8df4823b014c053943b023952160688cc0a9071c2c2b18dfea9030c549d1832aa8ff22743e8543381a20334a1993eb195151f6385807526fa119c686847f1d3151ee06980d1197151e69db86e6a8ef4fb40688cc2a8eb06940d48d748ec7222c3b153218d421c3c9908874a8e71d5439a54718d8a1d549dc546fa60e211aa36ce9928c63b02a35c0d928d3011404954678f52519644587b4a8c712e4a2754618cc22ad2a2fc1a302da029c040945d8eda22243b0545b8e1a19845ea53eb89564faaa2cc4a709523a4aa2bc771014d515605383f50ee21ff643c87f88f5f1ebc41b87fca8a7015402b8df4a8a307cc13e53eb80de1c2c9f554418e2e1c443869440a89f1c2c2b1544da7820b6ca25c02704f95126a0b8d9ea88f1c2c25384a9288738dc9be8e34a7c301c49f05423a6fa3a8a9fdce6d28464feca21544581ce50e2a15c70d03660dbaa12c075095603129fdd41327da0b7c02d870d0e164fec1b78243016603040d081c1005607cc101846b284a390c0298e1d1d6e50ac140828319fd508e16f805b279e508aa21c7170e221c34a1481b328830e741b3543fa876029aa1cd439014d50f643c8782a8771e0c43c8770a8731dcc9b78114a86f18cc6b2543580d201ac6bd543381a23382a18c045045d089e444877e843f087c113822314854f7e05393df0ead508ea11942d85be509e02d8242a8470b7c03794231cda1c2c0159429018206840e081b308d638740f9942700a63774a168e42a85f21943c7542d84b20a0466d942b859201ac253863304d21ed43a3876f014e034c6db542985be4fe2a13c2df0e1a0dbca12c1c1037a35baa11c70d041609f2748c1f700d6123423f8e911d7201041d1800ca8431c341be8366a83f0b549fc541d86e20d9aa0dc2df06dd50660d48114a82f05f4a0047a791121e9aa0ac88b0f15504e38b87130e1a0ad415c807305b6503aa08c2b9281f081413e540d896a158a3fac8890fe9502e3c5940991161dbaa03c1b30e1a0b541c1836aa80b0734a01c0a727be1e7aa00c70d0e164ffe0388162a7bb4f740b6806f1a3d4ff61b782d507394fee38681b306fe0daa9fcc70d06dd4fde0dc93c0a7eb1e1443287aca7e71dfc4448756a7e31e849f7c88b0ef54fb6386823980e608e29f5c47f08cd1d3e3a787aea7d3227c42dc89110b54f86386870b27c108e616d8278846308c400a8238a7cf1c349f2c37f06cd4f8e03893e09cdb4f5c73653e181e6059a9efc8890ed94f760b4816b02da352c68f93db8086024a9ecceab26fa3ae29ebc70d017202ec1b74e6d9cda0b7c16a8e071c9e094c6794e6d8e1a0d9c6798e6d06fa393c12982591c0e4f569e78de2a7a702bc1b753d180b60b7c9e7c20304854f361298e4e90db1a1c3a8c75110d94f2e98486e4a79301741d58406a78f005c015822ea78b1b649e1c7330eab226c3aa888d911a1c3a9e0c70d0e164efe0388166a77b12e42b1530b8da64c2a1b4c4b90b0d0d9e1b480bf06cd4e2628a861727114e8e9d187d0a777083410786c0a7270d442a993928ea71d4c44253b98da61cd29dbc87d276b22443e353b38d92137427753b18dba0fbc27c53af818615829d2c70f0ad64e9444753ad8eaa1f929d5c5690d92137441e881909dd4ea6178932ea74f159c40b93a5912220ea9d1c89d0f894d8618b87c98e1e4d843e453a18d8a1ba29cfc7971033220440c539d902a20ae44e882aa73707ac2c84821913a20829ccc70d06820d0c1868276a72f1e5c9cac8810f914e4e0f3808903354e461a8872ca71f0b6c13a538d85b209da9c5c7310d0a226c44e8866a7131b949c3c56709b321fc440883c899f133c05884d8a70b1b2428284dd09d94e0e009802907c14e06103820526f14dfe1a0937900e6081416d82768b0b0ecc2c2537d80ea12cc1d9846aa6f74dec7e747098e721c229bdcfd3082a3efa1a2c70d06960d129bcc70d06894dde05680b10ab54dd61a7872ca6e7017420153718ff64dbe4328784a6db17642f186c0a6d706fc0905369816e02f401653678c924d9636385af26c71c3c42593619102224a9afc20704121b029aec05d0966100a9adc07519d612d4235535980ba1c0436f840aa6af12f40625071a16641c427a90a6a6ab1cec38453538dbe1c1a9a8c02902214d3e2a784a0a69b02ac05c81f0a697146438453498cb21cb29a3c6cd0e114d162bd9343895e135a9a0c301267f02fc0f8533d8c5a18a436f87050e221b0299dc0db07160c0299cc2d70cf5161603a84b308c515fe2c2857f0e594cde2bc85710e594cd625784d7015a157a998c075075a4cc22aec4ad00ba109c1d584048ab315740608558a66706d42bd84af0abd4cc623c84ab08c54cbe3878375111e22443f3532d8cb21adc354932b8aa60d4c39653298aa61cb2993c44f0c8a4c9629393238e1e20ac990c89d11194c7e1058274a63b1914227863aa6371b1437385ab10fa21264488848a633194c98bc28d262b1c3c3e0886f11294c4e35b86a90cb24c462a7872ca61f113c296530d898a1334062530b8dce1ccc984c87b260f227444d530585c2090a981c6c50dd21a6418a53018c9a0bbc346424b84160b6412552ff89c2149a97ec2ef0c9a0a32372c6c50dc9) (ReplayFast.packedGroup 6 0x2fc05c93cea7ab02fc05c93d49d4f17bca908dcf04ba3a9aa92c41307e9548e2e58244aa43030405f85e10cf919b60dd93e11ade19b40dd951f84a6390aa8ec70b0e1a0d6c59e551b9b564df46d4466d817e02b418081af049e3b440dd83710cda37740dd94f51c39545e6cd94f51b2d3b4605680bf019e03246cb8ed119f919b60a18163035e06ec0d080c1017e014433688650f0a1e946db81a101660144385870d022a07340709516aa3309fc17c551782d20592336c2c503f201ac3b987ad014e08fc2e5866d0cfa3b6aa8ac0e7035201ac192814b29da544ea1e878ca81f4eb45dc47bb906e1eea6e2c70d1b8a3824039940ea9eb0814a7a551188d6374aa87c0c309ad543610282b48fff1f8c3ff550b8576035ca838de5058e37c4a84c37d0601541e037870d052e09e2a82c4a3290e381ca81c2d70cf15176a2e80a6aa03011414e94ff840a08baa7ec76f014d502e19280a72816052aa7dce09064a38b2a7cc073044553de06b82f8a9eb1c34039829304f55236024948ca9e70c940a554f180a2032403f806329df52143b254ed81ce0452a75c32504cd53a62708528a99f016ca6754e785aa0daaa72c0bf29a1538e0358266a9931b14a6454e1a78203b40cf54df85d60de2a6ec0710e2e1c54385870d00260124022816502ce06bc0cf54db81b60e2c4a354d786b60dd2111c70d04451f4e44887d2a9a7014406781a5039a0454a1e87a28f7321943dc54d1815a0c02a66c0db0601531e02e84ad28d30eac20153898f7620dc3b44d259aee326e06b82a305f1251e1698300910f1b4c9c447c780de035c151946886bb07bc2c8422384160b6413e41638e2e1f1c0e28715110e058c0cc8d25193628020b1c35d03764f0407080710e161c340b18169299a534444387c70446251c9d681a7022a1dfc444879f03a21ba62b2855886bb5334a6888870f8e088c9f081c51a8a3294374422386ba4f840e2822329a61c4438b93ad296e0d5c0e294c70731088e3858b9d1296251c9f080710e221c5c9d694b706ae0e6438a870d1aa22b3410c8223043a297ca6b81632782067c048802901c20a5c5bc84691aae3594134844d29b31eec00688370e99535e9f094d29da30a8c17e4d8185a6090a693c6e7193b1c3c43e8891111d1f1e3e3894d110e53349d694b70e161c340f181df1402058c6928c9b959a04145c347c7910e35d464e8d2727c2353c374c0e30e2e53349d694b70e220d5c1cb94d106be0d744a58947110e045418e81390f0a2b345d9850110ca0c1c36986e90f7221f444887c70fa60c541978219043a09a2443d4cd0e161c34443807101da05949e0817b0376326a0e9d40303a5326e38b93ad296e1c441ab8397063a04cc5c38bb31726141c7684887a99a4eb4a5b83570e2e1c444438395025e0e62443d4cd275a52dc65a80ff1292360418e8c9b29a22b345d98307062e1f3c3f788872992097412b8d77299e35e2a6ac2d72771534e0dd8d6ea9a31c345a247538ea62072a67c2d3279d136626c8568a99b1c34a668b449137226c43d54cd959a0c1c19587db0fde229ca65d4b31725532636986e6a98f01c4385870d02ce058c38b8715004e004c076822f0546067aa62d3e51bd1530e44f882d912220b2a60c42f09a552fe178837490ff220443f47758eea029aa5ec8271082229240bc891102d52ee3658307062d52e62358e72a75b0dc438693ad168952de38694b597724eb61ad8b588fa34eb43e854b38db61cd2a58c307062952be73984a71cfd52b6038870d04f609e401380bf278152ae0d79416a7c306dc9f054a985c64ee625886789137227444d93b88ef71dec4458758a94b35ec3198d8a8e870b9ca5293fb0e8637bc1298ccaa94b1c3417194a506dd529e25e8678a94b1d0c17381b32881528e25880c4a94306e41b7549f84b236faa4ec2e30cf151de07693f68e870b9c3a1947727c95236101822ea7b702b405993da8e8f1b2c3a354818e1a0c741b347438e8651de171870d28eb0dbc17180c10cf151862518678a7cf19847364747860e52023a1c74303424f9c3a3944d2782009c009822f29195136a3a8d4d0346353a3a3c74327ce0684385870d27c20dbc061944d0346158c6db47439cda0afc02a93ed0e86094c3a3812f1962330c656806b03f2038c08a878510ca1ee43388269286651da3a3c2531cda08ec9f6947b198651843a3467180aa1dcc3d680a70ce208faa04c269014e50243da47b391121ecaa4dc0c101860dbaa4cc1c10ac5518625384a928091d1e02a8e6d058601ac053876f0e8e1ed40fc870b0d6a1ab4134863319b650149be85d30bfa5182a4bc70b1c2e4df4709549580620202a49c1f90ba608faa48c8790f55523e08a8d56a8ef0344a3b863319b5523612682531979522e1268d968e871c340de93e706ce0dbc1b880c305b651ec9f094350e8552263d1948590f21d6a3a1d3e10e8651361298cb48e870494a2687430f3e52141298cb8a90b1c2c0e681d502d615942af8d44a89b0154161876d014e129c2548253280b1c2c66d937d19ad4f9673682c327f61c34a439485289a4f940de93e127ce35e41b38d9906e2068c0928cc11a5601440b59404a7cb4feca2694850e1635549f281a51b3237fc9998dfaa89b1c34032806900d635e46f281b928994f969fd8d5500a639b4a4382c30e1a)) (q (ReplayFast.packedGroup 6 0x298e5318d5b1c5a07047214a0582da28126bac20103fe194c9904453858e0c94004800b02a2114c1364d5b8cda298c6be82e929f2382419281a10e2e1c4c6ba8d9f1c8606fc6ad8e7702d205ac0b68d2f1a0a549c15893da9aeb06d47214a63818202fc33c8a6305d24feca5c953505d253e49fd942b14c619b4a1a81a100a21c5c388870d2a723b44053953b0ee235d46cd839910f20c945dc87f90c665102768c4a71da154ee0da82e92a4e09646ee553985d209649ea553594c654d46dd81b51db554d6028866d05d2298c9fd94f9285652e4a1a81a1275a54e43198ed1014e1dc443c87f928833b4406080b300a21c2c3359441036a36ac9be846b1b520e7c1d683f50826369aa20c0c1016601443858eb726fa11ac751839f075a5102768c70b2a6a3b42a9ccd9b036a3872a9ac4a9036a508aa88d37d1d6d52e6a9b8e78a92b0ba4a7c8e0d0cda50d406080b300a21c2c01a81f7001a09a41cf86332971298e17882e9018202fc33c93fb0e221c5c0e2839905da53e433687130e1a5254a888d951c4a298c15882032a670ba4a94c0bf0172090aa88c2e9018202fc05c80b30e1609641219529296e00ac10186332a215256174825929295166a2c8eab094a3ae2a92ce79037e3572a8dc76d014d298e1b9832514c55256a938dc8a85754841608e0c85d3030405f867905d11dfe72485df1c690ba617481bd0efe1f763ee82cd059e37c23eece07059639fa3bfc77f1db61f7417481bd0efe19b43858dff1cf23644a158e1d064a5254a8bc4a70952508ea118eb6a92b50ac70e81f90cda364403481a1018202cc028870b014e1dbc3b8888b10f21ed43fc826d0c663adc9be846b1d460e7c1d685d328835494745542b817e02cc386827d27cb08141278ddc9ca7093c6e24d779af2094c6be4d4da9ea093c6bb47dd85d206c43bf80cf1b6d0ba61748d6f0eff0ba4336870d038206fc6ae8d4d1aaa094c1278d5b1aa253d46ab83252a0a35cc3bf866b16891dfe17481bf1aaa094c6ad95050cda35340e08d5d049e3544a7a8d57064a1dfc03482cb036a353c06781a100a21f746b9870b0d6a1ab4386826d17aa1ed42fe888b26fa1dbc6b284a7014d1f760df82e92a0a19846b9477f817e02cc38681f303f209f46ab42e985d21dfca2087dd1ca53b4638584a70952546a3eec66d27ca093c12982cb0342030405f805100d250ac6cf8ed12a2e07e419283610fba1f7c43c88650f5619c411f95351b7550ae12981b5292a399c1c58e429ca71dfc174942b1b46094c7298e2d071654caa84c6331c1950ae05f82e90efe50ac05680bf04a63684a848d9eaa6f06d40e08da2aa6702b405f83011c5921de44888770d4151061b8877f05d25104a4ac0ad017e094c1808e42a8d309fc1335441836a02b405f82530602367a9f2cd91036a35d2695c42d09ad1eb63858b508eff0ba46cc81b51bfd0ba6174877f0f5a50846f747ad85d21dfc0e280c1017e37a4a20867927c91e161d583e08eff1dfc0e0951e8eff0704331d4211ccd0ba617480cf0cda06840288d2b04a6198c6c18e2d01ce53b4a69877f02d205b44448dc11a121d5c03187c7006a3722331cd2b05d219b406080bf0cc6058c33c86611b29198e0d080cf0596093c0e280c1017e014438b870b0e2201a407394ed29a61e143c1886510f21eb43b987dd0732029c1b08679064a0524a8a8663173934ae0e281130cda070c17481a1017e01446bc8df101ce53b4a3494d30f0634040b4816b10f234ac3ee93db292a3794163950b864a0d82a82c0c1017e19e2a4ad507053a527c6f454698cda35e403482e9019e068405f80b30e1a05b40e68e770f4a0c944328de50ece09e413f803100fd39de07380691a4a052a6e0c1c5022619b40e1870b081a39d46e08e6f083a39dc2b985589b8319b46c180e700d2071408981c3019e068406080ad00a2370408b877f11121d843cf9469039e1594268846d091a52546845469815a02cc0b5816d1a6a3424021848d0129370606080b90e1615642b98e7709ea51a47384d258e161e2c44587a10dd31ba40e742e986e2033c33681a1015a02fc0288d250f5a35e403494ed0efe1e1444488650ec21dcc6e080a705d236fc01a82591bd237bc17c950b04fe54cc68042e98cda35e40348371019e02b405f82e91bd21f1c17c8d0104fe00c4a994dc19bfe07046f883732a0a37a23d6c66d015a02fc12987ad060235f23d6c1a104a6033c028806929da1e1443287730f5a53941278dc0aa6b172c33e553382da01faa8ace2529ea378a6e0c1a1018202fc6e281f9058a029c11f94470b9619f47274d2586e2071433687170e2a066ca998d2500d21c5c38a81c50cda066c02881a11a4a53b412782530f0621e43c680e702d202fc0a58dc11b8a390c13181c129f5370605f9507193637746e081c12a2a3722692c66d017e094c1278d251af954ce38b8715038a19b40cd8169019e06840288d7900d2039ca7687850f06219443c87730f1a052c0a695331bee4fac6fd553380d206846ff81c11be24eb41ac8451014d548616382bd1c593b5e06080bf094a129c7518edb0bdf17bc33e466d837619b46ff95271bba53e470e814302c6030405f80b901661c2c12e82431dae00aca90846b2a633b6ca97c6331d6d54b60288037083e018aa95c2cf1c4954a6a7c8dc12a4f) (q (ReplayFast.packedGroup 6 0x33e40df80a514c619b4a7c9435034202b4028870b014e1db43b7888911161d5c3c587b5100e1ba469a937d1a72039c0a883251b4639cc6e095351a7700140314d399aba359422995349a6b39c41928d38994b541405f80c105d205142018777838233e4a7c8d451ab5100e17494f90806541405f80c1028a33e473682c914c650847054403aa0a0ba453181451afa029433694f9286a068402880a70eee50847368d35194a1c2c9be866d05d253e4a1a81a100a2029c3b7888b100e1db44448757014a100ca9a8e5a8807030405c8051073e0014201840d00c534d60a28e58994b0ba4a7c8e0a8eef1dbc44588070f6a1e2ca1a81a10e161ddc0a7814d001238741928e711cfe4df4a9a8e728eef068405680b30e1605a470e86e90eee39c46d1937d02d605b47398d351a1218cc021845908da02523bbc70b0e1a0c9469c8d8517991ba66dd8e7f27ba0c9413f8151000e099a224c777014d02960a2866d05d253e4a1a81a1018202fc028870b014a06cc0da8e7919f238746be80a70ede222c3c587b5100e5414751937d1db63adc0e1c3250c661494229826b04da115c652872f1ae902960a282e90342030405f870b038607040df80a519f21ba469d875b26fa17bca5783251a4a39dc2244d259ae6129c6b2475b837e07040a2866d05d253e4a1a81a11b5234943ad4d3ba9f2384c2f78d4499f333e416382c91ce217bc73f4cf9a9f2383470985ef2a451ba605281c3037e07040a2866d05d253e4a1a81a1018202fc028870b014e1dbc445878b0f6a1d6c9be85ef19f21ba40a5800701ce09b4a1b8d728dd3070c0528cf90eda22243cf81c103421c2c19286e91b4533e63b888790f06549a3adcd631c2639c407394f2814b33e4a8280a508933b446dd40a585d253e40a28d45014a051c0a4816914c619b4a1a80c1015a02e4028816b02da1124253947d1a76343c74987c727b6374c13f803503ee099c3db88790e921d6c0068063073e1034201444982da02940a381490e1a090c9ee8d1f08a2112413f82a31d962f041358de31d221edc43c87489a8b525c2538e2499f3070c0e082e929f2351467c8d23aa46551a67cc1c31a8a05240b4814514c619b417494f9286a068405680b300a21c2c053876f0ee2222c43c878b0f6a201c3c18d5b1a724df467c8dbb2a6e36ac229863308ae09ac236807d04fe026467e4cf9829205a40df8a630cda0ba4a7c9435034201440b5816d29da348c67c87c71aa134e60b48da902d605b469c8d0d0f8e4f6ca348dce9ab719b417494f9286a068402880a70ee221e43c1952a9a8b05a40a28a6305d2030405f867d0bde36a40b68d0d0f8e3a9a0e1c1450cda0ba4a7c9435034201443868e1d1afa356c0e18dc91cda0b24053876d11121e7c6a2941d1b6d351633682e929f250d40a28d7d0342014470e8d5b0386372473682c9014e1dbc44587b50e1605a40a48d451d45372653182e90cda070ca108145018202fc2f78e589ab70ba40a28d7d29f2387433694350342014438581bd1cf20c9416380a71ab61dbc445878b0f6a54140a5800704da3a8c76d8d85a6fa54ba6bec70b1d463b5ca884d5b82d20ba4a7c81451c3a06f473c82c7064a19b4a1a81a100a21c2c053876f11161ed4a828ea31db635166db937d02d605b475b8d451a3618cc9ed827f04d5090e38593d8828b19b417494f9286a068402895051afa05146ca8d7b1b0a0b2405341458486541417494f90e161c346ad81451b922f349f381c11c1a39fc73786331ce54f9e3858d5b028a1c346e48bcd2882541433693e7038537266ad81452882090c0d08dc9292a0704a9b8e771ab952566ad94411afa541433682e929f250d40d08051292a551405354959b92356ca4a4dc99ab6051c6e44d5b8486356a0a2c1452882090c6be95050cda0ba4a7c943503420144a9280a72a8a0704aa3ce0d059239faaa2c2e929f219b40e195451cd9549612181a10e161db4444879f292a1ba4a9b54958eda22243cf944114c619b40d0870d038650846d0941da83a0732a20c243022606f4a924e6f8cda0ba4a7c94351afa068402882432a0a39fc70682c9014e030405f80b901661c2c2359441075a39ba0a2c243028a37246adc1c51ab537266e481c1292955161648e1ca92b37243318a629b9305a41218d7d2a0a298c33682e929f250d40d080511c1a39fc6d182c902d605b40538d351a121dbc3e393db1116372413f87450f6a5252aa1d4352a8605440738d6eaa870c9470e4d859afa5414174866d018202fc05c80b30e1654ec2359441075a3612aa0c46d08cd35466ab8cf91aa24f6ca34c1f728d154fe0288116a97303ac08842438cda0ba4a7c94351afa068402895052a46029c3b888790f0654aca8294b92a7619b417494f9286a35f40d080512a46029c3b7888b0f6a0c94121826704fe54fa121c2e9017e02e40f98242aa7f298ca9ec0ad017e0bf2a9dc2e929f219b4a9cc163294a3652a9ac63308b554ce1919320aa4f19b417494f91af606840289526aa570ba4a7c866d1af606840288e1d2a4f06fca768d56aa470b1ca9554b9818202cc385846b005654caa20c77110f21fe41cf802b00a2104ca9183f49afb54141f582e929f219b40d084a928b236547128e6d1db63b2c9f58e7f036a06fc68f83251b7635cc0b68e769ab754dc73c81b31b6d) (ReplayFast.packedGroup 6 0x38625dace251ab6347a050c1470192034405081c300a212bc6b18eb11c7634541d38d5b1c3207fc44587f700c219941fa41ff8f161ed440381fe94cb0fac35a86ad0e1a396c6fd4a0580ea1c2c25a846b075a027c2af8467064a098c1ab87170e221c4c38695031a4a4fac9998573098e0ad41cc8a051a0a29941778bb49a0b105c2098e88940b1c5c38a814303361c347188d051b3e104c50241478e16070c04f940d028d34d603a870b08d60eb400f84670e260b4c6e480c501ae4d3a0a3c1c3013e1c2c0a384a30ac5327e1b98bb899330fac25294591d6234d49dc477f84a6095c3bf426b835601a408e41478386027c3858563028e0b1c03481ab00a2029c3b7888b0f161ed44038db703fe070c2578eb0840302c406182fc83ff0c9416381ab00d21c3429284530c66115c136896b04d611b4329800703ee08040ff827f0e5e052c0b4807d2642326464f80450135374e25e8dcf85c219e26dbc1c3013e1c2c2b18d63895e12f476541478386051c385809f2819051e0e1809f0dd236dc0e18147089b53e473742cf813e513a0a3cd63059e06ac0e18e6f028e1132686c09f0e164ef46fa444d813e1c2c2268de919f633fe061856299f701cc386827d040a527a226c09f0e16158c2578cfa828f01cc0348051014e070c04f870d05a253d46ad827904fa09fc0f9814728c63a4c3b7888b0e8a1db4444876100d201446e78d0d006a11320a3c06900a2029c3b7888b0e8a1db4444876119fe00d41278df71a020e9c0a34cff8ede222c3a2876d11121d8403480511ba633fc1d38031028f051c03f4e6f813e1c2c70c8e67895e158a6b1c1c30dd2358a6dbd46328b1358e71280730446381c5de93cc97ab12bc2b9855e977b389403982231c0e093ca8a47f985820b2c6f446e98e16027c331c4bd0ac50476073811c8387358c0e186e90cc6076e0ed806903561fe20edc0c903b51fe676d82c90e164df475184a900ea0144053876d11121d843fc8e431d824fac2558e131a351fe6385937d177a3b6c75184a905920144053876d11121d5c3b888790ff22f5404f82d31a7737247604bd59db63a8c25480511bfe174c69d83f48dd3070c70e8075044637fc374951e977b1c2c9be8ea308263a2c9988ec08dd301d416886e88387358c76d8eb70386033c06880c91b6e390c68d94071cf2356c70e8633064a2ef4169933b1ccd2ef67608edb1cde199435a86ad0e1a2f5403085f5085e2ef2737cdff1db61ad4356870d1d46396e2fe8e598ba62f526adc2d12a0d070e6b18eb70386198e73c8d5b1bfe198c9fd4d5baa3e027c38682d51ab60daa0e1cd631db6129c034805103560b3c053876f11161e2c3da88071cb253e40e18e1c9cb3358c76d84a700d206ac02882cf014e1dbc44587b51bfe396470e8633064a07e41364e599bfe358c76d84a700d206ac02882cf014e547c039876f11161d143b688890ec201a4028870d05a2541c13c827d1a3609fc0f98031089b361403f844d028f051c0064e13850655046c24ddda98a37ba6e4c0750e1612ac06f87778eee11aa6e0c2531c59369e7368e7e9b2f4f34703424980b609226c2c03101052efe06780d1177e36aa6bec0b1060135d6a4287b69ac7358c9dc8ec09ac70b5c1708e431abb094c6ff4d5b86fa399a6a8c09f27f11ba638682230dd1353e06880c91a0935167048d3984a6379269ac2e105ae33e2692cdfb19f7094c71d4cf99c6e32961298df6977f501c71b466d8e1a01cc13e801d0e2e1c4c386807304f209f406282050cd91dde00f80c48eb70a043a146e984fa4f946ff466d81b20ae22f7c70d00e60b7413e802b0e1612dc23544038962029616e8678813f02fc060866d014a032404f8cfb1b1e4fac33c953a85d353e470e409f814a0324060809f28fa100c0da8eb7080606d405f80c105d219e476d94f91c3a06cc73c83250e1a18cc0ef940e8897160c26b409f880606d405280c901a2076c75b809f1c85076e68d93eb1d81051668f93eb1d95027e17494f9014a032420181b51c3a06cc73c8325036235bc0739505013e19b4a1a80bf074e3b6c68d8633028a37743e381db1935100e05280d1019e367c20194211b41100e05280cf019233f46d893eb1b560ba4a7c8d9b2a0a36ec319870b0e1a368c201832507462f346d3844d091a2f02201c0a5019e032467e8db127d636ac17494f91b3654146dd863301a2367c04f866d286a368c1928db7037e353c07381451b2e080c1519430828b014401a81f729b209b2052c2e90cda030405f870b028a02946c4937d0bde54ea052c1450cda0ba4a7c94350342030405f8051014a100c0d881b3036a33e46be80a70ede222c3c587b5100e1ba42f7870b0dd24df470e844b1a72039c0a883251cf1112e6b9844b1cfd1ba66b18e131ce2112e073832502a1100e05281450cda0ba4a7c94350342030405f80510e161c3420181c1037e33e4a82844b0eb64df437487770f16222c3b780a71a4a52bc1928bcd1cee19bc6dd4777829a053c07383251ab91ba605f80c105d205143bb444baa0a100c0df81c1014a051433682e929f250d40d080c100a21c2c3868ca50dd2298c9be8d25295e039c1928bcd02a219bc3c68dbb048621e40b6844b0e92347c7658bbf1d224f52531cda928b205b4a3e46e982d23294a8280bf01820ba40a284030382)))) (q (q (ReplayFast.packedGroup 6 0x2c04c814f0952129c744870b2845053e7128073044611320a2c0090e163b2c76084a9094e298c9be8eb08133511c727400b8012002c3748e1c8017128c052400984860c9c004800b27f63772005c00905c63542004c32704860284034809f00a21c2c4e082cf29f250ac053876f11161e2c3da8807080634040ed81451cea369c738937d1ce61eac319953508b20024005846d029a09a40b4827f0506342406c8098828b0514a1589c100d21c2c3868325179a258c0a8814f1a72001c072816904ce09fc141828128fa33ec31993d728c63a4a0edcd01080627040348051064e090c16794f92856029c3b7888b100e1db4444876101421c2c0ed8e751b4e3a2c739807527d612ac7098d0883b7340420189c100d201441938243059e53e4a1580a70ede222c40380a1013e1c2c1928d3903b63a4267dcd4b1a3e378c0248cfa83b712bc0ed4d398e1a1c2c5e686611d95340616794f91a02382a686c05b085e179c2044d01859e53e470c8e0d138201a40288327048650ac053876f11161e2c05081430e2e1c2c388951d0f5a0e6499981292a85100e4e0806900a20c9c12182cf29f250ac053876f11161ed43c582e10806340473a84b10cfa178412f8e7c9a030b8405080690e161c34192896302a2053c00380e502d2099c13f828305024ee46a08d151bae373c02480b10125100e17094f91c3212c433e85e104be3882167c2cf1a0234346ff42cf88060c9c1f582cf1cee1ab435a85fd04860284385870d179a2f2c3358d9699f7036404942cf864e34046f28cfb059e37fa67dc0c319f5340612983268807100c4e0c1ab0346368c7334403880627041219521064e028403480510e161c34053876f11161e2c3da82531be20c944b18151029e001c0b4826704fe0a0c1408d0128d636fa201c3271382100c69c4da988da134a4e0cda9064f090c050809f0e161c3471d8ca313823a6472793fb1bd22a8c71a8e9d095a19b47048633179a0c9c12b824f1c56520458e8c87062a1b4ca3c466d85b619b2551d3fb1bd2393c38b870b0d6a1ab4389870d07d6174c2fe8c851796093c6e282630c66099471b8aa327d60ad26e2ce0905b637124e0c24313823a661218e3b09623a6274ec70b288537761298ddc9ca7518c72149c1814227047298e99859e390a729c24300e6088c6f482630186394a741c77f0ce539de19282531be12706385870d29f63a0c727444d84a6381a121c0a1013e1c2c121805b29f20b4c22684a31cee19e474c8da7094e34d406f80c50cde270274cc0a1013e4f5c744d46314c539de25182d307d6129469a8dc92a06516269ac70b1d823ac469a855e889b090c169809f089a06ac74494071cee399a226c24305a6027c386836f089a090c16994f900b6028404f81450cf24f6473a8da701be37249ed80c4828b051474c93d71cea12b47384e99896212ec74c444d84860b4c04f870d06de090c16994f9014201a404f8051089a19e469180a70ede222c4038e9d27b9113612194f900d201449ea8d23014e113473a84af1cf111363b7888b100e4f5412194f9014201a422681db095e12d46b18e8b1d614f5625e93d4a7bb383473a8da71b923a2c73953db8f5639ca9ecd4f90142027c385856327af1c2c3868ea31c3a3b6c9be93d69d3b1dbc4458807048653e404f870b1d23158c0edc0a100d23b6c70e81db1d6e3a2e1d395349d0719845e6444da9f2113470e4e67835639e26d0c09f05aa1c341b5837d280e3682121c243177b027ca0f4243848639d404f870b1cce39e23d5c70b00e654244e04243813e1c2c12184a30ac61eaa531c70b0946027c2af80a102861c5c38a94591d3201d423393eb26624ccc2b984c703363a0c5318e9d083a28423d5c70b0f56545c76d47ab8946540a121c243059e028438586b50d5a12bc25c84bd1ac605147488dfa848737fc3d595030fba0284385870d1d160fac9be8243177a4f5e192952f17992ef602e809f08a73b0470e80df269d090e0d5806900a2029c3b7888b100e1ed43c580a10e161c347658bbd0486037c19281f908a611544b1814f04ce11b403e816904fe026468f4e8b81421c2c35a86ad0bfa3a8c7458eda8f574f543ee87ab1d4612b476047ab8d6a1ab41f585fd1bfe06ac0348051014e1dc443c87ab018602dc050870b0e1a3b6c2e98bcb064a3874a28823ea7ab12c476053cd8fee4ef64458806a69f01cc16880c49daf01d42334ed181ae0312753cde51ab63402748c5fd1d17174c0e1c661190902860e1870b013e02842b14da38e1639d49998da29d131c340d1836f1b4539fe06b8e6e9cef1c2c99994071ce939863858db180ea11aa67ed3d70189028605081c3097a12bc73a8cfd1c764fec6d4c2531bf533f604f80c30e1a02840e184af1cea0dac1be8e60828f1994a2d40a18386027c3858147019e0284a3693331777518c6d44a658c662d120a2c4af09723a62050c1c3028e033c0648cfd00de034472d8e31064a031c04f870b0d6a1ab438683eb0142157c737950314ca05142fe93eb08ce36c46fd84850aee174c682843d177539be02d82d3018902860e184b5014133f63858d15266633f2532c3eb0e161ad4356870d2a0617f453293331b5636ec6cc86331cb129967588ecb0c66299272dc70b1b3e4ccc71d4e318e1636dc9998d9b1ab633f26dbcd151ab6) (ReplayFast.packedGroup 6 0xb3e16787abaa0a088a3c5c51b0b211dfe0048cce8e5f19845d746e9864a2992167c009059e330a336c00919e5119e06f84ad0189088e386822300e60b4413e801d08cd11ae191872f2641119e0e1800b08b3037c226c4af01890c9e013801d02410ba6a2e8082859f0c94004870d14ca33ca111c167048654e400486b50d5a1c346608ccf19b633cc192863319d6518c2fe8e5919ad070e0048ce082cf0024661409f85ae0c02005cceb0013002c004809f285100260048075013e1c2c386822302ce00a423580c3059d0026005809f0e1a506c00481630386002c16782db05c605147368d450c663292167c70d013e0dbc0054223859e070e5de800a81430b541b7400b8012027c385870d0016360c03881670052088c004800b1b061c2c3868071013e059c00d802702c602846f894f91c1a18cc9828da6814302846e0800b80161c2c03a809f0e1a070c004809f0e160ba42b18d9085d300242558d8e8387059c014846b095612d4760400b8386002ca7c82e90e16027c193856285d3002417481628807100c6b941459c6e38243198e4e801700240a2800b064e19b20a2c0a103861f74167870b0e1a01c404f816701c2009c9f08467028a158c0e187dd01420b3c03893e108ce1c2c386809f02ce009c070814529060284a8f41458e1a030c13e81448387070c6e780a10386113422c8071013e1c2c3868167003600a43748de91bea102c2ef825f1c051ba605081c3089a1164038809f0e161c340b3801b0052094c0508e350efe102a22cc0091d0635e2226c1c31b9e070c226866d0142119c33c82dd08b233e2336c009013e1c2c2b1800a88cf027c06780d12892353a22cc3a7094a01b43fc809f00a2029c3b7888b0e8a3514a41870b0e1a01c404f816701da038402881f9001a00cc1298d2e889b070c6e780a1059f00246bb41c381421c3406180b70e16027c0e18167004e12c405e82cf048a17842264453aa4250ac704444d9d8a097c71d42cf814212c469241c3801212c46c740a18012058c04f870b0e1a090c0e18d831b4e01c40b38029014218cc111ce7308d612d473c40a1838602841688e0c8387088c04f870b0ac6088c004809f0e16070c03a846b00524f046c841c38486088c0048163013e0b3c0e182d105d354c470e41c38e2e1c54385870d0385088e17480c3017a090ca7c82230012058c04f8d8f1b2a3724a5242e985d20c9e06180b70012058c04f870b0e1a12bc6b184b51b1e3ac40b38633004e09f470c42e98186027c69d80090016090c3ee80c3016e058c04f870b0e1a0c9c9f08167004e038413e8145019e032470e82e90c6636aca0b8d0e864f00240b18d951af23534a524145894600240b18051028a01ac053877110f21e0c1938633022a3592193c051064d051625180c3016e01440a2806d014e50eca4742238e161c3405b809f0445100e3198d56864f04546b942e99b76505c68f42cf80123642121c2d727aa19e20e1c0712802059c00d80ed03860312111c167004e36020e1c0d701b6067a0a7c7f50ead0286004809f0e161c346c18e0d00e202820a2c009013e1c2c3868d8b1c2e0286a258166801706b46b793e11b21002604f870b0142002406380d1001605146a78e3b00de4fac5df81c31cda4fec5518de91c6a12b43368e090c66018412b814f1835070e17184b119f905160058009019e3682005c00901a2033c0a280090016033c6d18e788017027c050800901a20324005822304860b4c6e481c3018e1c2c3868325179a258c73784af2a5e027c050800901a203240058223018e090c386870b12c639bc2578eda8487070c04f80a100120344064800b0446090c6848da71be24fac7398633059e070c0058da7013e028400480d10192088c68493eb1ce618cc385806104ae306c2178e7c859f37c46d3870b0d6a1ab42fe8e710ba63212133c8730fde1fb41bc424383860c9438580a10e1a2cf20e1c00901a2033c0a280090192033c71882e90012032475380cf1c62002c5da809f0142070c1218ea300ba114a121c70b0d6a1ab41f585d30bfa26f422941c3813e028400480d10192002c11186b50d5a12b42fe8ea30ba61c2c0e142238e161ad4356870d1c7639d47658db7064a2f3476086330cd63ac45e5937d096a34d42fe414f885e3922005c00b0962540c00480d1019e051672d8e428017002406480d1018e028404f870b0e1a38ec73a8d151b6e0b5c192806f12be4f5406240098486002400581451cda4fec04c8253290d0516005800909465272005c0090486028438b870b0e221c34005814f013205141118325179a19bc76d9333073236ec1b98bb6844700240a7870b295e369c73c937d0952298a0a7c009029e0b84a30414f8012128c04f870b029e158c73c414f84ce088c0a7800b0486028404f87170e161c443868325059e4ccc1cc8bb706e62eea167cd5d029d099e111814f0016002425180a10286027c38b87150e1612941338e791ce6157c6d1933300ea4fac99884670ae6131c0cd8d091a0a05b450842678012129412180a1064a099c5028c9884cf098c38b870b0e261c3475b93eb056a346c1418a668447002c04f8e7528da00242518dcf094a3ac45028ec0829f00242518dcf048638b4005809f029e394c71a41dbaa3a1eb20a7c0090486129471b8a051c85002e0048243013e)) (q (ReplayFast.packedGroup 6 0x15c1fc423f80aa08fa08bc053022d046602981188237014c08d411580a6045222ac06d08a90206033808086331b2c18c43178d960c5a18dc6cb063513ce36484f289e31b2427844ef8d9213ba18ac6cb062909b6035826c88b701b422d46e78d8a1b9a375c6c50dd513b636484ec8b5f1b1c2d745a98d8e16a22d5c6c70b5521564408854904b2204412484b9102212a420c89110e9203e448880e8f7f22443df479591221e523a4c8790e911df643c877c900b2224a8d474191121d023f7c88910091fb63f787ec8fb71fbc3ed47cf8fde1f3a3e1c7ef0f851e763f7879c907f210441f4833908220ca413c841104d2076420881c90272104409479b90821e6a42cc86f10bd215e4378856902321bc408480390de200a426c86f10991a8644e86a090a7227442c4837913a214a2cdc8370b3520a643288288f4b21943d2474591161d123f9c88b0fe51c3e44c870e911f225c3874875911e1c3a422c8950e1d1d36449870e8d4321d4350459b908a166a006c74d00191d2e3a5800c8e931d2400647458e8a00323a0c74100192f2e073805328311ee60d187b8977f12b46864bbd80b636025ddc6cb29612ee6039938c976f01cc9c747098d9a1c225dac6cd26a52a8e366935494cf03749a2446380ea118a04dc06f0135025e03780968b871b3c2e1446580ea1192234c07508d1091e02d8246848b016c122427d80e609f213ac07304e909de039827694cb01cc98f427b80e609ea1a0c70d06811c0636687008a831c2c2a045438e16150a2a2c70b0a8914fe385853e880b0174202412180b2048204ac06f0129024e03780928b831b3c2e045c98d9e17222e2c6cf0b89171e36785c68e071b3438147078d9a1c1a382c6cd0e090d1e386834686871c341a1433f8e1a0cfa0b0c07102c1057e038815e82cb01c40b245478e16151a203c05d080d102602e840894c7111c1114a1180125012506c3b326b9092e02d824a940b002467249bd8012335a4b5c00919a5259e0048cc092c7002465e495f801232e2405c00919611fe60048ca88fc7002467747e185c6528a3e0c6550e591ee603480e502d6052a3c7c48d09a51e263e5878390de1f020cbc4910afd06560cb872b03291dce32c82b08ee306ac02a94ec8edb16f41f1440b80ba102a337c1b50ac1128e3dc878e88a30374269439b906e1f821c9c71d0e560e52121c39b0e3e0e4a111c09928421ea20edc7e31015029e44487888133088c0048ccf0012336c12181db29f2114c04c93e10012331ca3d8cb1197206b41b9866f00124f84658805300da1c2ca008169039a1e944328773014e128c2b18cea83b70024667800919b60264388871704860e640ed814302c6114403687f927c21ba403880090e161c34663947b196232e40d68373014e1db43b8888910f21e7c3c18873195a03b40b28169039921ce0718114900f0adc3efc0d706011ed601483e68f5300246654243848602623b7c22526351ba602980551aa9090e0a1816300e200243868cdb048633cc3198cc305a209f401393c10cdf06ec675466380b64f3a04cc2cf04460262317c20305c2509a292c02b07cd07fe16981478bc219d204cc009199e1c4438b814707320264a7c870d03fe38dc6d58e1706e60c945dc8eb71ba6198475c41ff8e221c5c0a3839903fe0262235c203046907fea7c8009198e002c6e987a8828f0024667800919b611ac005809929f250d40d594f91a460b4c02d80090e161c346798cc31972129c319832512d62f344b381ff11161dbc3fb80a7018e070c0658459195206fc658852519ae0024a7c8cc3064a18cc16981470bce33bc38686a50d6a1c4c17e86130546170c5e84525894e0e9c386896700121c2c33283f507f6103427a93350ae63392235c00b01320b4ca534403894e3b6a04cc2cf01321dfa13cc2dd0cf9026604c82238e16074e0059333038505160048cda8133198c11187170e220e6404c8e371d7236ac1b9846a8133026405f80b30e221c5c11183990cc61c3400581bf028a09e43da829d03a63664a458d9e83a7074c1b9840308d71984a5b440390e6381a0e9cca31c9e074c33093ac83a7076c292870d08d652da0a2c7110e2e0e643fc870d028a074c6cd86e91b75074e0ed8525035601a4386837301a652dc228840300a6029c3b988650fbe074c31986310c5e32841358b330db654ca0e9c1ab2a1638920a2c70d028a53eca0740998e221c5c11183990cc61fe40d5870b013237dc71b8eb91b5601541b988071d6e257c71b8dab01a601a438b87150e16343c0cd87b502da030c506855f0cde15940e948079c6e36ac1b98eb90e221c5c1cc870d1c2e0c943308bb88133088c04c87ad0016258c403446b8c6218bc2358b3292c71c2c4b18563095e37ea4b1c70b12bf158c039870d018612bc13c829d049a375a439c24d1bc5201e3858cff0f6b01cc38b87130e1a504413c40998e221c5c11183990cc602643d4c0090e1a33cc6618cb90c660c9464f40998ff21c2c38681451bd23824a7d80991c9e259c5e681ff1c86222c3d49463292638d2331d5050cc51eb60048cc68f57158c00546638e16198c005422384460b3e0048cb484470024667800919b61eac3ee82230e2e1c5400581b5059e53d46ad819b00d200243858cc119e632e465e8ca900aa129c01d816d01962804a2f844f13f1) (q (ReplayFast.packedGroup 6 0x16a2a4bc2b5292b02d40548300a92700440118234a91f384c31c510d908a1d44344459b8b360032839c64b111d40460378071221a40440b89072a917191c4a6548789ae1272a41c30726c151f6018806329de21e2a3cc1e3072d40660b8816b203151b605a80a905f951ae3a888449c9339243a64e999d3213b2a34c2d328c1518e023809685171b2c9da884105160c6a9e2c6470cd64f12108c21104261b02a30c2030489517e75b8353012951762b080ad09a951669e6845aa8a3037c26a544b80aa07d43a04d5b8756356aa24c25f23d5511e06680d31dc9510e0dc833b02bd510636c8732a87f036c0d980c4a8770e2c17d543789761022a1ac2d105f950c625684d2a447488c1689258a85719249ae499589be14a24c3d411018a01c49bc497d930e25f41e58994930f0f341e38986a8530bbc99754238d0e50863a88882a83f530c2945389850601fc9c494e2a83b06a4073814aa837137c9935419a9de01faa0bc83f111d33ae01f8ceaa82301cc16d80c48ef7107427580630ef60422a07c49109a9503607c93bea817038c0b794078352052ca898116a80b01342de8234a803013401653f5816202bc33c409b8b8e195432b809aa7cf06dc9f2c0f302413b162598ec4a7bb0694a1f811aa7b706e419d8e3a976f0cec5db53d98c724f5e1ab8263067d4f5641988a5106221643308637279f1a54398430381ae025a17dc303015e0bea9d6d3950fd14e8e2a98091033d4e4e2c5858d0a36134a9c7c6190c262cb29b5d36b07394e36332860b0d0d4dfe28e87089beb0d5c6fa536b9a8216429aec5950b554d6e26e850309dd211e41b8846a6ab13749aa5359a96615a49abc83f11494d5628194b309de206445053538a3a15442c553518e761cb29a5c0ed02bd4d163308732a6831924446531f90b218ea982c2db06d93b6e36488449d97036426a4ec587661012760c79d02ed0fa6365884487bf0f7c00b83e89d7321143a8868c9d6f036404b4eb1808e1214753c3ad07c13a8e38086af0b853a7635e85c69d3320744474e9389ba205c276463b8c8218ea748c35b06593a2e325874c9c0f192c7034e8982b60672741c84510b218f21d7c6bb0b86170402683af07c139f63ea93952975394e2838e5309dd18ee330863a9cf307ac1cb4e7786ae0d0273ac54d1cb539ce429880c9ce320ec2b34e5b82b6150272cc5a10059394e40e88852741393e4178e49903213ba721c6d3274138ee16d836a9c6f192c2394e358b42167c0164e318a2213bc07f819f038a15b2716c06700d60bb41474e2b86961cb20eec1e903ba0312712c2ef051d388608281769c33141c6fd4e1390b22112706c88d060e51fc1974e0b860e0cba704c20504ed381e0368e0380ce11ca6f4c06d00d637a26ffc4bd0ced37ee64e93a09bef01a403381cb02e937c66f8882e9beb07141cb4df190fe4e826f4c5970c79379626f852c9bc70b6c19d94a09bbb20443cc4dd780da129c4024dd380de03540624dcf802608ba6e4c55327260d44062806f033537162a585449b830eac21493729a5f0734697807e9b7f011c04a4dbb809208d2226c1b501ba11326dbc17100fd36ae160837306c1369e36782349b470334237803d010536862a8819e9b3f00dc20983f5029e018a6cdcd99249e10749214d998826105c9234d9785ae12c433b4d91836e03cc0af458f8cb2127a2c4c58f0e3a16226c7c2d505f936160d681149b070bf406184d29b0302b417e4bcd88722f326bbc0df05f917b6291855a8bd312bc2b043b7805203bc078840b0bd217b436043b5876e0ed43604d7380d60b1ca054d6f85aa0df46ae439187620f821c4c18f1ade0e441c4872c9adf06342bf83010606030c04884d49acb12b420242b385520aca6b1c4df0a4d357606f83009ab710ac2024d5780b206f40624cb9809232e443a4d55870a1cb26a8c0631a9f53bc0404d4d85ae0bf26a5c0df09a5351616a83009a830b540e084589a37070468d4d3b87420fca69cc0eb02411f860de80590fc134d60e780811a5f1d8c3d04d2587620f9268fc4b90815346e17193569a2b12e42044d0d8756342625c9372995b52143be943d195a018a194c307065134165dd93a306513406015823499ff12b49b94cc38b7a330a67ed3f5047d1d2e9b7874a99f70ab4155872c99f30eac9b94cf385c619ea677c57309ad33ae275810899cb4e041174ce18382156a66dc3ab0815335e00e822e8947052c251826c99a74d7c11b4ccf87561012665c4ad08150ace2488096855f0acc39482ae998f19244204cc3875610ac1f24cc18b7a0f9265ec5650a4132e60138110996b0364246809699631eec1344cad8212141408b4ca98e1e1fb41bb43b187620ebc3604ca585c60db2651c7550e6132864478c9f907e159a64cc4df078e13b25e6c6ff0c55227600b935085d3019c1744671859a19c244cc0cb28bd225e03594ea84d70b2c135489580ce53c2449c6cd26b122462ff937a91171c349bf488981b64d02439c1a510e5119e02e846691030694a9f487980ce361243ac049045d21be02c936a90cb1c2c9ad485f8d9a4d2a031c05100c516b636385ac829701a40a5408380ce020a042c067010909a60358268829b01a40a6415180d205421fbc05707ed0fd602b83f480ff019c03f445780da115a1f9c05707e50fee02b83fa87f3) (ReplayFast.packedGroup 6 0x570c098840d017a02acae090cd2b614a7694e8421082e4a2a94ed28708324a72ae1c0592b5a04faae0c4d7252556fe94295bd882649ea660c01f001e3302ab9d5712ae556ee00d800f03060442ab3c5bd2acd56e601880812b6f1d94a1e8114a21f56dc887816f204956de0b8816b202956d63698730ab670a9c17c53dd85964f72ad8c5150a1226d2ad7c65901221282ad6c40d2b57433429055a9874e1152ad3c0b90036058499493beab4b4ed418a4f23ab4a3b940b78f22ab4b05c40b58ee2ab4708a432885aeab43071409b559f806e018c1e887f30eb1566e2b091e8a76313749d850858cae1cb283dd085049e41eaac7c4dd09d945ce17883789b3f0e846cf50db80ba016c7b6917304b24752866d56521b5260e02d8f7122ea09648eb497f92fe260c28289ae92ff140c287897e926f433449b850912594336acf800f003a08d405d80ab00ba0164180959b049e094c8c5958f2199567e3128920ab3702ac05d8301001e007411a959b1e9a5676178891aab3723d4112893c90e3327c43855999f9e4814ac9c25324b1564605e80ab0c4a135a871c25321c5558e127918ea1b7558c02d800f003a24b4aca90db241a095c12792f9238608d43129592a403357493050dbaac624b402c9201220e5644aca805900b6436c05d82531aba4392ac8c31d2b214806ac8831d00ba24b427a92e12ac6565402d805d240202ec12995979aba4942acac05d00b23f5c78f84f51f855646ab195652b21564e02c805d017a02ac26b92ef220e4b8420b84f512fd564602c805d25364a24876958f89ea24b2ab2c0bd01721582ab1d5650dfe02f405c851f0ac2558aab2c51f0a02563cab28940ab1f02f405d805d00b61b7cac6c6790bf5562eac38734ab1319943985587993e2292ac2c3752b071fb44535581849a3e4aabfc00f003a195432c8236a7470d4c9d1557d80ba016c20c825723f955ee79982551e6d55e605d80ab060155de12b825f2279424e2a6872c9e03424c780825720fd55d612e8f70aae7016c7b391cf04b245c2ab8c253049e4612ab2c921126e24b4ab28928aadf093c7e9556d80ba016cab5c59d0bf155a6129922caacf003c00e8234aacb13749d88567104220e2ab1d2952ac302f405584d68a6b02f400f847b0a6a118aa50c725294136ae0d38daaaabf0d2c1a0555d8a9a067aaadd3690809556625d8404aaaf179ca30542fa2a6094c8a3479185860334a2b45398a724efa0a5d3bb284d000e19282830006052c00080072711000e3c8942f0f761d9c44b800300fd5556049809726530d349945389857a4e22aa9c1a901ce045a1ddc3bb0d81554629d8584aa9f0b1411f554d80960f9aaa5c0f702410bce036863303f20bb4134946505e653f29a5c183269507760ee9538aa932164418554780b255160f78138aa87016c12280230189550638683490e594dd639e9374999711046658444aa7f1a7418c553b8b2e16a2a62c6970d325312a9cc5510b1954de3079537109a16ac34a869d0dce4edc18c55378f96220c18c86990dcd54d60d99410aa671904808869b0d2e549631b93d5a7d21cc2808c64127aa149a753c649044a0c643e587cd109a20742d5869b09dd274e434868c93131ca4393819b0332010c04b494d8b3a404247cc5c30b82013475348278cbe166431b43db86a6196404882b487a70f4c1ed802c8f6b004c3da4677931225144a6893f0cee50ac11288f88cef262433b894d127e19244a289d30e7621244348827069e546c05a80b306de54861ca82e70d0d2536413894513a60d3c03780730cae253415a88f90c820b9c365886caa071b2ca8155079ece477c20991e08cef262448c8827069e01bc03986770c4e195c15b821712a6541c373887d276a2eec47c46779312546c05b80b500ea01cca90921b252219dc4e88633254954864c480b52a3602dc33b89d3254921ae425886a93a7197c4a649898c3254842ff951b0c36182c4e989890a3e2a8aa90d5210dbe18644a955218c32546c2ff912112a5522e365903ca82f1b7c890c73b0e0540f63a693950629209e4138918a02318842e0493b850e40f2497c0b511c3008ca1348bf816e02cc03a80710d6215842a34827aa362384413893b125624bca4586c9111e207403780710a06137449a81c509de03fc0ca88bf02d6404249ad4170ad1209e41389532a3624d4a7688bf0292448447049358e76546c03a8071126a15242a286b12a3b1474382482780ea01c436288e12a425494a4588bf127624aca9989350a92151449784db0d621aec36b85072a3a22344208827260e21f427c87310dca0fac2e6865d0bfe17cc4a255339256522c36281492a63137ca79c88d105614a2890c07300e253cc890552f83de04eaa95c4c70b21549e9838732aa4b53b449d55238aa61272a90c92b11c21444362948b2a3f210443e8e42aa3b1b14a45888eaa370c744a9894d2a2f1904a8ac6d329e154460378073056a0abc32b9492aa1721343e554ed86a201bc03894ecaa1303fc0ce4ec19d821c3aa83c6d51289540e3e48bbaa9f721f49da8bbaa9eb165c2d554f384ca2532a78c6c5193a53be30c86e6a9db15440f5819aa9d7184c2d554d989be13baa62c4ef062e52de3e7881ea9630044011822ea95f02cc0108120a94b21143a88684a943369c15b486d90da2112a4fc845109a))))) (q (q (q (ReplayFast.packedGroup 6 0x3efc7e78f9b00ba2244206805b003a103c7b88fd31f6e574c7ac88e30e7a55e41268f8c91cf226ca6448e3915604bc2c848ab803e003c2a783e0823b33bc85b898b1f2201642bd813f081a02f4055811d09a51d9e79485fb8696057a135cfc5081e3ef208ed0b719de262c7c8811d04d601746718cd5081e3342135c26b08da15ec2bc857111d2103405d80ab00ba0164027801d0bf63f0478e8f431eb63ee40d280410ece1cb4924865909223f2c17e82771dea12947c788e70196572417447679eb6016c7b980bb11b209347c745fb84d615e42b888e9017601742fd8f550ece4cdc4558f8911b30e146ae48ab80b601741268f6c8ecf01747aa805b1eda02ec055865905fa09347c445fb881a02ec055805b081e10547b58f531f7a1d9c396865905fa17ea3b3cf530e52573c02d8f6b017602ac18e83010bf709347c3426b91d2006c007801d2afe21d46d3826b266d047685b8cef13163e44474840d091656ec99b811d0663006c007801d10ea09ae1a98110823b17ec67790b713163e442368479091a122c20695bb023a1d9c05d80ab06620c0402e826a866333bc85b898b1f22122c20695bb11d24cdc00d800f06620d340884331891a0cc4677840d2b76122c85b898b1f2223a499b801b001e04441a988d88ecf15ec2bc857111d2550445588e30ecd23a605e80b9289d238e2b8801d26ea21d2455c05d11564cdc1c2826b9f263e2420a8f8e823b1034add848b091a11e423690b719de262c7c8857b0af215c42fd80b900ba016c02c801d2ba60474aa0876711564cdc1bd838526963e147c48f651f1e3cdc7898f8b1dda3c9427a84a5019609aa455c9a30f591d9e1b882e70ece0d3c15c47678662511c05d805d00b2013c00e82751156238c47387671eaa3c3c7988f57034a23a425294028ecf016c02c803b01061d9c3d2824d1e663c44474c1a503a9239e02d82bf057a3d8a471c05b1dce093477443318176007413f82752b923b9c1408eea823b007467795d3081a56ec245848d08f242dc4c58f910af602ec02e80591aba571499b88e30696047419888eb1dc20a1c7aa8f0f09ea3d6a198c2f111cd047602e805b00b2013c7c48f651f1e3cdc7898f8b1dda069427a806d094a032c9ee8f8506660cc47928f7b058a0472471ccef081a56ec24590b713163e4423c95c5266e02ec6ae801d2ba6123400d800f02220d4c13a88d92b8e23acae48ee091b323a447188d911e21b24a5d86410f913b8602e80591dea3bbc27a8ee0ab930a0c1438f4a91d725cc17788eaab8f3bb47a682851ef5571605d80b90e1a0dac04c55bb803e003c36783e49f23103405e80bb0156017400e8fd71f3e3f0caca8415081e3f447ee8fbb2ba656e4956871b0e3e1cf46ae897309a63e4424682ef057223aaadcc01f001e12241f052ad825e162a77ec48b09a5262e85b8cef1dfa262c2b992acab6300f414182e8a55b04cc7cf475b8eb6059a8dec0bb01560bf24d1c0bd003e3984111498b9dfa46f4677497d92fa262c1e489a2a37b04cc7cd4efda16e33bc8de8efca49302f4055847d09a546f620983bf00ba49242b991bca493017409995be9dfb42dc677840d00ba016c77e8573026649ec94291e508324a5c66091b2a2b7007c00783e50caa0f8277ecefd026604c48ad4efd80ba3bf48dec13325113bf62068419237a15f42c08efca24b4ab46b792489dfb3bf4099927ea0af134c32a862c9dfb033c0048059003e003c1f283e10d9e1954236848d0e5a04ccadd912521da415c07381a91df946f602d92cf240e4bd4660824f237942dead690b6a367093c8cd50b78bf643344e4840d017a02ac4d085132bb617ec86689c91342144c85b840d017a02ac20c91b32b9202f4055805b1982135caea9204a367104c20680bd0156135c96650b78bf643344e4840d017a02ac02e89a10a2656b4ae850b5aba6429e12791b2a143017402d91fc9e0f4b7c21092e299df33bc02e8f07214941ee00f800f07c13c1e02e8cef214e016477d85730af604e277dc40d2ac133be20680bd01563bec20c84171e0e42d48578cef216d3c1e77d840d2b8e103477d8413082e016c783907b2106571484f507b8ae6428402d8cc120f53c1e02d908721463304127907c9e0702f405584d29dfb05b4adc41fd83fa07ec3504efb9e12016477d8f030bf656c477e81351e0e13d4782857b135d56c67848059038a04e4ad685731e0917ee20680bd015615942fd95b109ae3c12ad8c565219a56c4aee55df88223edaaeec5fb081a02f405595dd09ae3e6aaeec1330bf602f4055840d2bb7135c7e755d98b2e190c2d555d78b3a170aac0d5811eed573e316862b0b3a171aae6c0bb015618b432b82fcab8301a444c45fb8bf6573409995c0ab9b573c20b84132b9a17ec20680bd0156016c00e84d7240a4b34ae995d5849e46eaae9c5bd1b75573e86695b1081a02f4055805d2ba157362fd95c1081a02f4055805d2b9a573c21081332ba3135c96f55cfa19a56c402e813325cd573620b84190bf6570420680bd015604ccae4c4d725e117ee20680bd015657242fd841909ae42baae5d3b5063517ee20680bd01560174ae545f78bf61abc2fb55c9881a02f4055805d2b92572e26b90a4ab931034ae3c4132ac2427c02d90832b8b3304ae1c24f20f1570620680bd0156570426b9096ab83) (ReplayFast.packedGroup 6 0x9b4394945f091a108c30e80930a3a0a9c155861b2b9e3b84929461d817602ac02e800f003a4e8c17e822f1e31108e02c813884db09b4067803300ba26f4206805b00b2108c86a8df301c632b427e91fe884701744de80ff081a01641278423027213f62be92ac88470174007801d1b4e37321e1c085023a00cc3d0876301fe017402d8059009e342c6d08767115204e4280851d1192233446b86c909ba1b5c30e86e5110621ec4018821084613f41e383c301c60e1c3a281fd2069342e042811d019e00cc3d08763081a02f40558d0b1dde36a40404f199dc223ae47590da99af003c66b4eef8e561c94394805d137a02ec02d9051206a094c8fc90489a1702ec05c80ab00ba016c00d816902e2443c81a815f04a60d241a58d0a9b0f1594042811d019e02ec05c80ab00ba006c0e781d502d205c41b8826d221e057c3b3834b0666416c1b98d0b85f241223b3c0b902d2006c02e811d010a09b488781610a9205c482880ff081a1d9c77a905f083a107c83390690ae61bfc82b476780b2017468589bd0e5a160409c426d82d605a402e89bd01fe103405c80ab00b2006c00780950a9e1234136876702c23bbc7408d869ddf02ac007809508fe153c02e89bd083a3bbc3548e9b0ae614fa777c0ab001e02542a780ff081a01646c3d2ad02711d9e02e89bd081a361c89392ad083a44aa136c0ab02d2003c049816b0172017402d801b05560d2c0af9117049e446a042c05d137a047420680bb0156016466a8f991e32038c7e180851f8209b479e81a5022e50f43d18f291f7e15f43b380cb01a63bbc7c492ad249a3554ad947678afa159402e80591e32069466a89bd039e1d9c0b892ad1ddd3ca602e840d2ac23efa1c3c171070d25fe03581f90e891ee601c838781960202136c05d010a04d47e0408580ba103405c80ab003e003c4cc850f09d6144c7d983e112fe09b4042854f03e20c744e4426d80b2140407f8138810b456c02e8cd5137a0214396838f269a1ce44da408580ba016478c80e300b63db405e80bb0172006c1c392d7022e1e043c394650e9e0214794815f0f720c8419a8fa71efa0b2c0fc826d047e19ac2e5867d1f8d021602e80591e32038c08b87810ec6007c00783e108da02149708eee810b00e4a05816f010a0c8413f835492ff10344cc801f001e01742758fb307c2143c2a992e712fe017477780ff1e7a067c065876692ff07944bf52e7881a007c00783e100ba4b862468fbe9f8701747e18fbe8f7302e400d87b8a5af017402c8f190172006c0d681a91f4e3ca43dcc17f0666057a3b3c05d00b23c640d280e3017602e43b381cf0f461e84a1e94151b0a3e9c1bd836506420ccc3dc8f288ecf01740b88eef017202ac02e801b001e05a40b58767012534d60b88d349f87047402c92d725c203fc09c805d0ae63f0a970c05d0af63f0a96bc05d25ae56b47e052d78a121434963d0cd13914b0e02e8fbf2bbe3f4a956c5810e5a493605e80ab0922134a900c0591e3525f6206897ca0af1c6c39390570b1947e66aa8d5ca0af02f40559056a3eb0a1c04151b78b0655828dac59d0b81226615f8898a2ef094c7f650b7ab9a428285ac25321214286abc8d55871a35527e5c25321053e4633285d48ea71d4c3754f5b8172006c9df834d02c13d4e3e7831a9e873d0c7cc841d24f13d0e20b840f1f2d3c9636b93a09e07094c9264d9984a648c2677cf8f04aa3f624c5c41508363eca471c05d06624dea2bcc579258610849634579883a107c97343858826106420b92d68663105c20c92f0823b103405d8cef216e262c08e85790662104c20b8f031b320e14949933b0b210e162068413082e3c0c4718579001201641c28ef50e5a3c9409f80bb11b10e1647180bd017602ac93e8d5d070a134a781c8ab25aa15c49664d999316047419884170826016c78191f904a63662781c98b023a0cc420b841900b63c0c907825324c53c0e677898b023a0cc420b805b003a3c0c8ec95d32ac53c0e677898b023a0cc420b805b003a3c0cae9825922ed3c962bd812f25353c0e129811c9dfb1944114831b2a1616ba478c40d1e05238eadd8e86866333bc4c5811d00ba00741988f072142238c20e90b52581238e02e92de8663262c08e805d00b60cc48ff88e304ae4b9a471c11d1316017419890b719de238c74d805b23fe4a1c2b88579001202ec00e88f1049e46d412988751b76366c32b88d90e5923c64c5805d066233bc08e805b23fe0074ae9824f23690cc685b8cef13160474471857b00b204fc08e8421083a42dc677898b11c615c42bc8009081a017447892c71d4a3bd4396805d00b6480c1278331236d3bd605e80ab1df923c608e841d216e33bc4c588e30ae215e4004840d017a02ec055805d09a623c47408ef51b3635741c2c38526920bf277ac05d00b63b9e12991f491e302ac20680bd09a642dc677898b023a238c2b88579003a56ecae9848b11e23b86173825321b523c6004872d00ba016c770838511e13b8602e805b2af223c68ea88eb849e462a471c579081a01749729289083a4b1497095b9255915e605d805d0e7a238c47588f10af2565a478c05d2af24932475c73d0176105c47485792af24962474d20125dd238e02d88e3082e094c90685792409238e02e88e3251215e494248e38e721cf418f411d931642dc677805d023a)) (q (ReplayFast.packedGroup 6 0x1e1ca1e839b0f4636ac0e6832102d205ac0af8f2c91534b0c37f81351e820694071840d009e3eac45483810c5a18ac2ce88af039a22b43cf48af8386337c05c80ab0036003c0b4816b0126025404d8f2d19f6152c0b048a9834a038c02788af0f3e22a40ea48cd8ade0bfc1788f8c915702142b7878f05fe3e3415f8423047a04d47a080d3034a0474071804f00ce05c43cf81cf1153159405e80b90ac23f423cfc7a30f3e50f440283ed87da045a17fc56f084608f409a8085023a103417f8f412586069437f95cd237a55e4ae7827f06e20a8c779803902e2032c697478f80b63dc217fc40d0eda0bfc153c40d0eda04d405e80ab09a6135c8de857d0ae6160428e8659054d0bfe676841119a10a9e4d180bb017202ac00d8d550e5a0bfc1a982a70696057c79188d70c2e3f723b6c9a3017a02ec05586ff1aba573426b862d05fa15f436793748adf1db42b780850832104c0048423047a04d4206805b0f1e451c8a0956722660aac12c913c8f1f1db42b780850832104c0048423047a04d420680bd017602ac3c788a91b4a459437f8d5d2b9a135c2be8d549153002420695bb1dea41ec24490a08f1f1db4211823d010a1e3c09a82530832454c127956722691e3e3b680850826108c11e813504a645323b6c56f0846103405e80ab0eda15f426b476d8ade021420c8413023a108c11e840d017a02ac3b6825309ae0694067803301c602ec00f800f0aca15cc2c088a90f1e0f842368d351156361482e8d6f209522ae06780bb015650f43d181d5049e0dc4180904d198240aa3c7c1a501c61e3ca1e87a3039e07540b883711aba411a454c565034a033c00480bb0156003c3a4878f287a1e8c0e781d5049e05a41b88093060238bc67d91888f1f3614892476d819e15bc0428413023a00cc211840d00b655842b9876d0e9247ea3b6c4230ae6016c8fd84230ae615940d2811d081a016c00f800f07c211b469a90388c3b094c8a8456f810a08f4211856f2b5a108a2b7c413081a1874455856f259d187628e840d0826106430e876d2af2016c454476d8f1e002402d876d1153497492291d71982093c8c6478fab763a123b6cd55216e456c968461d8832104c20682e700b6094c9048983198247da211c11d010a03fc02d8423082e18743b692052a8e55e4ac9476d823a03fc02c8139023a03fc30e95470af6108c04284170176016c906825311d1187620680bd0156135c0428423082e104c966805b240a238c2068cc12ba9108e042805b0c3a13d421188e31ee21db44d78515047a26d418e89368edb021430e840f08463edc08e84f5047a03fc20680bb11561db44da87390b22551c4b982f126763e323b6c0850c3a13d43c74423823a187404284f508463bec0f2876d11991e3e28989988edb13d448481051331108e07f84228c3b047407f805902723f3c20680bd0156187426b476986f215b441f87ea8c3b15ec7eb423d847a3e6c20680bd0156187426b47678072038c0d295b7070d187630e811d01fe01642c1813c8e9302f4055878e847b018411e4493803e003c24983e0847b021420c805d00b608f4adf91e5252e093cab3919a847b021420984170f52103405e80bb0156016c11e927d1caa477c1278253232e48ac17e8d5d054a135c2be9374847b1ea4206823d0556559cab942ab9dea56ec05e80bb0156357426984d705fa12249ba423d881a021420c80bd015608f4948826d88f2134a11ec0850832047402d91eb04a648d412791a100b243bc071805d253a00cc206804f00da12941d3823d0f0246dc439915c847b0164877805b23d602ec055804f0e8a25fc11e921b28720a4c0d281ad05f245741c19274810b0aac02e808504da103405e80ab08964a12155c11d00b2021407f813c810b09b4042805d0e921d9c3b682ab249e1084929805d00b64754127956723150aae3b6876704da021402e805b05561da421082532405208600f800f08f20f82155c74905551db62068767010a09b43a491b70eda0aaeab382aa8f6f0a1c03f476d8e92017402d957d2406094c9294767810a1d9c136476980ba016c3b447678e92017402d81351b361d9c3b4c25323fd1d9e02e805b083a3b9a3a4c38b2af10f060c6872c86c3107c740426d810a047402e805b04da45548a18767229e0d848de82a30e910d8602e805b228600cc81280c906c20f043b2807f04fe335c3a4c24f22710f0602e8059218a038ca1e8d8522be35bc8b3436180ba409402c90c501c6016c8a18033017602e4055801b02d2443c0af83210e92457c0d682cb1b0a1e1c127839b22720d841b882f904fe0a4c1e091488e93006c05c815f064202ec055805d06fa510c8a495190783016c02e914303f20b140648067081a013c00f800f29c61edc3dd87490ed2093c43c8257227211b41e091690eda458a3b3c08504da1d9a401c6490e1d1d9e02d805d04a6450a136c26d10061d9c0424803900609b4042811d00ba016487f80e32af20dc4a69480384da021408e805d00b605a40b891fd20ca1d9c3e390a68ecf017402d8f0323f90f0e6aa83c28c3b047407f8059026d17ee05c80ab0036003c0c385fb012509b613681a500b20174880811d01fe3bec2b9813884db103405e80ab04da135a1e1c0bb015656ca155cee100ba23aa136c085023a03fc20680ab00ba003c6c387a30786) (q (ReplayFast.packedGroup 6 0x1b2c387485d8c7e23cc425cde90b2e217442588b3844a53aa457c68d038a0b9c1ce47bd8f7a22bc4818659116522be462890f0c7e01b40338473101a214c45748c58f7a195c459c2ed11b522c636d8730915f37a448947bd9226198445788db0c7e01b4033806b051e1ef4429863a915f18fc32b890f122637a4309885b10d21a1a456c605044219449ae48ab85a6092244cc027002608d2448c203048d208634694210dd51ee69f980628f6f0e841fb479f9a72050213cc4b704f11e3e0fc954e8edb012408847678c82192c3248c408e93193454b474581be036c2c446758cca198461346738c32182c6144331866222422fdcfd306630cc478345818c361864612457d8c9216bc2b7c86b0d0d14e607d85388abf081411945358d820ec4268c5a50059124e36993cb0e61123e1b7836d06924de2241c5df2ab111ee1058bb886f716f402682330c5a0a6c14f86f9066a1cb424484ce857f12d429d855e85570aac4eb822513bd0aae10e822113d508f60de836c83ab19cc061867482a3544c0a8411d823a26842858998823b144428389ae810b016408e805b03aa021411e841721b210344059105082643e415590e2847b0164405840d00b63c74788840f082a3c6c78b8f2105563c4cab3824d1e1d047602c81d5047a021415f811d06f604d4786437b881a02f4055801f001e1344206841306f6016423d8135218d11ee02c91b70912430a1bdc40d017a02ac26b840d082615bc20c80591016016c24190d72212559c37f90b7219e0934870411d857e01640ea880b047a021408e840d00b614d40198413083215bc2be848f06f6558486b91090dfe42dc2c0437b88da10342b780591016016c02787270e3a152cad3837b091211ec86990fd200e42e487a876d00ce129444c90de86f711b4206805b00b2120c86b9109201242ec2408cc100ce0e1c072910306f6433a247c57d081a17ec249848f090517ee20680bd0156135c20684130ade0164405805b0906435c24a90a10b03094c870457d881a02f4055801f001e134626883e1090515d62a9819e8a6b075402c82bf1df63c6a27ec1710f6d0afe0ea823d010a047420684fd0a6a104c15f856f0afa15cc2c0805910161cb477a90fa8adf0164add8d5e857f15cc2c180bb017201642b785750346069c85e82bf21e515d602c90c8857f0ccc15f456f8832160c02c840d00b615bc85f90cb0eda094c860456f8832104c206805b00b215bc2ba90d321fa1db412990de8aeb016402d87492016400c3b68253200915be06780330aca34d423688f08a6b13f42b9805903aa3c7a27ec05903aa3c6c206808503aa120c02c805b0832442486b8cc1049e433a241c0592402104c87b442389be13b21f6c817078720ec2b642ff8e624c249d042a78c9216ba0eac423023a08f4042856f03aa0bfc153437b8ec20e9ca25436b803e003c1f0915b09390afe1bd836a854f04d4206801f001e0a9c15f8f410ece11b41f042bf854e103409a907b08da10343b384fc854f04d4071840d017a02e402d804f07861d2483d8ef11dca3ba4236806d094a0e9c0d282a71dda034c15f83ed277a3bdc22a85730bd90a9e20695bb054d0f0e20681351e823bcc2418f8d0a6a3f44ad584932b7615d48ad83c30e59120e0d28fc9094a01b402d8f7101c6013c06988aa85ff0754206801f001e0f8420681d5003e02f473095bb047a120424190a103aa121420688210ade0bfc0338ef285ff07542068423104215bc11e81351e820754242846d081a20842b782ff1de50e6e29d816085ff06942b7811d01c6021402d804f02e2032c3dc876307da3dc415f8f8c83ab15bc211823d023a0bfc1cd81d51df604d42fd85650ae63eec01f88f108da11fc3a287671dd91d160d280d31a6a3bda2fdc40d09fb55842b98f44866b15f42fd41d5810a108c2b7839b066a0bfc11e8135023a038c02d804f09fa1e3c25283a703aa3dac79d8f87057e0694069943883ab038c02d804f007e07547998f371e720afc0d68d8528721e04a23874512fe07d479a95011e61075601f80e300b6013c0d281d51f0a3d946c282cb0f0250e43a2897f019607d47bd8eed2a023d320eac1a50822038c206805b009e034c4568f771ed21bfc1b982c10f3e32f40ea48ad81a60694071804f11570afca1c478f881a016c0278f3f1ede3e2c7d481a501a60afc1b9879f03aa1594ab044fd847a14d4211856f0736047405d80b909fa0dec3c783650e4a1c7c39480ab001e0d2caaa478f8e561ca409a840d017a02ac24f84d10ae63eec394872b093e02e400d800f003a25f43c78f5b066614fc0af86bb06a622a611785c68f1f03fc791819511920f1c46244fd847a14d4211856f0736047420684fd2ac204d42b988f108da3d143b38ef689fb103477d857319d213f229ac0bb01724fe404c4335817a007c03683351cc2051219ac535066a01b420680bd01561e3c23f8cd909fa135a3c7c335081a02f405584d1116213f445983c719a114d619a806900da019c20680bd0156329c3fc8ee31de214d492484d70bf71604396433580d2019c03580bb0172006c00e85fb1dc63bac19a827506a6057a2fdc06900da02ac00785fb28be11fc79543ed8f020fb4a7e439b810a15bc17f8f8d084608f408e88ab1de623343c782bf026a3d0406981a501c602e400d88a91b0a) (ReplayFast.packedGroup 6 0x4fa4a204f2b9e5609da970c6cb10814b5e9c386eaa5874bfc62852ad89c2314294ed2ff16014a4641393e9237949d636a86d718f131b626e8c6ca49b1b24420524983120ada90dd3632a753ea63648fa91549480e3648fa9187148063648fa919013cae2d08f2aa3ff111c6f851978f9e465a8fdc6c91be2400a327c64f079a3a628fcc50f079613b28fac70d2651443e4158853221d475602683e4a37b19ac36c8730a36f137c74c51b5a72a465e34c83149c9f2a947278aaca317050c1a145f38d461a9c2f9510f904e358c58d484fa21e213a8b4c5132015459e3218647148539662e485c307ba39628b1d0a118b5457ea85831aa2bb1b4c87d515b869a152c22e815b126e150435d86bf11160d042e382db090a09dc0cd914f003a54d28aac6bd1115304e283851318253a663648e98a29f02240f0819aa2931b24647874d103231ee9ad8c7a964719ac59151478da61b2c420887d21f6532428085ff087524de2a6834d126d0eee1dc83ba9ea73d4c387514386923cca544c5070a2231ba51cc643151123ce3238645147109ee479807504f60d340ad819b018603049cc81e306d945068a086510c9e2a2a8a0cab10ca63102544c6470c8a2a2223ac07d111e204c23a513d8a2244e6082900a924302144905135808a0252899c5112017531480551278a0e2c42892c1050f93223c3e48317103a446e34f84f0a22f036404a510f903a13ca1f6c3ed09e5442610b831482bb139c0ae8540a20312ac23250fd820a36566ca84f0a1f71b2c6fd507ba0f6322a87cc3b30966119287bc1af03660d0a87ac5970c8643be9b185aaa1c70ee407d93691b6138ae3868e2aa1bf12ac26b50db8db651ca86ccdb10956128286ac0c106d9434e34b8734a19f198424950cb805236c2863c34f1e65431636286c71659430e168827ca183009c014827d018636c2824c0bf0182412285fc82d1ce142f64528f7c9c17050c70550b9804e4efa85bc61b0d0938c61eb89ae89931324062401f803e38c2853c6cd0e721cb2850c50b189941ee2818c76a0d3076406250659bca417607f8143033938c605e8db0910b154c43e8885102e20fc718505b89be154c6b1882f105a206441d8e30a0af1b2ca415051903a213a825d4bb276e53224bec97d0d221a4c31e95490a5925f64468e83105625f2109c213040a170a824c27d005636c2823cb03197a2c2a6f8c6d30a2237c46b14f079e0e228281cc5110a26308281ac3d7129940ae1df85c0a04b06dc0798160a0174e846cdc87d276a205c6cd50078d3e13ba802c0dd09ad400e7d48c869c9f358c26f85111c9d3f2630f859d1ef53f0e30f91b49f534c8c6b14f9190d21a127c5cd6329863df636c95888baf2684343824d0bad3dee36f85f29ed719945ff4f5b8cca31927a2d39506353cfe97f8c4e9813142c28a8c088bf737a42828b1086630cc42fd476f89be37949ce84ec8c2b18543b74f1d89ba3c7279ec01704693ce6351872c9e6f06bc1cc4e5389ba394a79ac79f027d3cce36693509137226c9d04f3187de1752795c2050b8d3ca6281835b03964d62791c5fd0bea188c9b94f21898e14642c34f1d820a394a78cc6230be9394e36b8e529e2701342504f118a1e140c60a4f0f87b21282786c3dd045a171a783c87f29913c0e08284dd14413bee36286c916193bde33294409deb06bc0624ef187ba1282777c84110fa5322775c5d109253b9e2818c7a9dcb0d6c3a34ee38a1e14446154e138c7619047094ee185e23ae2760c5110a0626d2740c2d10601396e3638d8a9c0714246274de98a1e140c5724db784160b6413e4dab885e17f43134da981da044260bc50f0a22140c60b4a2b8c8228aa6d2c2050469362e3218d8a9b3713bc6cac69f062d28ae3248a2a9b17165c7414d898d9204147604d878c92325264ecc9d0dd535ee2888503162935e6287851115e135ce32486411655000e16080029abf06ac6b944fd81a613f269cc721294134d636c8f909a5f03349c44d0baaee50ba3c8c0670f21335e3249536998312bca2e43b789760eda459c649116525fe01d91f48af301544bf4385870a15e265ec6612a6532b606c940e985307949a94bb981be50c2532c2d5287d277e073940693af00e46db452f89c214ba44bc2c7112d22560188894937f1b1498549738a9a25ca4d9c20d048d0afe0dd82be873706ec1cd438780720e1a4d7c5532b5d268e16b933a93431804a1548eb81b2517a159c0d9056521ce029887290f3032443c48658012219242fc73910bd17be034870b00da362c9be8d8900d635eca7c8d790bde365435a86ad11d50596385870d02ca00a49ff80c11b6206e404c47ab81721c2c05e87aa8a7306ec29c498385b22992479c8f31306025a13dced708ca00ac1dc8e5b04f5260e00a801704ee030c232497d8d3614b24b9c15b0a8524de0ad85410d7e4de2489c06900d6382a479c0af016209dc015846491e312f416e80c491d7174c2fe894291af12e46e0484b8f7a235c42548e982ee04144d3484b80da212c31f8e0291c701b44d992ff137d235e40886cb0c7e2112466c229052123260f59538918b2114408847290971b2c31f806d00d6212c32a89971c2618ea147d315051d212e42586cb0c7e2734709885d80da01ac31d484b8c7e231442e86591096265a462c63f00d6019c11482910f86)))) (q (q (ReplayFast.packedGroup 6 0x78c370940f228e016400f849728420e0419f822f1d3950861a6813f026e10e40c085c10d7a4c8aa07c5530caa4364a01806f011a451c97e540b98a214246085407817a007c26b84969e573cac05d827325f9500e1a686bb0d7e13a42e3815711154fe632a93f9115300ac00b859f11514fe6443873f0a42154c32a834d21b201bc04680892806125c26b80bd27f1500e32a855321b202340378887069a007c6d893f9a5fa4b9c06180c1004e3cac090833f26f20e040c0813ca7e3142458a50bfa17e53a2892cacd158a449456153e98b32197c31c53dd947e2c7456c8b1b05de197c92f53cb896a1582303c44f0c0d4ef605d8276a75706cc0cc4c9d8d8a32729b1c65315f94d861a0834300e64b9a98ec07100e60d0a97ec34d25ce00b40ab9322a5cf0c34187802ca40701c4037819ca403078409c51fb8d964d825f0c88d105653a42968be1089e2fca892c44f2249436686c849ea317036426b515585a209da084c10927e2073a8a7c3ad08c945262278526a28f1b3c386830d0b421b0289cc44f1979449685f92fea17b014ca2250658db61984398505b8cc256d281ac6410c9a2a92808d0110c8a191c5465011956e194c62350038d2e0d5c31c852904c6462a7d4c61f0e0d2a2e3208a8a9e7f193452f4f038a16561cada41e783ce0e62771c143068139deac287328c6f16842ce955a88eb1984227931d08ea18dc13183570d360d0c0a1930e98f717048aa85c89453508ca644a21a60e46f250dc5f90bea269625d9372926f02fc0e09398918b195481a48878d9e19548fa4527911a20ac42288590a56149c0a1869b0d2e18f4a39826325cd181e270901088eb198431b86950e650c66365874d108a4e543c18319052201dca84436381fe07140cc415d82ba0d8c3038a21077239d40ae9349088e11d490083cd2405181e2a98ba502ba0d8c1a6860702b624dc22e85410d7e0d049918357003a453ca9a819901fe4d545c94607888e05749a483630d9622344158d631739120628f8bb488eb05749a484471f52111c90082290c264d92239c6bf1cee52ca1b1d3490d962a5c630822908e6153449b836304f511ce2238f3f18ad0d8e2a989a5152e0d340ad893708ba150462782630d7e0d041ab94b3229e227ca0887bf06c64bf45f7415d910e181c1df86cb088e05745458473155a28a423a8c3c82bb221c30383bf088e195424083d708f20f744628a1b1dc631ec0ae81110c9a278408290ac9dc7286c78886cb0e9a20641df8e991e0613ca50dc6cb0e1a1d2450d8c0f111e20fc30b8c67217a393e0e5856a8c2f145430b8c9c918b1b2c62e8aad1452193489248878c0e0eb42238a210caa0f5c8ad88c5110e31ee3a4864d15062a9428790bf1ac5221e1d68db1096e4df4367865523ea12141eb834d0d96111c4438c7b0e763b8c801905b193a185c60d4c7b875a36c425b937d0d9e19548fa847907ae111c39f8fc91c9e31ec7d44e4f9ed64bda63dc485077e1b2c22382ef18f603fc3a6888d103220ac2798d630a1e306a63dc34d0aea07143658c27908228c63f38378910f303c44391fa918b181c1d68a210d962312510c4690a9a09ec49b48c5955a193462e834d077e111c32a8481090a456c63e84df0e9a223440c882b20ca13c2303cc270d96111c5d2860708e7231454586cb088e1d34447881910262884082935b16f211cc54f4a21911e20fc51085030acd11ce03e8472918b2a2c54b8c33143601f44624607974a393c613870d0a96195430387491462193455b914313c2041453c81cb153e31e628193aa94631d24288864d22722782303cc271c9e2e942a586550c0e451c365870d0e9a206463c83491e6628c40828c7a98f32e946138607228e1b2c4208869111a4c1c3a688190caa45247e1936326b62fcc63c8a9f0cca4dee1778688a6c70414992cf7d145d452651881052291451e32a86cb18ce3f0c4468c65260e3df285ed14317dd393e6138e4f1dae11a454580b1096e00a400b8093022242f48a39362a17b31745568a29187a041403e8ffc9c9f111c32a93250e92393c3268aa5156e358c7e18833217a2ad2727c7490c9a27840828e4ea64b195499284470c0e1b2c9de937b20054ef69bd8c66a76f0d5c9974f3f911a20ac79f539d842e16749c4c5ff0b89309e6138f8b8a9a24dc13d865522b5309e6138f8b1dae2a2c25b9362a3f71b2c3aa91faa6c74df422386cb111a4c1c8fd90031f924d8a8fdcc671f9247fa7c5d325069a1b3c38686550aa61cb48fd87491f161cec3268ab69f171cfc7e184470c9a2a947c58ab4a3f7111c9c4873b18ce47ec6435389888e1cfc9bdcfc326c71b2c4469307105647fc6b18f7d190947fe7be8c64984f4c946139147a6fa1b2c76b8a8b228d309e30387490c9a47fc55246078d961954777951f0c0e309c288903518c9451e25591472a3d4c96365844718fa2ab432693248a6b1c34016830d0a694d66143831aa6a708a49a8c60f26371b4c98d4c278bfe185c30385c10b3a309a992d32518e14d361d684689517192c3268a8aa64b138499253498c9a19245585147a28e4d229a5c6d721f5335e07f8cd6a637532498d887d0d3a56929a4c50b0a2a3052994d3952a7d4c8e9bc834105b609da985d1e504a63e6a984c14325cf0d5c1a144158836105496044d989b24e82413c66b104e) (q (ReplayFast.packedGroup 6 0x2a5c63282ef0cca48da1d7c34d003e2fac528873b110e2e9461e86cb075d20de41b886694a32fec61e8beb0d960d345d283af9082223444f88530cc21cc439b869506ae294210dcc5f04360eba555cc3d003e17fc30f8661108221a444f91bd17f22aac175c2eb0d0d2fee00f86cb17d62fec3208841113e43348de83dd0c3e2e8a616cc7b07ba0f5405c80bb06da308a5fdcaad138a2fec17783dd0c9a17fc30f8841191a21a4332868687bb154c32a834d18f60f5c1ee836b216d29ce17682f114e52fae00f814302b62fac39d8887187a31fc616814318a530b6365888f106630b263fc6cb18fd314e5cb86cb2a6130b66298c2d261e13846254c7f911e20cc62e899518f92fae5f58c8f0cc21b2c320884110d22d4c52c82ef18fd323e0ad81430d9631f455684df0c9a53ca63fc64d0d112fae3658a9118ba2fac3a48c6985de19848864b3190d2219c42d93070e621cdc34a93d8803f007c5458bf51df62cc45868b271af6328261fc34d0bc62624619c0b10ac130ae3308ca29813140c6504bf5803e2cc48088bf50d962e2465085031729300e44f873697eb2cc45d34b7b896a11925b9c3c727092cc6083801f11f22cc41ab8a8b28e12cc61a6815b0bc60d0c03993af273123e60ad854d1f16150a1d7c8f9075e1512528c34304c618e2083c01f020e3bec4798a51163e2c0c6158b0e94a3041c5288b0d003e2bfc77d84df264e2cc2528c01f020e3bec5288acd16e62afc288912496e723cc579844f111e20cc94e4a51960a23cc6158b1084374e0463d830d061e0f4a083c01f020e2e7c365821b09be29445b9932716f52dce7738c8e94a3086c3659011111e20cc528940f16f52946447883f0ace323a10dc6cb2022223c4198c67186a113c9614107803e041c545821b16fe144487d86d7171524965388c1d17e911c610291548437314c3658c2b18d1041e00f847118122dcc28884df0d9610341a68a8b111e1d348db881d10664e5443f83bf09de03fc0818107043624940a18c5f18660c143758c030629249628884df261e4e843759303273a49d23f8c59d0b89086e1df8511069a169c528821b0286317c9818c030dd5086e49289270a2237941d183d10fe21d0410d930298670d349b14b73974a2dcc365941a98571b5c70c4c1da78a19ac2cc93d898132db45428b87089e1b2c1a685268c2f53a462744718c2e007c4b98c09158a23cc55f8abd09be11c42278acc98334e9c2114c099582185e00f861688e30f1c27684711022206a601c2172711185e1a6861718061b2c6049011111e20fc60c8c1d0a1e159a60cc6cb111e20cc5bd8c190a1e502a60cd40f18553026545851122b9300e1a68617187a1b2c6018c3f181231fc9938c8e98071b2c4468853260e223c4198c330a2640e46018475183130ce365888f103a2dcc5b18c99172d185e3658b81150a30cc605861718b130ce5428c32a2b74e1c9d04c338d9630cc6339149186930ce365915a950b2a143298645152d2a1661986471509503e2278d62a6c7317c44593230b8e005439393f091e723cc9b18a46a8170f1c8db540395e62c0c823cb0b089e411a9f8c199033a035404b53bd802a00ac1f0538198be222c2e1515baa3e14546008c0b2292303a6fdc70f0f9e0c5434c8dfa987b30f43228647150d30f661e86531559451e2d0859f25f942de1a68c5f0caa17042e183d527024bf2778c6850e9319043a44eb18aa619540468ef09d3b154c32a8017011a0f7486c4dc98cc242da6bcd4ff045e0c3419f4c5f8d7a16849914c23869a0d041a185dd061a4ef260bc5530caa1b3c38686c1228e0c3c9b48db1093a01bc97380b9182702ec1b64c0d85d60dd2604cc7f09be317a4b9c97315e24fc4593497392e635e428a8ae292e72ba42898b04803f0d3400f815b0702178c2a986550ac202dc05e845d097212f41c78dc507aa0f5c1ee86b10d761afc273802d26f211ec10985fd0c55178e0598936871f12bc22e8496870319548ad897286d701bc03a80a9016e521a044c0590279007e74e83d70a42221c2f194030112007c1c0838e803f0f741eb83d50aa619541a685dd042a0cfc1a1830d061e4b9c0c093690156007c26b836a871f078c1c78059027d0e3e0f1838f00e202cc05a80b71b910e3e1ee83d50caa0d3410a92e7071e4de22f1c5591d3a0f5c29a852107ba0f5444385530caa0d34367870d0b7a1cfc8e1929b070235542ee8c1324c2093490645dd80e200649b04535981a305c604940a897f1984342438fa7ce04fa044c6551d3a0f541ee834d0aa6480c04482152806221c1c78381067e1af4186822f0b850e3e2a9834d1845085610993bc81130d342a992032806156474e83dd07ae0f5444385b30b7a503c1c783810332067c609815301123ac424685350d661b842ee85e3067e12fc10a93bc8a6b16cc29a862aa81f3a741a685532806308e1eb8521281d14d661192fd003613a429a4c23804e13a48a34c1380b611ec139d2e7067d085600e821504e6031229ac6cf228e14d49b4805b00ba02ec33c85fc981b30346098c22a81f078c0cc93e702754ef69de92fc981b312c62f850d1819501e9b985f6a8071cfc44353f980e2008c9914c23984614146394d99a3ce36647ce4f2b8156501a74ec88727f21cfc32a88a90aa64364037808d1e56500c4628887069a) (ReplayFast.packedGroup 6 0x2c24510886688eb085456386c9020e056c10a8475003e2444523864d10422fe41ee4475820e056c10a801f1042221c39d90cd07ba17fc37d861f0df218940ea84750a1e198494f4821820e0e061a6815b0a9a23e42f1838111f2007c2a6870d069a3ccc0ad85e30ac202c40f18988843718641788820820f041c10a8acc820f086c479888b020e2a2c10d82150c4a2c0c3648661097e28fc30b8ad89117086c44588f387ae3a7432a8107069a189463d85c100e22a02445c21528061b2426f9327157d205625a8ed68437086c08345fb85da1a1a1d7c4ab1dad0d8e3308a288437085410d85ff0c3e0ebc39d88871516500c1b18af7164a2c5c2278b23221e219c34243638bf62bf45778363163917ee5458ac50cc217ec1b18afb0e931b649c545fba2722b821d7c21b0c3e17fc10a83af110e1be42fd8b2515b62c14520864116461b24329c2ef10d917ee17d81d50bf62b5c3a48a3b161619841778e4b1d7117ee17d81d50bf6291c5778adf165e143c177866524c917ee0ea866108ea143c97d933525e511d63648a3715a6191ca359300875f086c30f85ff042a0d341d78b25160a1b2455543af899e2a2c17d81d527ba17ec56a8af30d923b8210dc215075e086c5928adb160a290432086c918d1086e1d7821b1d3a19542a9834d06d62fbc1ea821508ea28ec585890515ae1d2433082ef25ce2cc43444475875e086c32a855306d62fbc1df82150d9211d458e8a3f15b240d4634461785de443223ac4df08ea143c276881510562654866814307b911d6364821511fe28dc57783dd0c8e050ca98421b8436085455f421b842a0d3410d42eb8a1e0baa10dc46d11e611d45928b0504362c5a23ac46d11e611d42fdd04708da23cc1b1821b15dd11d65818ae70d9229421d7c215069a1cec44388f3075e2ba457b8b05162e0f1c2fd8b250846206c40a8859260e20ac23a43af957e0ebc30b8363208d185e89c8aee875f2c0c57383c70a1e2c3c175d3a72709086e22786c90a4d08561a68bf5042a0bac39d88870436056c1d784bf11150ebe35988a886c70f1c2878c1884370d8c5fa821505d60ebc49284bf0e76221c30b81431516086a30bc6cb0ca62a1462b888d1056185a329c6cb14f254c43298a83132a0f1c287882f1032108a53cc6cb18362a2c528c50f194124961b186cb069a191444693071056214c492847516fd2496a0788afa0ca2e2a1b1cbf5042a0bac1d7873b110e0d8c5bc44bf8a3e0c7455143638e76221c1a688af097e050c5b68a8b0d962234983866106c63df461b4363869a317c365888d260e0d8c3688730915f1b7c454c31d224112fe5458b710d96223c4198841113e22a2175c01f042a0ebc39d88870c4a187c2ff834d15161b2c4208869097e1b2c420889f10d21cec8ff86850cea143c18e884110d222bc49a421b8d961c3c3e7834d18be222c18291fb062a03fc10b85c30b8a1c9c9f880470339085600f834d05d608542a6815b11f2178c86683dd14da1afc359854500ea086c38d8c3f0e0604d4380421585d60ebc00f8a51042a167436f8aa5124929c61e38e98924b1b2c545884110d224943308a7914e20bb43444a79a6f6295a492c6cb1516223c419834d14f2149c0a1844f06c62db210aca51042a2492445cc5f2646222c00a802b07c21712492c6cb151622344298841113e0d344928b9b0db219ac2cc87330c720d5c131834302862faa498c3d30b812496293844f237a2dda454c527132a113c8de8c30842b2944175834d0caa3a745f6807102a624941eb88a90b82085435e914718260cfa492ce9d17da050c320807117de2fec1ea8b7f124a24c497349258d962234429888f10662104434834d124a30745cd4bfb8d962104447889f106626548de8b8497df3a742a986551e56451c2e04beb8d96223c4198841113e29e48de8b9a94f3149c4ca844f16d9294617583af003e29e45528a8b0d96223c41986df0b3a2e1c5288143173a0d8e365874d10321c3c3e7834d09be2fac38d87270e021404277836312692fae9c085c3060a4422552c01f0dbe55b42ce834d0caa154c74e88c507ba170c2e0836b02a60f5497e8d79040632942fa4a798d9629e45458bee94f3195474e8bed02862fac0388aa514f12fae3a49035132a530c5f54bed8caa0d346164aa587ae1704540d0cd228d29e6420888f10d2227c41991ff132a32145fb8c1b154a18249804a51970e26545ce438194da1afc9e5854485d70bac52885ff0d962a2c4208869097d0bae00f8625069a19542a9836b05d6056c1c08c5f0bc6559453c8ce50b8e0f549738a6c94f3154c0468eb114ce066a536d379260a0d02175c2eb1d3a007c44386fb0dda1be42a986250caa0dac1a68c5f19ca171c1ea8c2314da1afc9739591182d29b61a6937905b60db411e81b3027d0bae74e801f0aa6189432a836b14a2187c2ff834d02860bac35e830d045e171c1ea90cd25cd0bae32086cb14da2104447886910660bac492c9951b922a02175c6cb111a214c4478833108221a44ca89250cc20baa536c6cb108221a453c8a6d0cc20bc43434a79911a214c4208869183a19841758bec94a3007c5288a8b0c3e1b2c5f74a51803e0bec30f8625075e1b2c44386f90df629445fc864d14f22a0c28782f124612fe630f8bef9082227c5f5cf7d175d29460ea82fb17de))) (q (ReplayFast.packedGroup 6 0xc6600f84751756007c1478475003e168c35f84730632165c5cc830517062e3c26e86d30d8a4e846f8887d10f6216c43b93070c6a18c423d45a3803e11d42d1864714b5168e23a801f0c2a0c64362834d173220845c745979512428223ac4750b2e262459245978b2e2b1c23ac4750632219c2888b8688eb168c18c86430d2e0c1423a85e3124911d632186c708e9168e18c86430d8e0574482951e89a3168c268482189c2223c86d883306ae3b8c294469790421a5c49b8989955a08a43289351063124de41085978632190c2cb48218d2e2c9434b8a4110421a5c0ae8b26922352f427d4697869a0c6434b891110ce142c4c48a9f0da61b1c328893693130c6443389110d2e0d342f186d30c861b1c49bc22928e61d344478357272a20cc1a08315028622be34f852890cf22bc4888319003e219c54f828f2695219e363865110cd24969a58a54904319844104911863224440ae8904922322bc566489b8da6226a457c643115e0c6234bc3190c2a2e7434b8643115f1b1ca8f461586320d340ad88af0681165e36985970c2922be00f828f115d24162858d7b160122be1ab94708d2f142c2888c488bc7142c2888a8e8633057400f8bad06320574530431986320c140ae88af0d8e11d4482431982ba0c645d9815d115e1b1c1a6888d1056178c1318697173d178e363888d10a6178a482c15d159d0c661a6815b26f2098c1a083570a9a22bc3638acf10820c6444f86990e6922be3288643156d2086307882090cf08a46fd48218ca21b1c420888d21ea21a44298687050220823bbd1b50e9916bea5b84f082bb16bc0ae801f17411d56a9388668b5f05745d2815d14b205745c686430db61d5411485ae8eab088432188f90b5d1cde36d84e1283e1cd231cc08d0ae9149e03a877682bb057439d86cd003e0d3429386390e6e1b2c4828c8118ea22bc3aa4905869a007c0ae85270e6e1f0c366873b120a1b2c61549058c7e47d451c47378f861cec5218b2b0c8e0c740f18397160e0d5c36494728c7318e4293c15d003e241439d86cd0e6e149c457c63f23ea4502293c7370d8e1cec1a68841113e149ca6547559082227ca658357111a20ac39d94e90eaa050c039939905a20c741ca47378d8e190c420889f069a1cdc457490582b60d3423986bf06820d5c0ae86cd0e761534aa0863f0d8e210444f94b317260d340ad86c70d9a1cec2a695410c7e2234429937904c6178a293c3570a4d23fe0a1819890a3184c7534639803e05743e1873b069a056c23986b10d7e0d041ab831d0e0a1404ac545af8cc2184c398946f29e9149e18e947888f74f3c31c415d82ba007c293847b07ba2e645ba85af0d9644e459545af869a45245d5447b803e149c1ee815d08f621442d74697867e4de41ab814328e61a5c2944851869a214439b8a5e90a31b1c1a682ef0e6e2104446889f10562de456682292632098c5c98755a9d24c24a5945af803e057429383dd0ea911ee1ee834d0d8e16bc363873717e61b6c270884117c251cc41d889f02860d5c2b38f7d0e620d041a1850917fe197435986bd08f63c645ee4527803e0a3c29347378d8e2104446889f1056214c2cb86610e6e400c398452791fe05742938143120a007c4888c7510a22c4a488c6db29d220cc452888f0e621b2c3308b2a920b007c6408c6b1632198436d86cb194523fe293814302ba1b1c3aa8841111a227c41594e9132a14a434b87310cc2313a3aac6c71082227c5c586db0e6219845ce45af8eaa16ba445c661172516be5f8906517ed149e00f828f003e149c2d78bab10a31b2c61587c38db62e3a2d7cb1316561b6c3308731113e16bc4204527803e1f0c0ae855910a21b1c1a685530a4e0d5c1a08343060a098c42288590632178c52f452782ba1564363801f1116149c86d8b92911751cc413c6db14a9149e428834d0aa61b1c413822911160c3411b91a7066e460447f8527108218cc60148ff8d8e436c5c5488b84520d342a98a6d03b2066407f888a90a30d3447f835706820d0c186827705a20b7455d8acd10a228ca47fc8f90d8e51ca47cc6db15850c66114831891e71b1c420488b8d8e3d4a428c66105de499a410c5970c71178e2cb827b8cc218e20aec15d02b60d3423986bf26f209ec2f18a6c84f715340ad827b0a8511ce2a6815b069a39d42a285e32795057600f815d051f19049a4415d88e60d340ad88210d7e0d041ab828f0d96007c0ae90db153905761478821069a056c35f8a6d02b60d3441086bf26f2098c9fc86cb0a9a24dc2a1844702ba3a0c34e821d06311f0e321934888e70d340ad88210d7e11cc53642918452568c14887c310a111ce0ad834d10421afc9bc826327f20a3c365854d126e150c2238d8b02b90a3e00f828f16562c1c8b386c91082227c00f815b069a2c4c2398820904f043c046819c851f007c1a6854d1ae61b1c0ad88210d621aec35f84e527f24de41a08a6d04c611ec16d83570182076449b86790332066c2a18f2301fe01dc223882715760a3c9aa8a3c851f0bbc14748279616209c584482182b60d346e28e7508ba178c2b045af8d922c1a133c2670d19156e09281290331132625a855a898313042644475845240f21eeca3922810e061da840a842b41442d741078b820134117401f88ea041c0ad8215003e2414585838107ba19842ff861f1de2) (q (ReplayFast.packedGroup 6 0x36ea084c0e3034a0422834c5490aa20582828c0451d6d411e59583ad013140f625e949c8b9319542e447498cca1d2281dc7250e46066281cc2dd04f940462568408a007161c06e858a9fb3183c90d4fc1837e11940148120992718646494fb9843a08845964f919f222b2410e8a5a9f2308941108a329927184c3058c9291c323840624f8b84a640ea799c03500c53cc6018807e9e574d7c6dd4f2381ce0532790c35103353c360d28d8a9e0f148c0b04efb8956134a778c165059d3bae21394c69dcf0e9c25283f49dc700c40314ecd815a03042694ecb8956453a540c02b00522a02760c7390b213aae2ce861f0b853a9e10582d9284d3a0e25983b3081539d677b82f12b09392e16b8d7d2671390e1d68b7a9be30b841244dc585c2518211bc04d046d361638d8fc29af31374283875309dd118e25a84629aa319349a946978cc21a5caec4cfd8cca4d7467e88491a1b0d5c434952099fb3bdca3789a094531b1477749bf8cc226fc1cc82e71451313e0268bdc935311fc765499980b24d84079802c916b174c2e7928a913709bc00f43c1835e057a0c7c18f07811ee632c82fa8ef706040b0474ba776091a27bc03301ca05ac067814d189e018a1f9c40b0056091a17fc4a5074e0fca0fec4271a19047620e846f1aa1045e079839a822b00cc3bd40859be21f9a027c04f010a35e205cc0cf10e600cc3dc40858a020bfc3308948809f266405e80b90ac2017402d8059009e1b14369811d1c8621ec983808529664b94906910b20e20b2c27b8dc501c606b408a81fd19f90216027811d133202f405c8561010a017402d805925ca483488590b305fe226c6e284a907f2038c0d687fb26de045a08ec11d009f2154027874b0a0643344d4474ba19a26d2027c999017a02e42b0892d10aa017402d8059009e4334aca92e5241a442c8388ecd116a00cc0718139038a26a427b86db0ad220ec41c8817260e07f4ac794b307421d2c6c24999817a02e42b0805b0036003c00e811102d22664aca90cd139248340428253049e49848e1822f04fe0a8c44a906c933303fc484899910aa4334760900b13693866ac18b1c9c1b49dc2e9926c9bf70d341a04df18fa6373a6f4c14929d1373e183832a9b93137427c4dc58ba63baa6c5c0cf039a52240314d79a19a253a26cc51109b134be7b385d31f312716749887c90ab271496345d78b2a192444f88a11146212442a87510bad32d630c82ed0c9a28a24e2d5171389272608e89a90a062722652c54f1e4113f601c84fc948f024452344c38a9e130a464c73d1191326632c8f0c92ff03344bf4c298e7230a25dcc42f1771275e06589d6944315345104c238cae308a597c6cb218928c63868b2e89371c2c7558e6d26fa02621bdc43506f512660299438871303641c4428b89361c9c24c428999320a241458a30993321043a687e7272a4d641bc4c8f85ee0bd40624c8d80960e4263fc105297531ee06e94a298db4e5ca5d4c6985720adc17a827c98bf01bc03a849e947f0e147dc8a3f1fb1314e7628d65092d17761a680b3016a0db42ee4003819a000a568c35b15a1313ea0a8758987f0d440f58da0987b137c2784c379c7606cc0dc819a985b11a404c4c238b4208ac2e14213842609f260ec159021a067260dd1dd049e3e5260bc0c11dae0262609c02d02ae4d82601c1b314d92fee1328e0c851b099414647438f5a1d0c3fc4963860e258a5fcc71f033d24ee90a893b22fd09d685c827497ef4efc0cd4bdd80ea2f725fac1c106812fce1ad8a4a92c70d6c19542398f5a026411c8962944305645104bf18e5a53840cd49bf86ae26fa5f7c04d0b811d0e9f687430506059a083c6bd040e041a5f6c1b9277d2fae0138dce97c31eac0cd819f00e22cbc0769477009602645eec3ad00592d6e234859f075a171a5a3c0e3022d1d6e16d827c847308e43ad4b318c6609a2597c02b004e1c2c9df93f701822cae7308098964b0b7c1224b238972101258ec35b06ed28fe2088fc089cf15342738159147e2dec2a24a3f8a9a28fc2a0846502b24da218cc31918da316253cca7916b52c5e1ad8b3496170d6c5a24a8395063d3cab8917095fb08745dd4af7808e32d2577c1bf027d2b6605780b10cf92a0e56c8a8295d349047d8825323e50bce16682f285ff1b4c17f4adfa3ce46741278f9c95b72d643358b5695b309641268f6695af05540ec819895ab37a4580850915c52ab67d0923504a647aa555c19f033a07649df4aa58122548a551c6cb1c192a7e1ad8b3a950b49c4918837322b12a0e8e795711f052a0618883b094f30d6c5a34a618aa2429a077c0ef01e21b02528c51f0e0118c6369863083c3078483449899312473c12b8f82948f154c2c74a3f8a9a14fa51dd4fb299128e61ad8ef69443139c2a04995ab9621a24c4c25504be3d9a49bc2f110d9249678395b4922312e42214905815e02b41b64867807a34ba293c4b70a4d208616a836c88f70f3423d46158aa218523c5c65f1e611a5e4248f908c6b1b6c48887308c631b6c5ca45a38dbe168a30ac1e50985168e39c85190b2f188c38044cb8db61384a0f873089871ce428c952a88f70f2c603447583ca1642239c4c70f150c6626f92ac82bb132c26180c4803f11cc23a801f063205746458a8918b511ce23a801f06323224554864702ba322c590934b18dd) (ReplayFast.packedGroup 6 0x9647f6838b06fa083c7f245e5a84e3fa2225c42d14190e3621c844a841f446c7ff8edf019e3fc40d080c1015a02fc0288cf719ea198ca138ea704923fbc7f380150056083c1068feb0b96179c2f285e104b21b047fa90011fda12a483f8d9f290a3fcc799840d1ff2357446c83e1071a0bf498984d6a2373b7ca94825d04063f9a887c1bd02414436a678fe685e7129c17950fb82d2057a844c1a70582201283fc06b058e515a81dc4b10ae61582818c3b12801116622c8ffc9f8f0e2c7f743b9896a0ee27c5c6811ffd3dbe1298ede9d9711e47654f658a764df22bac34d0ae93d8e12c8fe69ebf174c1d084a907f539f673e8dce890710ac2414f5586a6021c0cf4f4fa59a104c7e74f4996aa0d6c5a04f0b96ae0d6c5a14bf397e62932780d0a908de3fe277fc6cf08d53be60718498927f01ac49f4eed831635b2774cedd1d4a174c7004ea989ea156a72cc04d07cd3816064947c9adb010c0884c8b80960442292c6cf002a149262dc55b15cb1b345728c5b0a06142c5864c5b95ca1b3472c8c5a95cb1b3c3668ae518b6141c1128c8a95cb1b3c36685030a162b9269bc4f51ad934166b08e9b1a6e34142ad4df39be6173c2e88ea89be738142e68df29cb3141c5934d0b8d9a0c7c7344c5198a246848f5824f1f413146628825704a23d3a628d17104ba3d9a556c51d0e0127564ea8aad1dda09547744aad84ae097c81849d5a09a3e2c77c49cb93122ab24dbcd0b2af63d1a083c107046126ae1ad8b3e91c33c044708f0b04a64222470c8e104aa3bfa4a9cf5f135632d44a98f5f135632d47a649ab9ebe096c12e82511ec9254e12a8f48846f0f940158236928b005401583e48cfb041488d91fa891f04148fd40198c3200644d5894513961b2433e8c09136d006624780b7004a0064205493f858e1262470c25704be41fa00cc6df016e02d40598019015217fc62888e10bea1674309893e928b123c05b802512a64dcc2d1840a925f19649954919a84e17d245fc025081519f632089d48cef1934a14448f8cfa254c00c80b3016e02a405a88e1091e0044011836d0cee43ec17c8e588cef02d40598019016e02a447085ff0cee3d5445f860b221a251233bc257003202cc05b80a9016a238424780b501660db40398071239a47c448c911e891f17fc247951b282e19da247c019016602dc05480b50bfe23840088073004601c481d848f0d6644841be892f1cb308bc65ac25704be09748b7492f80de00440398023055e24bc11a436b8caa0dac1eb8c5e93a317447e3492f80de01cc32b8cb48cfb254c4978f63128a02d405b867d004609144e88e589ec702dc05a86791f9127462e889d0996b0d2c15a48bf80ea01c435888bf0a921512497c92f196a443c4e8c0b5016e19ec4e84919864a24624e8c0b50046091403a8f6f00e63d8c7bc85cd13a1443e2e889449ec73d8c3198f78a21b02dc05a958c939f05b40e7492f939e17fc36f80b7016a24bcac65109816e02cc2b0503b80e601c481d50fb80e601c41a58342a0770d241a149cf8c26273a7aac0b70166158a750c301055d32d605a8023284e3db40088cb49cb33f1c2e78f6c996b094411a8f5498a302dc05a86789897195472c4b2d8cc232d258acec51aca1272588c02b00520c42185c6550b8104061858101062d25ce367914e91cf2c341e68afe8ab7156c36688e716222c02473d0fb11ce13ac36786cd12e631dc11286cf0d9a4d9c63b49738ab6144462548e78d9e1b344b98c50862b034471c41fb9cde17d208cc0e3023107d60fa81fb0629156e2ad88e703ca43ec5be84eb22a24422572c22518c525ce626910f2219239e2ad81ef0a0203fc36688e7063e04f2473c55b21f61b340948b01162a13ac2898e5515ca39a421a8e5e8ab743ec28080ff0e461c643668141027201642ad89731d42162c0df831f295e140439187190b22162c25786cf162608844738a3c962335ec5884a49965a08845244a419642088452049738ab64504275850121f61b3c366903b0462377c6e5915912e610d46ea51598e461c642c88435224940ee2ad850101fe04e402c814121f61c8c38c86cd063e52bc75085910b1612bc0df88e7991e239a680c04d1a020f92473c7190e4a0e641ab86cd11ce2c52750c0ff0a0204e481d855b22823a843668d7aa0774f9c81d5155844a08745545151844a4d9a2add141020a140407f813902821c8c39293e70ab627da8a7c2a30461452634e8314a28f018ca4481d6a28343ec8878b010d9e3134366910d18a144e61cc831ea24b1b3c366862ca21f1b3c62682251601316e3678c5b044a2c12886c6492635053e0a782fe9df711fc06c8efa9fb307ac2c54dbf891a36fa639c427085e3a32637c595293d312e36786cd0d86312c6398c6f09d619247ec8c70a2131b3c8848b128c87190c90d510b8382162a884c105143d43ee36786cd0c32184c63b44cd8e461c6426681ed0b213a8650e8b11020a312a682c4f51d410e6e076839a8a6f0c1c68243b9877214dc6d850f584e20d12866c2df0295432632b85c297eb06ec5fa478b8c121e2a7afd0c52b023d7a862d0c504a6093c8c850c5a2f609648ed50b98352068c86450b781a242da184c309062d08e638b8713056208e285bc0d31e8142ce0679150a1431c9c394819aa0e300ac011801d002a0d34139506d8406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99a550caa115313fae11286490d9221143a69367109a4e54275953f11652a862818aa09fcf08947f34fe99efa19942eb4a8f8a1e14245474fe78d962114387884d0f9e45242d54fe58a163c927f0c66127a93f761ad94b29f8f10e4267436f8ac6056c1b74f8b834a073a7bac5e11be122be1eb85c886571f4c41688af06553dbe03b828312753d8e1da93729ebf009c01593bd18960f92575caeb1ebb2b841e68ae29a4b012c6924db18942152c6d8828a9dbf1cf4aa04ec581ca04525dfc049008a0672059c0a9016607c2132c265177d058607681609cf3010c88b4e6d81aa2a7e0218094892717f42fc865d0bfe124a456ca9f169d073635186ad039916b611285ad063515be309864d0cca15bc4564d779aee39b48bc82571eb939b612e82511ee935de8e28fdd049e484a2d6d50b0b5935be024813c9ab7471c31991b899ef192ca524a718c9629c267ac4ab08fe3b5a23ec47d209a40bc140904299631c6c394839497f71b2c5fd4bf98e7a0d4473c486ba07a39b2136c6490c021654342886b0b51016e02d826c977f19049f44bb98cae171a552c10d2745251e0e085608f73196400f477b893e036404947718d9254c23a7c65915491796242934c8aff03b43bd457981a61d3a2aec351073111f623e9217050a464223ec2870506460a22cc71d17f1115e04f82d981ae0a5ca1a409f813e0b6487d8fec85b33b7c12c825305b23f9c1018fe885b3027c0578edf04a61792136c2032061083e2068a0c828f12ac136411b8ae64d0a04fc09f1ebe3fe408d82e12002027c7c58147177e3fd20a3cedf028e027c4488f62828f046c170900105b23fac03582df1fe20aec061809f0482083c7fb826d1fe60e840a3420fa0023fac03583a7028f172c254911b1dbe014412c8fe71fde50147f984130ee20fd47fd87fd025a515c0d68fe08237027c88f8ede813f3fe47f6820f20fe3ffc08d84ad028e3fa404f842f09ae44845dc87b905f63b7c67b824f1fce0a847f790a7063d051e16985e72a85027e83f8fff023612b421781472002083c02e934f1fd644845dc846d013e157423e848b1fee3fcc25386330746115c6ad88088237027c83f8fff19ee33d47fa84591ff2051c800811b0af2134c890857f1aee11b42548edf05a23fac2ae847d09163fdc7f986330826115c9e683f48aff0e9c1d08ff704da3fca2bcc4351fe60e8476f84351fe600dc20684a907ea1ffc3af8fc687f7134c89084d7039b19649ba411b928e41fc7ff8ff908b23fd476f85791fee09b47f984131fea41fc7ff84591ff215e47fb826d1fe60e840a390010952027c76f805107ea1ff46b7811b06023fc47f282d1019e0732136c43504d9046e7fa907f1ff2051c80084a91ffe116404f8edf19ee33d41278d6f05f63f9c7f78ff1054a0a842bf84d7087210d40948ffb1fe63f8427a83a1035a0fec9b8811a8af33fd483f8ff9028e40042548459013e3b7c1d38579019e3f9465883f50fee519418082fb05a209fc7f581f90ce132c676f840d082e135c2c18ffa8af301b483f8ff9028e40041668ff509523b7c0288d6f06020bec7f782d104fe15e47f587750c6607e46584947928e3fa26add4910f1d11667fc80c3017a02dc1078458917f3a9ca6782b68abb33dc67a8d551fdd027e8868fe90b9641fc7ff88bf013e40042e98ff51ede3b147fc8bb90aba12b417d91210b1d35362d38628917f44347f485cb20fe3ffc45f8d4d05fa400406185d31fea356c7b786291d8a3fe45dc91210caa127a7b7d07f1edd3f1e3c38fc6917f172c10782f522823fd402e8ffd097222fc0625141a21a3fa42e585d303aa4002886c5cb115541fe76f825704ba44347f4474f8586515a0e6cfeb034e41fa0a3d1411dbe07347f68fff0e9e02bc0a35141839a3fb47ff84b1041e3d7c17085e12a850e3606e84b10719120e1d58482839b3ffc2588cf719ea037c16b8d97039a134c8908d779fde268e06f8d5d1aaa196417e41cd8bc23fa476f840d086a3fcc01b8fef13463f940678787039a35da890c4d30a9e135a7e3cfc71fc91ebe06f87aea23f198c7b150fb81be3fe27f1c027048d3dbe7ff842f1ff13d7e7b78fe89adf35bc7f745f18bd617c43604d77849e3f9a2bccff1035a3f840d381291fc907363ab87f50eb210346b7842f086a3fc47fa8ff305960e847af8feb03f215e407081cd05ae400425485d307e907367af8feb1ade3fc43ae87a50eae1ecc1078d5d1aee4cec1b8827f1fca538c44b81a706423f8c87d81cc9ebf0b4488f47af85ae528a3b8c3a10952103c2e583f50ffe1d7c01b87871fca1ebc7f487711ede3fb23d7c037074212a420785cb07ea1ffc3af87af1fda2cc606880628f5f103c01b878729b63f923c3c0cf00c51dc62e583eb0cba3b7c06f8cf719ea3fa42fb82cd049e3fbc7f3933b28760a9414982a101863fac2bf81f909ae04a421a8fe11fe613d411f87af1ebd19c61648b30841f3fe476f820f1fd219c47f88fef1ade45da338c6711fc206fc7fe474f84a63fa2338c20f1fd219c43b88fe303763ff2338c20f1fd2068406080bf0f0e4dbc3a7824f04a63f9c7f68fef1aee4cec1498fe51fd6033c03581f90f1e19c42e593392001447e1498d768423084413e511b81a23b7a46cc5e70489083e76f80ad017e509c1018fe704b23fb41808edf1fde) (ReplayFast.packedGroup 6 0xb2479c1cb22e5077600780c11d9a077246ec37504c60b9c1ed48bb8cb2431a43ac65901220ada3d5c64915451e2e25e856084db0f34136447b982211ec61246d5869a3a22300c8f310d116660ed845a88fb0cec9ff405981b63a02027c0df1cdd003e02c800f063a013a13bc60119f9013e007891b009d075e2cc878a81771374547400f801e2482055c24d197d003e007804e803b36f41298dc28037338c6fe824f1bb1003e4a7801b1176003c49e894f11ea075c1128cd6801f01642a883510c321cf43d580bb0156003c00e86cf0e5a195c32a82fd11ba025c4a4827705da30fc36a88751282188423e401b82d2006c007811103af016428d954683a3075c04e81d09237147448d4855820a16b236ac6d510a9245642493b5229222ca484c6992b49016602c892090ab190432f900089b34aec879428986a6024432c82b8817b0d4c32b8a6081130274031405da7e6554a02cc059063e022202cc04f0b462504496851b017602ac180959d017a02ec02e80590cca19ec873408992524954044891505122154490851b12350a26144808912110a2628880591e4a137443e881709de03fcad084d8811324841448089009d13668bd84d8811303fc28d80888513495480582892266215448dc05926990a2648d92551242402c364840d00b2006c4da813f027a46f40e28eed02d207944e48f9d20aa0a2444a534da69a04fa805c5012016253a9a6c1e523794d269a49198a4ab4954490534b8dbe1c1292ad34b0c4602ec05e867b01560c044a086652b3a48da873d0e724aa13d4932534b9242217c02753498ba6468a342c6410cbe1a12995c5950c0216a28bdc6d71259455616d917aa0ef0f5c1854a9b8e021abc2e24a918b42080c2e145e38bc62a6c2838a90948345545205027a04e05bc0b69076a04f027c0b590269deb01c477a4aeb95d62c1c1e38af8800705b400145818c261602976d3fb013140b625392ec85030a04816532787ca0f8432a95d6a647104496f5161834a06b48b0501780ce01b480b50bd80d242f21fcc4a907f124fe071893ea6370d2c19f531988da1192989c7810fe60f42987c61318854c261d09112a4a313d492852bba56613d495d5305992a32f4641511380ae12a4a2a40fd8d7603f285cc113034a42e488950dda45a13d486e493f835a24fa981cd5d01864ab2980c0f10ed94bf62c881b50b0d21ae4358098a5f71db464585c6a5b7011411a52cb83f20b141344f538d9604147a948f180e623c2963c0ad0182135a952c349067d487e96d921f0c664b2a45ad2a5116a47aa961c4a91b3d4b060ca955d22dd11ae026846aa55b037c26b44758e4e1c6c23a529da1664f3417f4e61837612d49e080291cc149d635986bd0be9499e048865921b13f9e3248fe6a437192c4464085828602127f3c6131fcd485e3208a008c871b1c32152158c42575a909c59d17710216042837682770c7c09d43698e561c7c2568368a41b091412582d3055d47fe3208acca3e319249d451cd9cea2c228e2c6610c8252928dec00f003647120b9c149020a05ca498cc2312612ae68de87a293db2ae44f681051671330e0268cc2a37346e44f651c5822204f28ded43d2aa546e61ad89eea36b4e0c64551a786b62ae207ec0fd09a1460e0e58b1c98db03341744b21964227ac0e58adc82e731b40b9518184fa0aba772c2171dc945fe0b58b1ca2f71acc35586b90d7e08428bcc0f5221d273e0d189cea18b141464f44f7834613da81dc1c12075079e1a881e684f7190413d428d8c8e0a3265accb5218908e6386823889cf009c2734be18e1a2f82001c1ab000545de1299448a1671294ad44fd98e7a3f620e6c54f03991d0ea0987429cff01bc73f4ee381a242ca4d4c0c91dc5133628d84cc8bbb12ac4d444b7896e0292012c0250bb9329639c8ca49cdb062c736516f836e4f8a8b3c6ad0d6a07542fc84bb0e164df4a4e80989da34f04076871702ca1c543d5807100522cac532819f05aa3b426dfc0d91b7d36ae6d5862c86f708141bd4c13869a304a634c34f18d1185e326861689cf004c2734be18e2e2f82148c6510521233632888cc85e7015417945dd80221772239c54f08e52b5e2a68ad68c6f167c31b438f8a960e3a871c53d21c5457650694c709393d5636286cb163d273e06589ce9e630a0c798477580a606b43ba4275867602b40578bed04ea03b47aa51598372504216ec2dd1c113d3e8ac8f4f082e103c7db5159a5be4b0420e8fbea2a3153c32a84c707ae125a8a7c2df0491221626e8884a2833fc4197476983961da288fc01f223719648fa51178cca5292886c6c5108118be36f8fc92ad618bcaeb50fb888a336c22150858c46505a83fd343095e02b42b0504d8c961a12821c1e50aa214747604bf98e7a15441a8936b17f140f60a494f2a003508c3734fff8aa24e6a47fc0ff11fd3ff61df894c9fb315447ec4ffb8cb238aa7fcc64d0e993fde36790848903188c2404209841216d46dd4173820a05ca64bc6610cca325a22fc54b0caa117c1ea849e9feb12c426b456f85da15ba3aac7550d093fce332826c9fe301aca044fef80960f927f5cb1107693926753824905be0cfa4d0d15f13412a862dc8628951f1b247244a7f951e2a8452985031fd629fc3128a9c9fd7140c2ff8feb14792a862f18aa09a4f1b146934fed8396)) (q (ReplayFast.packedGroup 6 0x192455446538c9a194a6c3c6411b0d244648890fa8b2b0fbc2ca447ba7a611ea73cce6d1cf216427edd2111fb6094c9324aa98c9a2aa24d5c9ab16a54f6619f81b926f109160618244a7ab10d42c8532386d21022956d3d526464ab29ead2a71f4a105c9554aef95de3cd2991c41d081e3e9a86fcb3706b62d2a86ad2552009211e86f849e8bab048409b45ab818643522cac5950baa211c2d54f5b8cc23d6a849c70b21251056991841527aa4b42991d2f126464b329eac40f25c54f4e9e993d518c52ce65a6835b1671311e6238c66a7ab0f1c1e58c42a7a70f241e58c34a5d3192c3248c42a2f71c2c8bd50ef8d8e43ba956cfad08264ac2623c3cd188d411e38a870b0e26026482392e89ef30804956480b8346069416793e110152fde2a9848d258e2fda51fc5910b16037c4c5c4af09a5106e1279204870b4f4c7bc842108363eda135ca3f070a262c13553d39ef24b4420e8fd2a79f00a41f2534b87960baa7bcd2cd1f9e107c97845998b3211227a1c73b269531d67a18c749edb3db42e785d125193db68f085cd23d927464e88f6d0b9a3de29e6cbbd285a0e624e8c5cf13a1408606480cf204108de2de8236a79745c4819828523914f169af8396a5d3128476b4f61a9364b1c9e984d688e30a4c2384f57876a4da47b14f4b9eae3d843198f4aa5bb0b8ca3a5221806600c404f47438e860e527c0cfcd1f0218cc7ef426b870a09aa8aac4af0b15360e06f8d829e234ba496e863324411d5633087549c074a14ade8f9a9b034a649478633243131d66c0927c98e3187ca0b478baa0a1e2a438c8710d19317606e84d4984331842818c74982b317460a8c0f0a06308262ecc5d1e2214146384c5d9c0631726c0cf9d08264a1a2d4c6c9108a21341e585a90d363a62427c84f22a902861ce839701420b546c053ad8e1615347fb517f82b200b21d6c28907b626bc3a7820500e601341d68c4f17ba2884860413baa2e04ec5008acd170e3c745c951698c962de210dc96322fe52ea09dd517043635e45c3813b03ca2b34a8a8f3f1c624e8c5b480ff22d135e69c495148277545c5bc821b0c321b8c5c98b870a0e35e437580ff10fa205c5b9813b16d1086ea8b8b932a2e2e9428586190dae1b9443f821b16f21b149d68ff914bd4eb61a98091110a2e1a10dd517174a2d645c9864b0a16086a718c4c71c612a5e4f08105152d4eae039806f292d4ea634d84f0a7432a2c693512796022b8c1f78b08960b449c580850b160911ce3208840827715440f2851b02764f9c0cc81950e3e11cc2c58591037e23ac0098120a73b1954ae785c8a73716f44d74a6f85da29ba9ccc28900b221d29cbc4390c59430e15b90c305714e461299228a65726bc532874e844308941108a3483bb02fc0ee411d819204727f4c6d91fd13cc60648f3099af008c66b460d8c8218324c3c30b130d3ffe39e8ffe88fb06e423e51558c924caa36ac54d0da9139e01484e697c31c545f0430b8b3e0c2a80bc069202d0cde19b9154955b1ce455645d78c26175a08ec03d023918be30f862e9fd3184c7f44f6f85ce3dba66bc01519ad422606990889f8312d47e046978c921a5a4ccd31d133118363068a2884e74c7413941d78dba075a9c4c6490c822eaa86cc017011e012c86c43b1876255329c3c4b109a530e62a4854f18714e160f58551187e03b47905381a61a4ee29bdc71b0e3e0ac29b8c1c101410c0e1518302a07b138481e535f827e4d7c887536b8a360d7639e835ca6c71cf40f78472a2c74d8c8b18b80a6c714442858b7ca6c307bc0a051278a22449a9afc14101d604fa93ac6bf0d66052c93a51638a0e2e321ffc443088a0ffc1f34bfb859a07e43198ff095132a248b144758e52079423a8af71b41191e3238bfaa6bb13442fa5359826204cc1cb535386a63fda185c3d506154d460228049033d4d3e2ce956b0756286a9a6c5510e7a4e4299fc65726e93116320864b18894b9e01592e69263195c49852e78052005c9e3865725cd4c3605780c309a93fd69fa8ff49d273a4c04c52e7803217fc1e98c4b0b814aee741828aa4ab02c406081f0a37b0414547517b8a921cb2119c02b002e08ca619c0ad1865011e023819e9d27088c3a144699d26227a1ecc46907b2023c86c5159875626928a4c56103761512879c2b125b60ad2873c04d087d41566ab813ea09b0704062503197764eb4a6b4f03874e444a33fc6c51ce2210433f8f02a017198482645af89be16bca5d50018a9e16427afc3531deb02442a9819a9d9b1cf40f5855c9d1319245144bf983d653b45fc8fd8962f2c5c5a44e818d8e527a737c0af267d363e6c783969c6b414c947846f24f537f69df8f2090eb0d4c43a4807900e0ac26e9cb111ec535060dc93aa91e31b5c693400f801e23c268dc00f1de903f600780fc9263003c4984cfd801e45625fcc00f17f1335e0078f5e89a3003c2684c8f801e509263dc00f2061313e0078c4e8f5f003c3d74c4b801e38d2139c00f04e530960078c8e9827003c63d4bdd801e304a0f0c00f03c129960078bdc82bb003c0ae44c1801e13024e4c00f25cd26d60079360930f003c62543d3801e0f4a4a7c00f2a692526007934e9283003ca08493d801e261a496c00f14c924a60078dd2889b003c2264921801e346a48dc00f1a81031600780c491eb003c986402d801e) (q (ReplayFast.packedGroup 6 0x23ae4758a0290172bfc10e8a8c8fc7561c45844638a76118a293c4af2099114e3638df4871b148c2ac437f84620b3c6ef42e1a6a208ba167c2cf05c10bcea9e8f3685c33ee455942cf844a2922001c7a905e6005c385870d005200ac170837f03aa459c96e90392a0a4fd42ef877f0132059c9e08527137a299416782d712d6070c3d6840f1df628143fc838d0006257a1bfc2e105e6005c38586b50d5a00a4015837f0446298c9be8a65142217f40e1896b0822114a1bfc2e112ce19b4166805505e61c3401587ad0fc602640a283670eb60dfc25381670472257ca3d81f90c664f1c405827f1fe11f8e336870b0d6a1ab400b80290056111c9be8a65142217f40e1896b0d02114e20787e3179a2812170c0170e1600a401594f9177a50b4a1381670f5a114c3bf8099017e030c1709433088e29949e08ed70cda28440e1896b059e11b402b84a91df606acad887f885e71c5c38587110e1a0e7c014802b288e0bcca7c82471eea2ef4a1694270bce059c69185cb0cda1eb4976877f017e26f40359433162e4f040e19113279a0b3c9998e6685e71c34014802b05e64b7481c95050efe059c9e082cf064a2cd2179c9670f521c2c35a86ad0e1a00a4015866d0cea17f41f583b31422026411183670eb62fb41bf910f0f5a059ca2682f2a88f1ad435687e3288e459c33685f50ce9511e5de94270f5a0b84340866c8eef1b143bb94f0a88b1ce4a8e4fa98dbe3ea22fdc64d0bf5510613782711d3a057499551978e1e465c6935305842e4e727eec6df2609286e2ce861f0dbe286c33180c305c24dcc7e44e199c323f728e8c641291d1e2617687889a8b19dc9eb931691671a7445943638c8218641b14789843a0a36146878915f92b4e4828d4494eb0bc41768a7484371fb43e787db04352b465688ad29ed308b4115802c868f27241a34ae995d23da412f825723a13da67c282551ed108861108add043a29d2989c6130cc24afa818c71f0e360beca728949056d2c1e30f90c895272a4c10e8b0694e301bc03a849c84d70e146b2826a90e70bc4818467d89ba14145384569843a540a27cc3cd0cf90fc626e86d90a0622c42348635113e22844528817104a20fc9ad84f90ad200fc43983f1262550fe30d868ca86f0d9c04c53378e7a4c426e9cdd326e54c46367931091d704145c442ad808a23ac82882ad266d49461498230a30f177ca1b50e5a4c249448724fb1a9ce0b54a6842a5854a0bea7a8cf512352490412c8fb09ea33d447c2825d230d276e17889da94df0bc45374f5184b6097c7a84d7d818635f2a1cc70d06ce0264223877f25962842a1acea711560aba601cc032abd4f3e00993cea8630b5498d53118caa4c42233c4670bf90b1602a82c4956b1b1c55a4e3b9c76539c15a53058c3e1c0a888cd5d07b5113e22793048ef71dec267507586ae0262162c1f9058a3fc2813c2b700b20ae2552c30b154a50ba80cd0272222409c80c9074a85f308c016822d130d168632b85a10456171aa15d3a729b14b5e28592d6a8531c2c2a588baa84b197ca525423820a35caa10c5052379075e30481d6a6af1934305866526ad507e9e38406a6cb19349abd46b0bf545762b393571ef93a062a9865517e11f062a987c09beb1b243658b069af7075464b926895e70bec2c0862d23211a6e74c869b1d01211e36d89351bea51ca342c847099d165638d8729073908a611485948c070f2c57945958c0616522d4c6490b5118e61a881e30c7111a623488b083af075c34246dd8dba31be3328ca2906f28348ae849e83af20dc0eb4b27964e35ec5864ab58c864d946378acd04522ad2994c6c72651506e3308acca82709c483854118c921a32a07c8990ed9502e038807300de428415b4f13913e3df2046c553011a3c4a787c553011a3c3a914d229232a09647ca5409826a04cc9d154038bfa10c42fa53298e9a4ca487750cba1964efa9fed3fd072d5006245848d17c24d329ffd53d048510de21b8439135d3cf667188951a2d3ce63568f388c73043c31c4e8980563cf247fd4bb11fe373a0eec1bb03b90f9636386490e99023e04783e48c1f183c7444cc78d8e331a626c1051899164638887150e1615642c884c7075e02642629498a7f3192c65049bf8c8226fa13bc64904ed0f6600b83d8a17b06a485e447d8db6562a13ac27508f94fde63f8c2ea7e72fd42b053f19bea15a29f6d14f12a54fa658883baa1270d4484953ad86a64eb2023c10f008d29ae326864b14d545568aa8590a70b02641be87a8a5f703bc97d4b5b96b602626fec1eb0aa24e146fe53d5886e4f529f1d1692a29366e54595148dcb0414a628d9b0dc945a63209168a7bb1b143a653d38c961a32867d0cf1599188631087f0a33b46747ce825924614b2e4568b1707de3c2a0a0c141027a06c409051d9886e14828bdc73d22f53cfe3208f3e8847144c2114c1b98364652750c25723b114f66ae853d0e9d310e26084a0955f19245574bcf80e601bc05480b51d412f26a3392ca94f70bc453d444f9886320c2278c94978b2f3c5e2850317911576455855c87530ea48894c638c26318a181c045060529ee1768a7a97a7184c5e940fd8d7a03f27f6c2f11fd941ee47a8590972b2e545c44ba7a0f6318a5cacba71729499e1248952974f140c5d35265824204e2908c55324cd16a630885a89553) (ReplayFast.packedGroup 6 0x477c7b38031083a1e1c54187590ec6473c05780a9223205b4798807f239209fc70440a98eb21d8c3ab823323be037c8e782c31ece014406c90330062019c06e913f018e02a4844880523ba069486880f304ea11bc8f1853b022e45bc0b48f310676472213ac08301020a0c0b49443239102a605680af015212a425391e123c6554429d815d26ed08ce06f91cf05863d9c02880d9206600c403380dd227e031c77591e1095208cc8f384170f0e1d5c40281a521a20374056879e84673bac8f084a901be473c1618f6700a20364819806701ba44fc063843304ea53f43b18a830447013401891770b7a088c119827f010611b4524427581ba44fc0d181a5223208ae9f390d084470f8c7f7846d070e4202109c6c72681074e6a48d470e5906de36787c082c706741318e0a82ab1bfc92740fb8b42308c31293bc814b17d42fc84bb0149034e36f8700813714149d8404f8d6a195c02785c101363a4c23c81c2809f1c54385870d01f211b413f804f1b6e034c11582930b7a0a743ad90390b1e1f74223937d1422514c4b58ef10f5a1fe433684a9007a270463640d38e2e1ae435a86ad0d6e195c53183d501360ae44328222813712340e1404f8d6a326438b870b01f2195c02782b701361dcc2f28222809f1c5c38a870b0d6a1ab407c86570b7a317c07d80d3056a163c25094d526fa12ac06f866d137a03140278ef102ce0b544b385fd0efe174c192945a81a71c2c0e980f904fe070c3e393eb01323bc40b387ad12be0514a5481a301a619b49fd8633094e0b144b340fb818203ec0148b2b0382002a07dc6570e2a16f462f822b01f209fc7b480fb0f8e05540e181a1018202b405f86b50d6e4fac1de8099028a059c3d6895f07d623640e08d572952100c069849b0dd22fec4b34155836a002a07dc0bf0b7a1c5c38a80f908da195c15a858f09425354223866d0ff228444b58ef102ce015c254803d059257044af933b0f5103e636783530122055407c93a31dea03b407d911b125e4eb47408bed146202fc060904704fa444207dc0f927460d4c77a80ed00e20554048816908da09fc2d380fb02c621d41ed822d04563da4625932b29ca35f41cf830b07aa117c02787af148e4df42fe813b036e4c0c2068625063e2ec425b8d2f2042567c44a904e836f0554388816307b621d46be835301f23bd403894e5045a4e8c076822b2656013c07d8c4b1ed20f54523809108be1ebc9be85fd061638c405e862a82c703ec38880f927460d4c77a80ed00e2024436781631ed20f5422f8a4707760cf4824940c82c703e49d183531dea03b403881550512058c74e8c4b17720f540168271036d058e14482d106a603e477a80fb0e220554367815b0a7a084207dc0f927460d4c77a80ed00e205543578c9901f6058c4c38bb90dda0f5401682710416378c09d8a79063e306a0dbd4e5277d058e07d80f927460d4c77a80ed00e202447b483d508be291c0b19049277d058e07c93a306a63bd407680711ed20c2c376809108be03ec0aa815328821cfa07dc6af19321acc07c93a306a63bd4076807102aa024443a83db04563da4a72932b08be3574a1893be81f30554048855306a6195c0ec80f91d6226bca918a7107aa03ec0ce939904563da40ab815902c6430406194cd07b503ee32b80f9135e0f542a98a71021a06da07cc1e501f6055413a843704ea079407d8c2301f250ba07dc55306d503e613a83fb03b20554048855306a6195c367810d033a03cc0ab80fb02b203e48618e3b24224cc404c85b70f821b0410986ef02790fee13a8535042707942a9836b02aa02441a98657025e06749cc8f6907f605640ab921107ae401498180c304260f6a29ac2750a6a07942a9836b01220d4ca17810d033a05640799211027a0f5c290453582aa07942a9836b04ea10de9cc83fb8122154c1a985bd1ed23074908427583ca0554048855306a61b3c014830b07aa117c52384ab07f61f0413a8436896f3e8c44a9058886f079439f43fb8e1a2aac09787a884eb0554312900527364e620dbc1551ed24e620aac1e302a9058e865845f22fd05560aa874f27460d4c77a80ed1ed223742de89af148e12ac04885530cae1b3c0b1831d0c4a431c39d8aa50e85058e04881550e9e4e8c1a98ef501da3da422f822d045623742de8a4721c6050c4d784ab0b6a154c367865704ea231421b81d507f60bd461281b7027e268c336866102c50fee9d183531dea03b41ed8bf70dc21b0419e8b1084eb291c1d983531dea4e8c07689af0956154c31585cb154a0f6c25b8bf7269a0fec15f80c704ea090c75394090a6a3f6c9728fd725864b525fbc70d20924f02552c2f700060fea0aac74f0aa61b3c04883530cae21d414481e327463bd407686391896171c1eb83d517c200b49a688bb1aaa09c40aa93bf17ee4124a91415582aa148479a48dd91ba1d3e03a80a9016e53b43a78a4707ae135a46ec1e315490ca607f87c8810b021407f94bb0f8a4ed4a3f87e711ba0ca2042c55301220d4c9d1819d038a02122b4c64d0ad10cae0a4832a963b0d6c0488b1d0fce4ed43e994bb20ba373a58ecb1d29ae07141738ef50512050c77247c98d921f226e2c65909823c3c9954d2389821d3a5e6c81d27512c5e18e8480951b11e41ef4a65819e451a531c6cf0b8e1c4c3604a498b7a0f7a501c5e11b89)))) (q (q (ReplayFast.packedGroup 6 0x2a4098805d098e2a7c819875d0f4a06bc8688565024644fc4e793e7223106be08981af031604fa0b0c57b23c9053e09889a91ada40ca08ec0370f0d00f6098811d206600f40a790d0807b00f402e818b23ce073c8ef840f07d613d45b084c70879047601e818b23ce073c8ef840f00ba4794263829d007a01748f284c7039e062c8f391df081e0ab47b391e3019212946cf85cb06d500f60c591e7039e477c207813101522a7c81982b323c611bc01e90d11ece04744d487570fde048c8f490b3227e06fc0b0403d8566478c25280a902622a7c81981cf23be11bc01e83a10316479c207805d0aca13d469d87f70ff61fcc41483d10c1e145a159c0a902622a7c81991e50316479c02e8565055a434427a91e90af644fc159839b22310ace55c89ce855b062c8f381cf23be04c47b391e9022e0af214ec29d21a1073e0d191e10316479c7b38417031647947b381311b7e40cc0d191e10096479c4d48757044e044407580ed21a2446427a955283473bac8f2418b86f64792098d1e5055a477c0989033031644fc0c091190346064402e81690aca02a46f68def1ece00dc06781cf0f465214031840d083a541c8f384ad09a6124419a42ad826240cc0c5913f030244640d18191008605a402e91e51dd63d9c8f085651bda37bc06781cf0f46521415691711e66096420b91cf23ce0acc19a42ad891a37b46f782ad23d104c68f283fb2232060c0d7913f1ece04c48ef805d1bda37bc21b91e708660cd424583df0b7216fc628443780e203240b4856501523bac8f0841713521d643ae87630f4a073c0d391e923ba12bc67e891b0807472479891ce87f706bc89f8f670062032403b805d0aa205a42b280a90286273c0cd87a30f421c7ca42876313520204206846d23ca0dec4c5858a86f7017416ec57323d106be02e91e50af647a2098c13101923d9a098c05d0262479c0d790d1007a0efc0b4856501523d9c8f28583227e3e2c3d187a1290a1d8c4d4952d0102541c8f5846d045712b4a6041af835e04c609890d104563d9c15ed11900ba159420e89a90eba1e944e78123227d08ae11581318a0247a402e811323ca15ec09f405d86f610348f282bd23be0174098816905ba11b423f9033007a3d9c1f1c9a90192353a16ed1e505ba01721c3cb05164d04c602e91e5015204c423f8a9e82633d9c1bd903323ca0174255813106f610348f2805d095602a426a846d1c0a09fc65c4131881a40cc4d487590ec602a48b884d508da38144bf827f2796473ca9e894880bb017409881af824e479a098c05d026206fc8f441318262479415e850106f61104256959a829f03ac6b6413180ba3d9c15e91df23c60e8c8f2837b081a10bc8f084a5026240cc4d4846f0eae1fbc8f48455095e06fc2f64131a3c60dec8f2842f23c2129415e91df015201747b3803700a201b4206806f0262062c0c0913f2232033c3c381a30eae47a440284af037e0aec0624131808652e402ed1e3057a477c8f2837b081a02a48688131087210bc8f391e11ece13d401b805d029e0bfc81987fb0ffe2a7c9b7875f08da554c3c3929d223244fc29181af0afd04c686891e302620f8c8f34131a3ca0dec21691e1094a3d9c8f5805300da0af48ef840d23d204c40b4838706b312bc01b91e10032014c05480cf034a3c34a968d9f0eae3db4053880520760aec8ee80c506b206eca0e9118826347941bd842d23c212948f5806d081a0b0c3ab87f51dce172c7b6903b23ba04c489f90891b2e473a1f1d1e50a0247a425783bd8cde04fa161cf671352272c62887c72065017615e91df006e0dec2068169023a40cc0c58181227e446402e8786857b47941bd840d0866109c8f38f6723c20ef486884f50586478c0a782ff20661fec6df936f03020af2161cf6723c2479c86884f505860b721dec37b23ca048c219839f95de47a21c3c131227d0dee8f491e501524d0a161c48d08f240cc16191e286d719d40ea91ec85bb02a425584d4858b12bc26a42c3882e053a15ed5532231053e0a789a8853b13d45b042838b7a2a0a13ac0f5024105860b6852302c24462111d485135102a605491e4818f16f468040a9818e37b46f780df01b203748e79033227e3d9c033803100a202a48f6827504b2018c8b8840d05860b148bb8d9905064784a8382230b7a0dec3b191c9151a0af48f184a529f90a0e05491ed01be473c7b380d9206609d48bb8031018e018c206918684eb02a48f68f6701ba44fc06c903301be473c06387590ec609d414e9081050647a2041c27f01050a0e7b382c523ce00c42b982dd23c2541c20c804b23d63f1c236897f010645c413f82830b7a157c8e442dd858a479c20688d723be461c20f91ea858b1074210841723be47ac24191e0858708cc8f491e7083a105c8ef81fd23c109d606f91cf01b240cc7b380a923da1d643b182751bd6272c2ff8cf684eb38144bf827f050609d48b8429d8eb21d8c0b884fd13ae3cc48b8827f04eb0b748e44233834e47a481d91dc81533d9c06c90330062031c11982752a0e018c13a91e1095247a406f91cf05863d9c02880d92066019c06e913f018e1d5c05488050346446213ac27523ce47a411991df01be473c06c9033016202b4216937317aa28341cf852323c6129c237845503b61dac1768da284eb47a406380df01b240cc06e913f0466) (q (ReplayFast.packedGroup 6 0x1cec231445f93e2117c27b44b789422d7c22f84b713e213de0828f530f92085c1df85c8896f12845a4845f05e2195407c8553149e0bec10e8873166a12dc2ce813b071219cc6bd44b7869a03e45a489230caa0c2c36582dd0b862724a7f93b7067d12865ae864b0d962104434951516d612843058b670dbe12dc4548b48896f2d7432582f10d1219845b444a196ba192c420886909424dfc18e8ee1169112865ae864b099e1a3494b82f1063a2d2224dc10516bd120e3658e8a88ff1b2c7fc821d1e89118e07c8887149e2cd43c48b6888bf19045b4444b861a43ca21bc3f116c110ce39d831d1fb9100e39d947887f7195c15b43f99afa352a1f1c625097d0f46325943e879f425c37f90aa874b3e0c37f8f92873f33b475284131d190e6e33087e287131c341a690a7003d0dee1e68ff286f3506c3f140d38c3e034a1b7c54f1ff50dae75393d105610d6601180112a2208ba19ac9ed06350c4e08287c885ff0f1c5b042dd97de170a162c6c919450b0e2829286857f23ac56742bd8542013c7fb42b38b3e171a156d237234609647d1429b853653fa155d3911f290a767b688b48467093c9a44223855629040e58220843f32ac65d8c5b19c508661378dc4841f1b243658ac083fb140c3648ca083f707041b741cf8d9e4cfa0dad07d210e093c78441b1851e19245648b83171e3c742838e5313fa3c9407f8353012222149d181e51741058e2a983530122058c43a41af8cca27fa0d1c54f214d065e7d18253246d06366978fa28317195c7e18eab0c5e01343c241718c8221b20b0c61911e1046e21593c88207053c307814f02c2040c08d831f14ea08c417d9185229608841bc87e70fd24ed443f86e70d321b5c0b880ff062e2c4a0b8c231230a423c0b88a410a222a4a0b8c1e505562a4c0828b128237046c316840d0c4e040c53a814f05f60c7c2e58231230a3e0c01a8787049e1d5c01987f50bc2179c91b922d02e20fe208dca7502c20bec08d41718a0e2a4a081ca7502c20bec081862702370c7c91a41038b9605c453a8161029e0bec18f9235246218b4375887d165e146c5208a93193a1904326821f148623b44778a9d023644cc10c86d709ba0c4c0818877074a166a0b8ca7502c208c417d8af32322463c21c918c82c318640a7c2fb14f608c4167831f230904c63098a2c82372acc54e8511138a3f92084c62d015333b404ecddf012b0964723403f8e521c6c6c78594807b33bc7b94039815e0b5c0fd40338066477c0d1803e806704242068f67007e025489f8ded1bde4794256842f23d609748b880330eb226a41619033139606341c48303032e32b2019c03d2102046c8f384eb1ece00e48f183a3007e0424019840d23ca10bc8f5825d22e2025489f80a90fe64fbc1e7846d08de40cc89a816902fa0274675411b821200fc21691e4807f025489f803f036247a409891e9012a058489f408986761d6a01fd0d123c200e48f1803d21023d9c019803f0236022417f411b881a04268f291e9012a299c89f403f807e3d9c08490d123c2025489f84f523d2479c08d840d14ce479208dd1e523c2025489f803923c64ccc08d8523091a42cc8198223101100fe01e90811ece434401c91e323c2129404a913f23be541c01f91e909ea06d48f38577026317a48f2411b812a44fc2bb80a90589042604a913f015211b48f291e9095e042201fc03f1a7602263fd87ff26de1d7c0448b46822f081c18840eb80a24f7c3c340e580a2107406793df0239025604a81c5073d02760729118812b47948f480950152046a04ac095081a00e48f1809d23c2129402b806d007a420405491df23ca12bc21c8f6723d6033c6cf952d00323db43ab8233100a0aec06281bb037e4464868816b06b10276054809d23c9029e8a48558813b12e42b98d2a807300e48f2844b013a40cc075913f007a42040b891e5014e477c01f8039026211b47b3950707c5027604e811723c9048e29d8814822f04c401c40eb807202a4075903323ca12ac23f81ae81d7029c075840d141a541a075c03d014e420414e911902de3d9c8ef803f07c611b40e740a7a3ca07f401c40958866479201cd1e9007240cc04a809d88fe479204ac095002e2dea04ace4323be12d401e908101d6446407280392066479c054809502d233ac3bc80a71dae148c0a6809d022a3d9a084c57b09a903ae8f28039206647a429d8cf48073479c01e9081015201dc01c80eb227e032c0b891e523d2048c88c853b03764cc464791df09d6045c86881090aca0afa08bc53b022e053c8b7834d1b424c32091c0eb024644fa075d1e700ea00f48408f670192083c8f0841713520a7488c816f1d8a062c8f280eb23bd0a768f4853b26664792107d1e91ece083c7b29118841f0ecc01e908102de083c03a803d210200e44d483e308da16142318523031644620fec4790261062e01e908102de03943ab8759014e1d8c0c5814c839f00f4840911902de3d9c06480a923be3b148f291e7095606be2c184d4831700f4840816f015206ac8f491dd096a253c4968402829f40942ba916e826312ac05482dd09a9048e01e908102d6479c7b3803d210247940678ec523d2477c0fe933123c2148c20b84f681d7148c998403da3ca00f40d790d101d6073c8ef818b23ce3d9c20e814e807b00f48f084ad02464dcc098889c8247) (ReplayFast.packedGroup 6 0x14340748c0f118a3d6c49240e980fa0396320816080fb2df48b1851316c24d8c09d407b84b2466203cd1b31f35001e36d856504ca11b432582c506561994333866900f24fe481e94731082223444793a50a0614241af882328fe1e6c40981c91c0e057c0038143064605b485e80e91c6e136c271844700f6116a003c2650c96159436d846d058a0cac333866900f24fe4a3993a506be2234a3f888f1026072470386650a121e6c0af88411046140c81e81690642001c71b847702ee111c072930907463be427f8f1f08b6136c6c8807b83b6151c4ce8448800f099432585650db611b4162832b0cce19a403c93f928e64e941af888d28fe223c40981c91c0e1994284879b02be05a4190807b00fa03ac0038f1f1b223cba074c4ff07521a82003c77509321eec00380e904d20cba0afc46d02d20c846608c33038e158425a84b902be05b423b80e526123efa0afc15f074e36448968f0322510e9e8818f0321fd057e27a8499225203840af41c788da06ec0df81c72176014c77c849902ee001c074807d2281071e0b4816b02da42f48378a9f201101e6132846d0c960cac33486670aca1b6c16283d70ab2330429180790392071c1d38561037606fc6c690bd1acd0e9e25a84b91d5a3a540368057074e166203cc56507ae1564291826508da3304349864b065619a433386650db60b142b58dad107620f441c866f0f2a203c4129307096a12e470387351d5a3a541af8057074e116c40481db0ffa50f422483f500f214245e584fa87af0994236864b065619a433386650aca1b6c1628ebd099e10341eb8db50ad6317441d84ad095620b474f8eb51bd20e9ca2c8ee687af1594267840d0392071c1eb84ad09563a7c75a83a700da444a1ebc4cf081a1354a2880d91c7e339c68c8051135252143c8432b8db615944588ca32716228c4528751107e1a242b5832b04be339a195c169198230cc76384bd0ac206ec6c6816b02da34f454f8d10858b198465182c519821e2c76342c59db24e0475e426584ca0cac162826507ae19246408c21029242fa1ebc453207a07f462b42c5858a1b1c32486db19460e3e3308fe715990b1613283e30a161b6c162832b18c2308426e8f2917fa50a414791bd15990cae36d86410cc2114c65142c5992a361c5978c2a84cb0f8c2d3865504ca10341eb88c5065618940ea90770d760b1422f866507e22e1c332854b0aca1904948838f0db9117e2a5862520ee164c35d88c503aa0f5c32a86db0aca117c458889f09961904a928841071f111c76c838f014d132e6328f29097e2ffa22fc8c50e5d0b1613283e3118a1b6c22f82c502921cbc26542c5990a315432086610589117e2b2855907c6099446281d5081a169c3328f7d1db2227c983888d105a19046f483f118ad0cae1f18265118a10342d3850b176219941f8850b171109961f1850b04ca19b4284839b0ace20ec9da832b0caa2b3463f8bbb042e3aac632432ba76a2b3463f8c6684cb099444f906516d109961f1832b06b6142c9da882d1bd209949708c7f0c9a2f6c6058c11285229f2132c82d1bd2216c1f1832b0a160c841328ad086570cac23e426595e22b9c39d831d28523f7451b8acd04ca2bb2195d4b3114e1fb444f832b0a16140c284918317b62b8c6058c1125c250a43268a7c87c719cc22f83e28ce71a94339867f0dae2c5c5bb46d786421b6c36b90df0e691b5e44f88a7198e1fb48c18be48ce719cc5708fe716c919ce284856710764ed466393f715f110ce2848ca087c71a940b483e308662f64284839b17d110ce219867287c71a9433f86d718620f8c7948be68daf1ba45b646a58a161a9436b867f176230d4374c5031ce2205c926958f0c7e3ff236bc50b180e14242b3883b276a2bfc63f8c348d4b142c97481fd1869142e28592d68cff10343328f7d1fd2228443f8fe507e230d420686651fd23df4452883f07e219fc7278bde8cff0f8c61746738ce619fc6028f7d113e4ed45708c7f180119fe339866d0a12159c41d93b515f631fc61846739426283c336c50922b919461a98727249117262f3889086170c2c74442298ca208a22cbc6df0b2d1706320942488d3140c234417585e24f4a03cc079039205d22dfc1050b5b089418d85ad179a1f320c5c18b0aed168645692ad16c1166e2a8935288b31c6c81384588b2b1c2c5fb458f912250d22c2c3c705d515fe9738e88823b107408e45778b3a2c1a2bac70d228506a60d48f228abf0d4ca0542bd8d4a059438987170e2a1c4451882e105462fc40dc870b29ba08d415e8c168a17142c33f453d98be310a29ac64d1c49145e3208754846f013411b44fd8e721474577858a896f0c7428e8bf88943187c3f84403863a100a24dc70b000630b2241c34f2789118e36291968317187c50d830b03164f1a22fc1cb1c3110de1a6833e83472d9422f85ff03462d7421b8b6b299221fc24144378c961b2c30f8b6707131b6463741a38bfe2d94365838908c6187c5b38665086e293c0d18b4905e205c45b4443793e2193410e8f5316bd068e5b2865508da0d3c02781a316c610dc5af4463871227c42ff8b6b299221f49da881708c6085c9ce83bf21fa2d7a231c9f109360c6a1c4c0f9149e08742a9865508c62d244398b3502760e245b5445f89422d7c25b845f08c703e4527864d043a118c3bb8b6a88c7))) (q (ReplayFast.packedGroup 6 0x244c3ea87d7104a1e0c46683ed12ea25e44b689710136034c4a143ed80ce01ac1f64187869a255c4ae806900ce250c99183ef20ce061c89543f38d920fc6033806b0a6a193498a43ed92261f5c3c1853485ff0bfc4a883e38a3a01721ebd0c10b2905960b285ee874f212c53042ff874e24e44a8884b05fe243402e899f0a3e26044d6831d0e761b34033806b0ab2161486289910fb2229448994b312c20d5c1a491f5072a4d64468810508ae423217fc05d1096147c18e85010e761b34034806d00ce0f5c41a879d0fb60f8c48983ed07e2266c3b78e2105fe47d446743f1863a1cec02e851f07ae20d43ed891307da0d24416883b0a0201a49f8873687c70f5c41788251032242c480890709c247e404d83e3121d0fb61eb882f104a20644ad895d12ae137c8fc809b12ca0f8e7ee894287af01a40368de525fe266a1d3c06900ce2544366873b00ba0e9c1eb8ac70a3e26c44c28b81109615d4849854b11a6264c710939f16e50f5e1d3805d0e761b341eb884b0aea424c2a583e3118e147c467858511850f8e2a688ca87af0d2402e85010e76212c2ba854b07ae1b2c1f1898d063a266c4238645134d0f8e02e850100d2019c0828e210f2e2064279935b0a3e0bfe17f898e87af017448389030a3e242c2c28900874f1cec36683a707ae256c47d806900ce3624425909311810f5e326864b11ca50a44ac43a78e761b341eb884b21260e9c1f18ac6874f01a4033806b12261f5c3ec88110f3638847038aa30c9a0e9a1ebc06d00d60f5c1f6873b0d9a0f8a1f6c9130fae216431d89a687af01b40358ac707ae271a1f1c7bd1216424c00388b887af244c98f87d6875301b4033806b1c6e39cc31d43a7918e50a445b43858ab24a821afc70d286d0cc60488685135d0cbe06f84cf0cb21a12195d50d05710c8e01689c921e908ce119818c85d7093c8d742c5a826007a161c04d08790a2e6988d330e59017618e805c84ef080c96d42699fa2481c129925a83af075c68442298492030c1f941db885e4aea0ebc4b91a3e188c44941cd941a33fc14541b5815e543a0b0c24b1366453c98d415f8b7618a2074c33127920e1205dd14f0ab9017605d805d0e764d1c56180e9159218940bb8abc81d33fa402e40bb81760efc02e815f0e763d0c9a38161036a169c31281a3279207340e280e9171a2df428783ec81d30fbc16180e8839b1cec9af8f3509064ffa0b0c1d703de2bba05dc6cb00ba057c39d87050d5e3d0c9a381b50b4e18940d181cd01760fbc33681610e520d442e38cb9278e101c84a41cd8e764d1c0da862500ba19940af85ff0e0a3d0c5be85a7034607345b783c7250649ec56c9386839b1abc32a85c7042e08a452a81cd28522e340ed8b8a845326542fd41b58e764d1c38286af0d661ac4366933d00ba1994365873b268e17fc1628229069e06d2114c73b00ba09dc162840d0cca1b2c0af93470bfe1c14134831b0f961d442fd822914b509a639d805d04ee103436587051f2208a61148268858b1b2c02e815f0c9209a41a78f91134109de5c7856f044a29541a7827684d30174332873b268e17fc38286d104d108a633286490c962dd40e68b8307e22e820dad36514b5058602e86650e764d1c2ff87050da209a431f864d15163ce42a78a5881771cec382815f00ba19b40b080bb07de199436593470bfe1b44357834f1772085c11481b504d219045c34269a78621046864265869e0e5414992a48453206c40f88570f9e54fc69a40bb97422e0c28280bb0cfa19345ba81cd14b50586206816083b7143ca1541b58a0a4eca02ec73b268e3d0c114805d036a18940ed8c1f18ea3454808929483b7076c39d93471e8606d43128b6683b73d0c5c8873b268e08a40da86250a124a4c83f929a836b076c0af873b268e17fc7a18ba9044a1924994405d80ba076c0af873b268e17fc7a181b50c4a29741df8efd175106d61148f4317461cec9a38f430c52169c0ed81a300ba0efc0ed86cb1e862e4428482eb1942193454a405d869e08a439d87050d5a3d0c36681c7036a0994134954d285224bc2ac8c8b11320172134c73b113a078c9e24265836a09943da814084cb08a40af942904c906d639d9347069e3d0c0e3822902be18942de8269058a50a42ac81b4858b4e0c0a0426984d2156402e42698e764eb4a1491b480bb01748cf824f1f3d09962ac909884533d0c114864b04ca2dda114cbf903b61cec9a38f43045218945c28b9109ba27fca108b6684cb07bc2a784fc8453076c0af873b268e17fc1148225265108a67a18ba883b73d0c56541d783de1cec2c5872b2789072628486491941071e8a788ab072905de0eb8acc82c33d0c39d8d4d268d057e0b0817702be071c08289f7039203ac4fd41c982be05840e381050e7627dc26e8f43035e05dc38280ff268e07bca9781130392039431281a30a0a18d20e4c6d106f627cc26181cd13e208a44ec41c782ee03fc39d934716fa4d84074417782c23d0c5c2810502be27fa0b0cf430e761c1407f8acb0cca2b0c9a386d102c2189456485d7116105867a18acb15862af43369361158d057e1a8840303c64d7a075c50322b903a65c080e91fd22e0a074c6250cda2d7a072cac9020a27f2001c003165501f6074807d0c92058203ec0e90a0e01f40728c6081d301f43078b8e80fb4f8c30c807d0a0e) (q (ReplayFast.packedGroup 6 0x229a230d46529c50cbe027873d275a166c7668303065d117e1a98b1c88bb27bc0828aba88b71864288913d219d0f2628983c888af19343208a6885033d4c4fb41dd92760774140904488a316d41eb44498962114221bcbbb166d05964e8816488070d2c73792551a36300a0d1c1a315790fee5e4878e87e7013c9f143f1869a429a1f6c61f0dbe2ab20e3d1fb0d3e2a3a01ec1c700790fa63208a9687b34ed4a5d80ff0aa61f4c1a89337187e07ac242907511fd013e2a7804f039d0b860f58351269a066451882e087af1b3c97d43c98a2a2e02007c00f0af10eee00787408753003c402400d801e00321d3c4bd128d0e1693d85bd23350cf65638537167d0cee31382790c510cbe32b804f16b50cb619d92c085ff16ac4a342db9eba0f2430142c59fba1c6c7554291a81e0ae20aac15524a50a1663e8a23227a315a13ec2c517b909e628f805c84270e947c741e9869a29820eec93b1ede0a148c241c7838e094c12f920e838f3a849314183817e04820bfc17f069e1ceca0b81c70066075425f81830c3619d20c1c2571f4505fe9bf84bf070a50a4267929682cb3ddc7e285d31fbd026e16d8073129e4152046d2a10ba24a22036c34f07f501ae0f585510e7a3c840ee8dfc80d3024461f4067860a10da007c00f00ce05fca77406790fa01b4007860f139a01ac43e806d159a21f404d879500d2019c325808d11d2235204dc87f27ba003a046c0f9132d01b6320910d001d01ae46f864d10fa1efc716400f801e0bfc48e400f80d6003c46f406b91ee1b2c1f840658fa2535a007c183001e07a40468b81137201a403680671bca20d43ce8e21158d003e046806900da01ac03288611066238c007809b011a01b40358e5b1375003e04689510e720194430881310c61f6c007816505fe01a4035821312ee3a44703896113220d2c9884213811a0194430883311c6214c034806d0a5a1a4c320888c80cb0234036806b00ca18ec471406580da01ac41580650c76084c4e64065906a1f6c41589510e72003c0b282ff00d201ac42e897b1d2225a41a59311132e01944d341e9801e01b403581e91062216431d88d483d3023400788d100d201b429788ce8307003c45e808d00d201b40c18df70f2620ac29589328307023417f806900da019c47e89770a5620d43ce818283c31b1c40141839c4225c2046c08d030601b4035863b10c61f6c0f082ff05210786036806b0c76218c3ed80691d22245a0c1c2ff011a003c034806700d623544b4897b1d221f643cd88e9159902364a8800f02ca0d2c0c181e1011a07a44e385491096429a0f4c06d00d618ec43088131c0e249a046c1e90c820ea404688c683d323544cb8df71bba381a046c06d00d637dc3cc879d10b202320f0c18305fe25ec1d4896e83070bfc036806b030625ec320863b10b20fa447e418382fe25442a5800f02ca0d2c32c90a7001e01b403581831fc218ea0c1c8d5138e072c6fb879d108615aa0bfc06b0d1e1a544a5866123a1026e320897c801f003c4a840658d92486a007c2ff001e019400f891d00ca237c48b835b00d201ac19687d70f06019c29a408d8c7a1a4438740898dbe3c62032c1e900ce01b4032808d20d50196032806703d201ac046904080cb0194044809b011a07a4034806720350236044855880cb02240f4817f030602342648064811b054c0ec8f5e80cb07a40348067203605fc032833b10420f6a032d41302ae07a4044817f030603e42a987b900ca02bc44d8875189e08d41ec833080cb055c0f4808902fe0d4c366911f0f7201944d7932b011a012c22c406580ca055c6e2870d0306154c366911f00ce11e419783db067a48441dd86df0dda092c4ea41838f720194036806700d6548c81f901704de054c691933520d505fe0c1808983d20d4c032806900ce01ac2a6808902b61b5480b819b201e09c4137817f09ce0784087846126d105fe2a6835302b6066c22e81e08113022407c8453011203e40bf806900d627344b487ab159905fe036806b1c2502262a681e906a601a4033806b04f202248078c37202605fc13e429192aa244c47e418380da060c4c88cbd132d07a604881e884fb0d6c4ac427980d201ac4b789550c962a8c47e41e9924e0ea44a5418380da019c71b83a9101a20ac47140898112056c0bfc06900da019c0358e37101a51fc1d489691d2225ea044c06900da01ac4b789970c7632f443189910fb6056c7488958801f003c0448353074d026e82490c1277d0226036806700d61c3438585ef0112340c1eb8d0e811317bc518870b0e1a024404d808904fa02640618ed6813717bc036806b1c2e398470e400f8e7201b4033806b001e17bca568d031c2e52ac9f58e612a71003e17f884b0522026c2d185190aa21ce4530800f02fe162c0f4818303764f9409c41e98aa21ce428c858b069a168c0f481911d6e004c437813883d3250c034806700d6403c80b898304f2403480f85d30b9e4054217901c82ff298439c86cd00d2019c2bd818f02fe406a007ca61069a250c2a887390d9a01a4033806b1d82161c97e81e9031e05fc8079017001e260c80f900d0ba63a0c80a42918c2a026e04d88fd11b60fcc483409b8a3a026c1d3418781a629d204dc73900ce01ac1a688df0136256c4ab895d0a0a061c36f80d30e0225942ff83cb0521026e39c806700d6) (ReplayFast.packedGroup 6 0x1a9c35187250e321b34390906d1b761db409785fd065608141ed84b101b213549c989212271037e36780230022037c83681251aa6094c6ac40df8d9a1b3c011823100221c9438c872101be3484696831f02520e64129836b1a51037e0118059087202b46b58d610272156c69b84af017315ec33740ad8d9e226409480110e4a1c64366831f221e0e6203ec059081a1b3c3668cd519a233b41d084391132189c67185cb00fa32bc4378ce880fb1b3c44c823100221c9439084f50ab60fdc65587fb1b761db49b7832b2aa6060465940598346449402c86cf095a3a249b9402380463954039c04d00221b3c392872104623a246d383e7091a0caa011c0110d9e1b347148cc9004639a43168627085e172c72b807304a600ca039c0111c52034450192c31cd5008e008825f1c510046011801080374f8c16740118036004436786cd0b0233b200dc6cf0036004405c91250d9a068c775807d00e614842c080ac8173008c00886cf0d9a1604761401b80363a5c00d801103461b3c36684190c5a3b0a00dc01103461b34892801b1d4a105c7698521015b15cc76a407d8842107474640739d0e107c7694037806e00d46e54059873e01641b08cd480b3104420c8cd080470044892401b80221b3c36685808023006c0088073004601bc69c946c803701f400d823b020617fc3668ea7299e07fc02c80ad159e0b9c35586cd044a371c1308de106fa1ec495293b5177613ea056c6cd0d9e2eb402cc1632a29006e00d810300fa1b3c19d401b80b2006c72f405980b21c94081871900360e5c03e86cf0d4e1a8c36680df087236ac3f0813e803701f40b5810300b21c8c36786a70d461c64366801b0a364dac2c594a71b55006e081837d00fa1b3c35587250d9a006c056842f08623aec098838703de1924a81860f178a4a945fa84bf1bb502b603e801b2a7a09fc06080ad02060df42e58059081a1a9c35185fd0cba06c413280b909aa10e42368ce31d0e36cc74d8e05019e367c68b84a50bba3aca05cc40d0e4a1c6421e9359025a36bc66f8d3f017235a2132c6cd23b210d475d41b180fa17fc09886cd0d9e07bc1c382e70d162454434401b8362006c13286a70d46124a132c1b100361b3c36682651759006e081807d08621004612801a84cb1a9c35185fd0cba01f42ff82e70c92180434341b182d6119c03e85ff05ce1b3c35386a30d9a140409881b10bfa10f432e83bf0afa07be5448ba683631b340818401184a137c5ca416b820601f439186cf0d4e1a8c36680bf01860b4c16b833b280636ac1ae85611d7d053ea818b3e8207053c16986cd0d9e1c9439081030fbe22fa0b1c6cf03624f8a0a7c14f0602133461986cd063e39920a7c2d70d461a9ca72805900fa1b3c366862728060c7c79a4059829e533416a86ab0e4a1b3418f8e5100b20cfc09d8a78829f0e2c66481e307060e2c20687230d9e1aac39287190e42053c6e3897304622264132876d1a0e09fc1e0828b112a05bc6bf414f83de0e2c03e81311cc610e472f41318d9e1b341c38ae5044a2a2463b407d80fa04c40a780d707661b3c35386a30e4a1b343908d0b099222fc2fc8c92829f053c098807d02c60dfc17a816b099619e42f9416b82620dfc17a807d02d609242f984bd1da905ae098807d0d4e1a8c2fc84c282c701f436786a70d461b3464985f90be6058c25884bd02d6376c8738efe82d70974674416380fa1b343678c930be6053c098846f05ea19e20a7c4e3026304c409d86d30d9e4d8c3b394f082631b3c173860f02620d8c64441318da61b3c3078a8922b5029e0b58d9280fb103439187250e321c84354813100fa18647348ed3026a146c2148133025a36e46768e8d03a635c401b81a51a160dc46c5816b1daa364c25c8f65014d04c60a783710e461b3c35386a30d561c9438c86cd0e42361c1d9846f05ea058c06284cb026206840ef936b26c6146c2c593b9037e2fd409c85f501fe41b445f8e7902d20c1c9c7905717a50c1e2068db918e633b46ef80411b15058e36786cd08021382098c14f076611bc17a84cb064a1b3c3668c63271e132c23782f5018a361c35386a30d561c9433c85f50cc63a9c9ec8bd3060e540c82b848f01fe316c09886c30d9a1b3c6c3938f0e1e1f6c631872502c62b5c273844f0632193a192c0c50d4e1a8c33c85f51dba0c940e08ed4864b1b3435587251cf63a9c9ec8e1f09f60c946c981bb1da913ee3308bd689971b3c36684e088df1b3c35386a30d9a54f410082fd06fe00e464943b38d9e1b3405680b101be0bdc26582cf1ba9053e20686cf0d9a1c846be84e301be035c266846f21f20ecc2368db1077e37040a784fb04fe33b47028d1c89f71b34367814f1b0e4e3c631827f06263cf43098ba688df1c8c36786cd0e42127497487230e42127436686cf029e09fc761938f18c6139c66f8eaf1a2611bc189889489cf1b3c366930e89c735f4a7286cf0d4e1a8c36680c50072138664984c289bf1b3c3668387151235442f144db8a7a4f8a265c6cf2926309411844c98d9a0c7c36782311f22371a233c6a70d461ebc233437f8d9e1b341bf44c38d9a075464b8edc897f1b3c92844998cc2324200dc6cf0462006a1adc35b19510fc62a883f0890b45cc66387e683d31c340f4801e89071b2c9ab43f18e1a0fc20d1cabd1fce068a23bca390436))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c211407d8346186403e86c5238901f65668b870c32144c3728a0080d3152c006403b801e15440f5873d069e196402c8069125e02447af917b21b228c411a90c2803b4a2c12b8f98801b01f4006801d007502ae1e881a2801b00ec25b800c8153380c0d1407d96a201f456240a78c920276309805705e2274a03ecfe717322dfc1b8803b001a027452b80f916e2192c03e80f9208602f41d7835e813b00ec326809d0e7214740698b9b0c161d2204ec64d16fe01f65cb81fd171501ce30481a280772e7c307803b173e1864a64887f00e61b1481a874c80e72e7c006804181f24f8a01dcb9f0da653bc43d9307173e416c64040378a0611f2006c07d00e6270c5128ac50d9600dc04e803b18761d34387888d272a206410d930710a6040462c81050626123c7a984f906120efc1e38041078a1a7434c82171906068c00686210f76321c64b827b268a0b1c30b94e2807701f40398a25158a1b2c01b809d18b200ec08283131ea6320c23f83bf042e13dc55385ff2426325c49b407380e6147439c8ac50d9602740538fe710822e6443480d3271a2e6a053c2f1006f00dc5a8409da06a01f4039809d0e72029a04ec00f00e6027431f8e2b0c82192c61c409d806e2d4404e807d014f1904643409d813a19243208c80813b27e456280730a3a034c5cd8477167902561e581a280fb00dc09d40758c82071a039c9f9006e2b145a88b970d9623cc3f3847317390166007836e80af089448a403b9fce2c7a01bc037173e00ec02b805913d22c0c9f1804f08b62b1a02cd3e300ae00ec02786190da6349c320828480af186452b864d006e3d54777403b8c1e2e6201bc05d0a3a007613c81a3063a2e5c00e8b03161e4d2c58c8c7102ee2c6a00ecb97003a0174280803718d60e6c640403784f2068c5cb831d00ba140463880230cda2e6a011d15d172100763658b9704f2068c00e81c91891007613c81a300ba14042d4401b8886111487d83fd07cd00460728b82801f003c0088e39003a003c00d82531bf1007600886cf0d9a00743138c93049633b4723807300221b3c3928721040604b200ec01d0046003c2f38ec2803b003c66f800f1d2e008c007801d0bc23b0a00ec0370b96003c00e8011062a3b249618e84803b007412c8dd4806f003c0088e3880470044011800f1c71008e12f801a803b013477f401b99be003e00d8023001e004412f825d1b85006e0078011198a008c12d8cba801f00ec00784390159003e01d8023001e12bc262801b0262376a00dc0230035003e011800f003703346ec400f8036008c0078011003a004412c824f1bcd003e011803b001e006c03e8095020610d401b8057041650b202bc2df086a103400887250e420ac402c875700ae10343c380110e461b3c366872104b236740d9892909b60b3a02cc2df086a10343fa8059013a383c70883a11dce386c1fa8e15038212a403a88f5074e388a02cc40d1b9a372c1d08ee707ea37446ed84a900ea113402c8de0813b1fd4028840d002207dc12c8e331c5e0e843db83bb09ea03848878d58812b006c01d80230022025203ec01b0076008c008807d012b10bc04e407d8076025422080231bbe172c0078131098e14945928cf300f902562e580b88037008c65d8011198a02ac01d80231976004436787250d9a1c8404a84c71d4e0ac400d4095804632ec0988ce28077008c00886cf0d9a0422007c00f007633b421c91248077003c008803b014e10e404a40a78076449406f403b801e008c36786cd272e377a007c0a90b96008c00880a7007610340078dc31976377c6e68435006e372c1d080570eae1fd41fa84a91bc217841298dbc80af00445988dc2801f00ec20680a70152172c00880cd022633146768ccd19aa10d402b8cd10742093465f85e119e212a41fa87fd19d2004466280f3001e32dc2bd813081e712bc01187230e42069c0d681ab196e32bc65980dd266615ec079853b09aa087c776849e8227029c00881150076004408984350129044e05480a7007603340088441022609647174113806a10342e58011074209641278e291bce178472684a907ea1ffc3af87871b3a04bc6968c5b0af63902066c01119c6096471e403b814e008c36786cd0346044c01d862d1da500ee0d180110d9e04fc6628ccd19aa0b0402b840f19a20f7c23c848d08da336465384a50076033414382e9034e32dc5338ce8827f068c0088417022b096471941139976373420b8dd8814f008c05386cf0d9a10bc31641039bbe037e00880948153008c00880a901731b3c3668626806f00dc6688041197502b601180a7802202a2039c2591bbd008e039802280fb37cc774402380221b3c3928721027e008c008807d04ae0954662407d8022379c12f8cbe80b31c8c38c82e3038241ec1d3402380b2004439186cf0e4a1c64390807d085e33b472380230226074a011c05900fa008c008842f085a3b4c63980ff19da391c06884ad015a0454053813901723b52053c12927ce029c6dc40ad81c602b46b8407d802201f406f8e470206004436787250e4204fe1018ea7025b43cc1184113a0da040e1298e0081bf016436786cd0872189c06f86cf0462008c00887250e42040c08982031d4e43ca089c11302721a9c35186cd0bfa12c418f954503be15846828ecf1d52350a081c6cf113208c4a4980110e46) (ReplayFast.packedGroup 6 0xc648e34415881a000417e82d705b2518c209c65b04d616c47888f8107ea487a208c1bb0776056a207cc3f1ffe15440f58351033206ec000840f098e3adc0099264881f30fc7ff80d90e7a15440f5915506a20664269954509224f84130403f873a037c06b82a9007d103603985810b3a0cd21ffc60b0c262ea21fbc07307022ea2031c40d00c5068e21281a287eb104c0d143f3882e068a02fc05f0345018603081a287df10640d143e9883a068a1ecc41103450f5620f81a287a3103c0d143cb8842068a1e4c3ef03450f1e28481a2878b143c0d143bb8a46158a1dbc52309d100362a0800c876b150c00643b38a8a00321d8c53300190ebe2aa800c874f155c00643a18a7600321cfc5310019056e0ad800c8723139400641db8a9a003208dc549001902ee2a9845e80e301c405d40b58236076a01cc0bf016a00e2179c1b905e5099635c82648717140c3f1438789ba1b6c4208edb2642227c42c830504f709ec9eb93448707041463c43818c22068a1bfc43b082a068a1b8cac7167e2904a8140e981d2068a1b7c2e908090d8e1748b2286c3332c089435d8696112a00dc3ff00350cee21981a282b305640064041808213ea15fc041057d0cd60208bb0859f0104167432f8082202a18cc041192d0b060208ace857b010458642b380822a62135c0411765086602086611765074e0208661156d074632a83d50565073e510800c8353199424c41659d4e091c8a7907082af313450f414d97760cd209dcbbb149503ce17682f114ed01f61788a4c8083186402091ff145101066bc8041029a03cc32b807d042e1864320846281e7195c03e82170c321b4c56686e710fa4ed4231831b170e45a408280f9140101f690a807c808335e40a680410c3203cca64887d02761b142398acd174a1864a64887b260e44f4992414d8c32532443e86c51e7e210209dcb850c1a2e1a089c26b034503ce09d811301e61864a64887d276a0534514845723fe2bf41f4904a829b044c3698d790c321c341a493372741044e6bc83f3027503ce0798001027503ce6cd86192992220c3a880f305da193434640f381e635e407c86550aa21864a64887d0dc604ec39e835103d6074c4df8a69159a28ec1ec930481e705a46bc80f901e600348a888c5088e1864a64887d105a0c646b18f5a81e735e43858619299221f49da865502764cdc130834901e62cb44ec40f393c22b3457e8a0a81970d345df8ce4811f196424e808f092d02ee0a9815701220d4c32c83db06560862051c2c10019021e29f800c80d70804a4d8cb0808f186c0d1403b878e068a005c00106a21c34388870b0016078c035400b86a2011c0f18087012200ec00540878e2a1c4c38690c31462066a023c71506a2078c023871103c61c2c386800106a201ae1cc949b19c2002a023c2a3057a066a01dc70b102a4e12002c51900b9000625b8001000a00ec0238d7908f5011e002800100760f7c39e84b703d615442b2827f02d20dc42c0862d22ca3a3c0e881130f421d8c0239063019601fc0188fbc808f3a3c07982a91f7a46c412c924a800b000439e94ed0aa2195c0e780f9275a074c035832f010e526c26981c2800307ac2a8851b1fb2001425b80010c32184c5d640018a363f642a881eb000200162c881ce800300049b184b7008e4f8c0024047a7c62eb411288e6800b2eb434b8c4680031cf49b1851b1fb215449b581eb081a159413f835102d20dc402381d10f461e843fe94150176002444a8a650226073c0178005000200d405193d507ce00ac74493cd205e0aa465a40a3881a0dc41ae833b085e172c05191ab01e6417a051cee707ea028c0a691ad01e641820a6c3af2202148c29d8e89029a445205dc1690aca0dc402381d10f4250543d187fd0a363f642a8936b26c607ac206873d017625ac1ae81cf067610bc2e58fb31dce3ed41d78fc10a4614ec78b81a91e4d02ee20681eb0e7a154476593d5084e3f147e68ee70b9602ec0ea8164808f154439e81eb008e3cec9ea8f46808f1cf49b1840d03d6154413f835102d2002444a8113039e011c81180f3055244dc12c914c808f05a413f840d112a154402393d507ce40a474482a9227609648a9435d84fe45947de889514ca418c01a80f323610cf628281a2864b1f9c3f2882d260e434c294431f8d962232032c06512c50c6630c8924862b129c49f43098b660332183c6cb126d0b867a7843d0345003e00782e085eb003c9f442e9801e3faa163c00f1ba50b0600790928563003c1d8428b801e3232143c00f26d90a160078f5684cb003c93a4261801e4d3210fc00f19a5084600782108437003c88f41ff801e3fea0f7c00f2235077e0078f6283a7003c76f41c9801e34920d9c00f0be1016e007805a8363003c63d41ab801e3caa0c7c00f150105de00790cc82d7003c4974163801e063a0a5c00f0e9504fe007839081df003c0774131801e0e02096c00f23e904560078e2a8227003c9ba4109801e4eea081c00f0295040600783b481e7003c67d40e5801e0eda06fc00f0e59033600786c0817320dc256918a815b26ac19e407d9af24f8c03e80f90c32068c05683c91e7e3272056c00f02760d449f185530caa186476f934d03d645ec35b86ad0d6a1ae40068a63077e2f84a0080ad0bca23247ff809910d6235c96e93711eb64bb42fe40ad8a26)) (q (ReplayFast.packedGroup 6 0x7441f181d10e764b1c9fe8f61069e3de4121404f812a213a000c1e3000100fe36c86db1721002e35f83b28003013c1bc818b099e062c0e8837906a21cec1ce80011f36017c0308051009e0c0c829839705aa05a401f80a924f628340058e35251e555c8c38081074600cc94c8761059a129c3f783a908aa068494a84b90bd900fe0e8804f00020de41ef85bd02fe0282005c1d1282e05fca0f400183a202841a8873b073a002c1cb8001052e00fc0c48193026e06f48bc834527f900060e88379009e02841a8873b073a0e5c0ca80ff021a067c036829900024ef4634400183a20d4439d839d01420a640518379009e000426782f70abe002c1cb82d500ba02a40bf81a30de60b6435f821080db07441bc804f01420004267855f06a21cec1ce839706ae008c15b806d21420f7c0a181b9184a02a473e84bb096638d46c08bc0833f07441a8873b072e02840ca810d06f2013c00084cf0016067c15b806d21420f7c0ad8339015205fc16c8628833f0744050805d06a21cec1cb8195021a0b6c1bc804f0002133c0058ea7066e09c462886f3027e0a140544195833e065409b832d0ca102860e883e3003e07441a8873b0141068e0d1929485b70744009873b06a20e5c087910f026d013e0e8873b06a2013c1ce953d07c6086c9fe41a39a2a149c05440a383a21cec051402383a209e40e883e3158e0c74011805d0a020b6c63881a3082a00ec8ae8afa882b074416d83e3158e0c74638805d0a0210620d1c1d1063a0b6c1f18023099e011c94b8e5d00ba14041c2841515ea192c420880110d2068c12c93d2882b074418e82db18e20f8c01184cf24f64f2494291271cba0174280958f079220748398afa85b707441f1831d00460f7c16d84cf24f50b6e01182db15d50de613c81d0809f074439d800b02d5008e0e8827903a2008c20a804f06f2195475580d914350de62298a43008e19341768eb8809f0744011841500ba14040278b1303160de4563418b87c60742027c18b03a1008e0e8805d0a02105c20e804f158e008c0e8805d0a020de220ec1d1082a0174280841d1651105e0e8805d0a02105c584841da2ba0f8c563441783a2105c1f18ac7083a074402e850122b910763648a450c9a302220bc6c917224d5c51e441583a209e40e886c707c62b1c3248415082d10668ae8b08882f0cec58044158c9208e2209c89104622fac10183d3129910460e8824902061aec7bd43d987b2104c96843d988220f541ec8fbe88274b8c1fa8fd288233edc12b825d04be47dc8d794cf2489103e97a840d9fa20f5496742bf857e49fa1d0c1d325090e660ad8dfa872322cc428437d80ea32221afc1d10dbe187c7ee934f1b090c9e1248247017e0c9a19ac1d10cc6509c1628944865f3c547cc818d063313d45c842fd85fa0c647d383e925610c661e883f51f590bf69558fa507e64a9a179c0332466094c7cf42ef9f2a49c41f983e924da4f2493542d983a21b7c08083b7050d0b3e96390d50ba90b060e9928a803b00cc00e89cb2606074a15fcf9f07ea4a2215ec6051e910a361468ac68567102c170428d9fce289a13dc1d10e021b7c074426b878e1da2085c77d021509867ce927d07ea4a1a007d54b001d090605f93ae83a30b0413586cb03a218c46154123a216048a11cc3c50433025410c4017820a005a10fc1c10bd908661c0869a8417092454142018c3e188c0e18a8d06bd07ee9d5805b0416090440341eba1e6080c9bd41e7911204da05cc0b9099d074e94b83ef1f350746320826a839f1a74182869904f505be93583f524d9059e78290af07de42920acd053224605bc84b409980760262091c1230b1505161778d44824745541dd40d9a78e074206bc3c7217d02661e291b6812f073c0068391064501063328a2e802f1374278400f81ea0332002c00507c60afa002c0ff0e7a154461f81eb06a253b400081990082163406c82f3000a1c4ca5693eb27820264009809702ba0b540078238800b03fc02080010e7a07ac2a88351187e163406c8fd904c200fc248809720a2005400b80050dfe360c9e68952802f15440f5804101fe30fc7ec83510332146c39e855103d6163406c800104c2124404b8017002a414457b8efb1b06134c67f8ecd09620d5c5db865b04d608042e285ff0c62145a020c0ff187e010439e80d703ce02c405781eb0aa20d440fd8198808303fc0f5855106a206642078c3f0082074c28d857300020d440f585510e7a0514130803f06fa378c0ac848702450566000815929da24841a881eb0e7a09ac10c81670caa025ca318015279a087c159832f00764b4a10fcf4b2326094c8be4201881a104a0b3c5810c5a10520a2d4ad1cc221ac0b381450c6609aa0e9c40f0ae6410a0acc231008a195404b404181fe103c2b9904303d60d4407f8551033230fc207800103d61cf41a8839905fa06ec1008ed104c20b5c16982d905ce15cc0a1855126d6104429c83bb02b20e8410f86e104d60b3c31686550b7216ec146832f056600ec969941b03a6191c02042b3857a0874159428da38209aca0d81d3051a0102167c26b0bee501c67c93c70fe216041678d5b244d087e00082fd05ae0b4c10082c7043e03342fe83110c560cd418c820719ae17140398415859e471a10fc00105fa098416b94ed06a2103420a8639266e087c268862d059e) (q (ReplayFast.packedGroup 6 0x9f2010c1d1088a110c1d5804b022236a401089b5068e1c7c753829b0b2e24446bb404383a20004041800515820f1408b81c3026615942ff86f50c4618940c48b21034e012c02182e101420f3405a8abe834f000459081111b5203bc18785932abe088c32490ee83130744041800515820f1431286230df6159410d8ac915960dec55f40a383a2045c00281330106159495a8fab03424ae437d80a3078a0fcc1f4805f255e4aa4087821b0f09028e0e881890c4a01241188e89046a524c0514117800a020c0998079256a4adc0e181a12572045c0c48ad4822f074437d86f5041203bc08b81d101de012408880cd03460b8417481d6834716f4158932d046106867d583cb04be095c0c4923b299e47ba0cfd1450c3a3d020c4c1891f5506560c595752411062e128956e831307448d28259049e097491d91ef2572188c455408381062b1a0acc1d1000a3f4c37f8fce8107074400080832086017c364851d0e7205640698abb23e22b220acc08300022aec73a8aca81070744821805f0d92147439c80790106165c56593571466016455f8acd0db219ac3228ca281070744364851d0e722b340418acb0dbe034c5568ac90bfe0254321408380e6170203cc001234e2aea02fc08113c9015604a86491d3100160e8800100aa017c3118005233601e4041929880f300148cd807902b1058e311824682b3074402a805f0c4a188c0ac81a9253105660e8800100aa017c31180052336020e725922f049a37c4019405fa52e00148cd825d1f3500160e88055000a188c94b8f9b04be095c91794cf0065001600293e703a2015402f92970c4a43ac744851f25264a5468f928509ea0754445929880bf074400080550bfe217c448803304aa48bca728d7d031100160e880550902017c94b8005112200cc0418255245d020e0e8800100aa120428f805f000a224401987070d664a5c17d8e4b0526539494c834529ce173c785926e800b074402a805f252e12048cd825b04a20014917405f83a2017c8cd80550c4a12040ea9299035201e6112941a80bf074402a862529263a2444c823100be0c8c01681f3040a080c90c800104fe01548918f9b261648bca7282a329ce414c93780c90062225c6ba806280bf074402a851f2526448c026804500923e6c93d905302b2425c0648ec4801b00341d984b5128d0156000818b0066015403c8195018602c47cd819f250a283425d928f25320b342d5926f02c64c2c030805f04ae48bc6eb929719360be43b08cc320a638d4041419f80f23e6c10b83eb03a60fd405483851a0106560c58079032a0d7c2049285015216f40e9419580f2340474493730151058e0b181ad034e43ac09591568317074403c816304061474a1380bf018606262b0929480f301e401981d103120b140c588ab245d062e0c5919a8313466c0c4922f031709647cd4189a3363e6c12e8079252e00cc31485e705a605fe19a80a882c707440b18bb525263e6c1f992850bce00cc1f4927b198601e20b1d29302fe058c7cd417fa50a4a4c1f98f9a82c70fa49e4927a82af12540b140eb8056028e4e48271263502865648ff3159502060358ac100022d345c086cb11e61f9c2398b8680db0bc4135406b9582074400086cb169a2df47f38b8307da2e1473a8b3900d64d5c529406b83a21ce432b8059022a2e1c5b6860702350176023864b1dc1010632486131fd900060e8831d0001008e3249116800b22ac019400183a20f8c0008041171900060e8800107c6008c02e8501000a2e0403a8ba4808300140008b7d03a2008c02e850100ea2e4a002c1d1000201742808005274e4d6a002c1d1000a0174280915d170900060e88001000a01ac1f189fb00ba14040368b910fc60e6c020406d83a201ac036800107c627ec07589f680db00044fa406b83a209e402383e3000a008c365805d0a0204145c091c522ba3192003c0950b5900160e8908500da01ac002919b03a24a5463890851a023a2468480a8800b0744842806d00d6085c00281d1282e31c4842800100ba14041e7889d1fde01e405485e7006500160e88023044a01b46388001000a020405081051702001c5e140a183a20004011822518e2001404090850d96289c515833a80db0744638800100461b2c02e85010e760d2403682250142001404080a3020a289c51588468147074402e850117020e6c63040a1804601b411280a103a2008c1128c71014502860e88c71014220ec9da881703a2008c02e8501062e401c5c140a183a20174280856680db0744050806d00460174280831b193e1f32050c1d118e20284051c3e317410286036802322be0744036802300ba14041c883e3170101b60e894170bfe31c4842800100460174280800500da2e040828a27143a192404a82152b1d01b60e88c710002008c0368fe70103055c011406d83a20d24a0b85ff18e2000402e85010e7611f41ab839505ce21c4324801080d701ac3d481d100ba01b42c180dd14ce135c26784ad1176122415f406b83a20174036858301ba01ac6388a6709ae3de406184ad010251844e58237057d02060e8805d0b06037426b80c318e2082a035c1d100ba01b42c1823101023de454181d100da037402e858309ae12ac0618f7900023d84a13806b066a0e4c00a877a8103074402e806d0462160c06e84d70c523de4061926680db) (ReplayFast.packedGroup 6 0x5a4a0c41118002475c17d827f019e35f4a728009021200d403187570eb21ecc3b18117239604440fb8fb10642538c99c82c92415045e13f829705320a5481b80df00fe05a40b6911d1e0e0ec2088d1ef0d7e09fc8e5931b03ee225c88e8539240d01460e886230c4a001437a800900a222ac8368f750296453c124918d21c23b8c92f82bb006a458403187571bae495c1dc925a821345d4455918c81c7011407181d1049e18942ff8ac90c921a3443488492bb22b32076c00105f608c48c640e3849e0114064c9950bfe50440e885ff0d16188c0a4404584a600bc02280c90096038c0138c8b03a200ac1df8009000a097c12c91bf22ea1bd437d86250c4604247ba83e7265a47040d4828f1569038e0e8804504be09648df816322e90346122840a81930744022851f088a0b843118259045245d2022c045005d02d605a81d0808b074400282e70012097c022809f241202d637a86fb2ba618940d5820703464c0204fc1d1040641b4a4686570b6e224436f83d701de0d4c1ac83d2808b0744002804501c61112022c1d1000a1bfc312862305c241b47448d1f04d100be0e8800501da02d437f86250c46045c01790a9008a08d474182c2808b3c1408b82030232420a017c0c92122045c782802f04063f2a017c1d101da02d431281171e0a032484880d1088e044413f8235280a00bc022909f013e3c0443c8765290a018a08cd0b501933c1408b81110546027c07692210192018c00081d101da02d431281171d12188c72590b128d2420c0888293211607e4151809f1afa09fc3ab87590f661d8c3388879263242a208bd079022e046484841498c4a06a208cc1d1000203b405a86230c4a00347258225035242c208bd07904b23c12088c00103a203b405a862505f642441189079021700041788220816b00040e890af0216424405a90ad01da53946be85610b460ffa085c25f1e0903b60e880ed215e0f3c08590a507e63c12085c10b2792074407690af0bce420c30f810b1e0a0eac8ea95c28217074407690af079e427c1f48f0481db042c08880ed212200046be8cf8822317fc0b340ed81da042e84f83d51e0903b68ac8681216102d600081d1016a167436f90af05f635f486480391e0a095c3319082816b074400080b5000a35f487d80e38dee1bf452840b5800242bc782816707aa427c6be8cce812f0744000818680cb052403240418082025c5c0409d800202745a640a18102285204bc1d12086020a020c00d1fce025c00686cb17063284325864d0082020a04bc0430019024e0408a16808700040e88083125614045a686cb05e23f9c5c180430fce227c1ba835716723df41a68b850b3a034c30f871b2bae18bc7e182dd075609cc1028bdc810702044fa40439082331c325864d170601065b680f914a500360008abb03a223e40418ac100862b0c3f184dd0ace197441d883d102e20942768dc907d600341e4809515963f24564400d801a2b0404181d1077e001428f837f0df6189402040438a062b0a020c0790aca2b2402083cd13c6086c55f400d83a2020c0068021213a010c56a80930c4a188c05a803709d62c4c7f98b908127068495c404383a2001495a86ff0a3e011c95c400d8042020c1ab800d0086017c01b93e7000224141b385ab037a25040028129037a04844f39179002640641a2809280870004002800d025208f416f85ab037a20841b38021010615941a68043033202840ed40438aca03b2006c0830042003402180970002050c1ab836702b61cdc5804097800206e49ed814306ae159401b83670b560db4190815b05760b7c10f8325215a441c90392251576046460681f908c21e02021c3570106017c01b8ac2801b0d5c041800d00be00dc1ab80a313ce072c1bb87eb107e15aa006c00102d20d5c01080830aca0d9c2d58321001a087c85691072262038c4ef941d08fa140c085878c801b00041b3834d0aca076c6a08a6d0d7e0032010c0010106159401083670086044408b810f004a076c0988097003d04c600082fe822f00040218021000a0d9c190812f024a0d5c07f808300be4d5409881c1022d04c6000836d10420b7c4f38b4f0396067a088c001008600840028367064216ac097812506ae03fc04185650222017c9aa821f022f0004883916d2262277c0e58b4e8223000401085ab120a045c75381111281045e0e88001004200141b3834d02d2020c02183210b56520409781250aca4de435f86b302ee04441b685ed05760b8c88390b92262481c91292f701ce07e433084a28223000401081c129ca09a2021c001004216ac4828367010615941998339037224f441082df008603b60ad80a18bda09a2021c1d10002008400280ed06ce0ce402185ab290204cc041805f19160f1417084450dea188c0984043800200840028367064204bc099812506ae03fc041847d008644147e7916b034a044489780ed0372056c3b6882101410446aa980e702a102d600091cd1699028e0008b4e808750ac5604021800203fc0418005026604bc08b80a315820084a158043157502868dd825924b1010e000916b0aca0dcc0e5925913c60d340ad81db0686066c44d829729ed00860e880051582020c1e2811702660084312804300022aec2428ac88087020c0028ac1078a04cc08b8043004300042b284450886012c1d58021004a)))) (q (q (ReplayFast.packedGroup 6 0x9ec0af8aa1006900c600480050e3609ec04f815f034a17fc39481c3077e0b8402980310081027e32a862880a7092c124914f13660cfc061836e806300ec04a80491f9e3d641e2821d1742195c543402180120014017803105c2008c01080d304f606940e18053021a043c04f863706c60dbc2e382c90b9209a204fc2e102ca027a05acf1b07d2441204fc4091a2a0b241344053913a101a010c031001200840b68053259a4aa411383c5052d014e0b6804b256a0fa47d5404b844e025412a404987d2106c15b4021805e001400481c3004609ec0d2803105c218a42ec80ef0bce008444e8d6d0eda00d40e68041008b025401d8b74804b00940c440359f6e0bac8fb4025812a00ec0bb4021805e070c0778023021e04b41a6802501be06140f487670646040418291fb004100c60028009005e008c13d81a5038600c47f783df128a4f3c0e48311025a2272018c02301a600bc02583bf001200140e1827b034a16cc1eb93c90062037c0db81db027e0c140208c3d103e1f3c01a83c5183100d618b8ac680630d340208031067a0f145c6403182da4b7c1a392b480470024017800500a606b40238fd325e20fcc1f492e325a20eac7f7804b01d20b549934009804600d40178009013e3dc43868321006200140228f8d049a3d640248dbb1d122264a498231016a1db419181f3040a3edc0b481811efe219c779409f806a00bc004809f00120b2409293391faa0b9c01780310352008411280c8813f3dc4018818b1eb22264067876c804700d40178009006200147b881d302da3eac12a8023059a062c7ac8899013e1db2166c16d1f56070c00281a5024a0b2499c82511faa174c7df82e90815008e0b68fab19ba01142ff81250046094215bc005237e039c8dd4035805e00240188035115604940d082d320da3a9c11b871b0e3e042416682b680030004167401d800200721a8c00114e50af600082bc8403000440341e78002079a0e8c0010402074203ec00100f903ce00080f2869f00044ed40ad800202b21a4c00129690d1e00092ca86770fc40e841e983d2074219cc00108050cde000845c8427084c0e84333800229ba196c001292905560aa81d081a7034c0e843258b2e074218ec00108b10c3e00090d486072ab40e8430189fa074217fc4a103a10bee00083f885f30e940e842f780021682171c001104103ee07d81d085b7000481842d9a88a074216aca1b03a10b3600087de854b000415242c9800235f2162c00129c90b0e7d481d0857f2a6c0e842bb800250e2159c00126050ac67ee81d0855f000453542a980022f3a14dc00127550a6600085aa852f00044d54295800222b2149c00121bd0a16000925484f300047374271a086074205ec0bd03a109ae00091b884b718bc0e840b3800202ca12ac0011e9109460008f0a848b00045f9422180020882121c0011c9508f675581d0804b0004012423b8002241211bca5103a1089e0008b388447000456d421f9f86074210ad0a703a1084665281d0841b00047b5420b800208f2104c0012999081e61481d083f73a8c0e841f9a90207420fbc70903a107c65da81d083c7000444441d780020d520e9c51f03a1070628e81d0837b4d1c0e841b98e0207420d6c6fb03a1069e39c81d0834b1bd40e841a38de607420d0c6df03a1067e00089ee833700045ac419580022d2a0c9c001123d06260008b4c830f00045f1417780022f920b6c00106cd059e00081f082c70004180415180020d920a5c00115b9052630f81d0824b188c0e8411980022d5a08bc001149904460008aba821700045aa410980020bea078c62503a1039e37f81d081cb1c0c0e840e38e0e0742070c70503a103460008a34811300045a9407f8df20742029c6fd03a101460008b32806b0744018906d1eb23e3412d8fd30c46042c7f181d100020014311824b055e091c0158f7f1f1a04bc6b68125208642dc0b4828903023dd40b2836704923c6c7968fd51f5602fc061805308ca039c6af8561205900c60e8862500620144101948d0cae070c7e9857f299e00d2028c00103a23f4c7ac825b1f1a0b4c17d87df184615dc906403183a2189401881951eb100c60e880310c4a033c022cfd31ee209547c6403183a20014312889d0eda070c7e98f710a3e095422284431f1a16dc03f86f101dd002600081d1005e00240188051008a0344067940f1afa1db428f8445088643ec2db80e50111033e0028133019d03460ca917504ae46fa067c005013f07440008d7d21f6110c22283ab00fe1bc40259495021a13449ae80390cf101fe0e880011afa224a031c00115a501160288031008a497412b91d680a300c4022802f00a20744000800911562ef436f8027041a294428f871b0e3e0bec0fd844480a3002492e805103a2000436f925d00320014528871b0e3e1bf4222844300960eac2f580ef005a080c10681fb15223e448c640518476224412e8108806b027c4a680d1087d00c6022802f01c6074400086230c4a001437d86f50dfe0024092812f00a2475c90290d7228a35f417d80cf006206ac084803500c61d5c3ac82270ec601fc01480e1110213d420591fc80ff074406780050df6002403f8d6d0322064c15480de80ff074413f8623000a1bfc81b807f02d2227464582b2806300048eb82fb04fe033c0788111054640dc018876d00c6) (q (ReplayFast.packedGroup 6 0x79c12c9234817301bc05c838101c102e6005850101260044036408d834201bc005850101ca17fc092808d01720384049806d93fa0df45c7806d02150386324809d044a036e04a9366817304940058501158e017c04d809509e620641f240b1812a19243e4408d83420394092808c813727ac0a5806d1625023607f806f000a01ee187813680df0704005402da50249e41f78f96803705bc7ca400b803600b40fb80f1000a114c00584c707ba17fc03d94a4805b006c016800b00de17fc0788231011a3dd4156807b805a01ec005866501e6389c75c864d155d0236005801b00de03c4118802d150501be00d807b000a06f4071871f0d66026c1f5806f0066023425781310bd204cc9f981bf03090236016807b00160234079923280df01bc0aa809b09ea01ec1248327048243b204dc0e30d6606f438f871b00f6002c04d80f301620924123914f045239241208a9125660af494540b1805a272a04dc02d00f6026a037c02d00f6002c5c88333246a01bc04dd22d0452272a037c02d00f617442e680331be248da00dc02d003602e2016c00b0211006e00d800b021201ec016806f01360f24079409b80160cca037c187246100b6002807b20224a2200dc0050af615c4180400b80de03ac005801b01820b240908a83139603c444c401b8036002c037807b013600b41628243024200a420580b10066306c1198250816301ec00580eb005a0b1409080290816004c0138f350412090c04d801b00de0a94150823502be03c40b4402d8136006c00580eb00de01ec541802d1396102c07880b11132060c33d40b180660aac0c082508137006c00593e70f5203ac037834b06821afc35980f501c604840a080f1058a06ac541401b80164f9c14c823b22f205b404d8344801703ac03d806f00160a64679806300663664016840b03020cbc5c8825321b9002e09f80eb00f6002c00d840b016207dc217813d04e22272058c00b00f6006c66d8e8301d602c416285611e6a078c523945121f64a8c07880b78cc20632058c00b00f6006c20580eb00de00b64e58a8301e23a2200dc00b01d602dc05880c1059212b425c83fd01b6059c79a813d02f60434087802d06460eb407d810f01d6006c075807b1d0610ac4d78e6d0259036e25c84ad0592069c0fb821106d216242c380f10e4e154409e8e6d0521002e037803300f6036c005929b03160cba005c0e9018202c406d806f00f603ac0c284af096a110c17080f101c20e340b3839902b6076c005416782ce3cd2070c34b0f52069c02c80e10d664c6c1a08197035e08520cbc06f036d03a606d806f00f603ac0c2834b263a1ea40cb81a703ee016407080f10d664c6c1a0826f034a23d406282e101d20eec1cf8215036f0a7c54140e981d206be3da9068834b069c07086b317ea0bca0cbc0db00de01ec0198155065e0ef40c5c2532465036e037807b01d6061401982c50592036c4a4931b0d6603840d381550ac20cbc071824f01e2467c151818a81b70b1406d8f3483170b24162894926361acc18680e105b635bc11a418580660614128829d01e23fa412a4185a1d23834936831924e105a614e825124e5057e12083bb034e0b6408d8f38827f01ec0ea412d9c6a05b4149926e81d701ec0758005202204b403781690c52069c2de813f058a0bec171805905de089c14a833d15bd04fe03d8005202204b407586290b7a01bc54140eb83ee05a203dc1a103e2049407081a702be062a037c1971d4e069403781a10586038413b937a80df065c0d2806f048e453c44882291be20c9c00a80eb00f604fc0c292290cca09420c2d277030a43c20d2c2c5059239fa0cbcea70b1e068416180e10e361c7c45f81ea831b2b347f381a8825b04b4130418b834207c409280e1034e02e20c3c3f31f05061627a8294830300cc0cb818d0ba655a20bbc2f1030d02e605c8169800a055480880c91722075460a865f251a0fcc7d140b98342038438e871b02d202e40024169858605540968d01000a4b1c2f4816900f73e6403d922c82d30fcc7cf415582aa068416181f101c2049438d871d02d2001405c82611b3211ac8ce416982aa07c4092815f856600120aad29b02664a7c9498c330482058c8848527089a2a14111413f9b3222448ce4133848237fa096c12d1f320fa493c412d87a20fcc7cb41138312020473a8a1882033eac95783f32569032619e83c7170101263658a8b1082227c0d78730806b00d402480c9042503a60d39002819f1b24365805e81930fd40aa405395520dc2024c3d107d23e2201acf8724860fcc923403181022862010c1a71aca0082017c4cf034e044c0d081b880432c8c2c34009800a00bc004812f026600840d3900104e2162444e91b5004734241704021805e00140998009004609ec0248031004216e401a865907bd00d6520835101d90086002802f02660082018c005005e04cc010802f000a04cc00482e1004609ec01885e700a63edc8fb803504a60a94922405380922e040048005005e04cc011827b0062052404a8ba0809301040048005005e04cc011827b0bfe0f147e7805305c24b3401080310bce5664152804880a7031c8dd8259049e49649028bbd115605244a24031800a00bc00481c30e521c6c13d81a5013e014c0af85ff019200c40248ac715aa3f3a029c9b300a60a2c17040c98e36) (ReplayFast.packedGroup 6 0x6244398a06801b06840dc81a7001a007414282790cf2008c0d081b9034e00340088027003a09e414281e30e3e1c6c14d87110cf209942fa85f70672169406a80dd057222640d8844503bd00ce5638f530519009e0d081b9034e007413c8285001a19e401380238342008a013c027003a05b40d081b9034e078c006801115d1009e0d081b9034e007413c8285001a068433c80330047308c2ce8918803b000400681a103721c7c38d829b025e04a438e801d05ce0b24031820905a200e416b86bd0b3a4c6c011814302fa0c7410b8027006709547f38078804f4c6c22980271ae62b3499793130295009e0d081b9034e009c3a380331fce2f1a019c47d006e010a013cac7052e1d1c59f4023833a022c07e401d834206e438f800d0e36069c00e817d00660044753836b152208f41a19427042e030c3378027052e008c91f86832579009e013923f257a097c7d74027804e4be47eb825f24c100ce000812f001a06840dc871f0e360a6c094801d02fa022c07e809103b2069c2fa85f90976158462e82688047053c563401d834206e438f800d0e360ad475380a50b3a06840dc871f001a1c6c15a8ea705720cac0ec829b034e08d4026801d06fe11042fb81b51825007600081a103721c7c38d800d05720cac11a804d034e0ad4753871d025e098c10b819d1bc60074222840118ba01c401180ac804f089c28182948047008c013822715d1009e281803c80470a54574401d800206840dc871f0e36003415c832b046a013474482b51d4e1c74094812f2402029435d819d0286069c1988685003a43e4684808700462e040bb803b081a4b62011d59901ae0f145be400d834206e40d381c5001a2e041a886c9011229643268c26801b00040d081b9025e00cc00680230e36009a019c1a70e3e1c7490180b2805b0bc40c44027888a0efc0848041005a0ccc013402d8a0601ba013d25d1f1a095c12e91d708264632011c00d034206e40d381c5004609e498688c508a6007c0164023801a06840dc81a70e3e1c7438d81c5004610047758c5d18be25342608453004e3a9c87b802d80a60a3c9d24027834206e438d80231dd62534118810912a5008e03681a103721c449dc8410801b06840dc81a70e22003480281b5096212b420885f6801b06840dc81a7038a042400e800d00821b2c1a883c525e215b441d86831081007692c925d07963e32002c1250bbe1124002401b83820d82009c013003600cc19e8ac280372b24009c013003600ec08286c9034e011c5ba854f05e23b8423f80650c7e296c08a8b40803704140d387c90b5e192c5ba8b410c9a016452d4013820a02c2005c05f1fce024a003c1c1034e008c2c3400580020b8407383d88003001c00581d30002001403f801b0c5201ec00e82830025007600581d3000a006c314807b0346001c15d800103824b1caa5812101ea03342da8a828037001c00581d3000a01fc00081c100390016000800b0382074c013801b0bee3fd4002401b800e002c09381a1004e039438e93e702561c7c0cc87110002074c1af81c1011a023c43781210182006a013c00b000e07040e9802702424b1c00240278f52002c00081d306be070400380f501ee4f3c44c828700260acc54140138016074c0544001800e000416f820a8003002c0e081d3000e026c0d080010bb6179c3d480132a9602fc963817e8027040c06680bf04e9000604d81a10016001c09581270382074c9f380e50e3a1c7c0cc801310de048400080c10742006e6e0840e8027001c005809b0342039438f871103a6009c009802901ea03dc4cc81b3019a16749e7802d0096006a04dc327000d023e01480f501ee4f3c6848287081d0236003800b024e33fc014800080ff101c20480290182048203dc00b0576070400382c505920acc090954b081203d41d080a903460c22039c105010101be9d3958e809f125c0c7808e8067192410c40118e3e1c6c75381eb05a6533c100400780de026c0038033009e01cc00282b3036a509c19a802b19fe0bc40088f8280e70d7c002800b099e0acc3d48a830462272c03f816a80db4ee42fb405585da01f2027c1890066001c037809b00aa011c00282b3036a013a02ac149001601fc05184dd000a133c96381b504360544005807f0a021ea40b582310442465402a8254809f3e844e5923504b2198c8d040338016074c0378033099e0012019c00700de002c019821b02ca01fc628801d13960c2c16484048067001c2a9806f0f52002c0b68033049622ac1248891048e0f6c05780c3245200ac26b840504a20914054807303ba1254160807f02ae037c0c881368067154c3d4800b006605ac04880f90cb201fc628801d1d122c52019c03302da002c2808109055626244e58a83048a18a404f93c70b7a314c1768213002348b41fa922a800f01bc003809b008e013c03680110576001415984cf0caa01ec0da824880f7002c4e58a8303461142036c1a1056216740a4871b0e220f5c84d404f81fe0046002806f013601ea003c06f011a026c008800b0a02020c1fb80071596013c5644007800e01b205cc1cb0705004604d808d01fe02e4314808300220fdc04a92811a023142070cacb020a27fa05cc06f049209e409b409b83a6002a046c00b03a6002c037808d00fe02e4563805f013602541c092811f424f3c6808c8b2342))) (q (ReplayFast.packedGroup 6 0x23e400c8acd283600aa00cc033002a2b0403c86c9003200d201bc59d01a61c6c38f810705ba53fc19f401986ae0064023860b03a615fc56580d30b3a231438d871f05ba003ca7f8272806700cc3098ac88067114c01a4023802a195c10f825b05360eac011800e804b0c0c35680bc801f08b432b821f04b60eac1f08f6903a6003a011c8c505a9005600a8613004a005401980230c1652fc3f2803f260e4d145d74023802a00dc02381d3064a008c564403783420054aeb871b046e011a019c033006e0052015c6412785009600a8025005600de30581188057009401580338216068418181892bae0bfc38d83bf011208dc1e2806f014500ae3098014804b00543098015004a1b2c023860b03a600ac11b83250d661abc1ff8251219222bc2e18a5d15161ca410e8144805700543058047004a1b2c38d871f00460ffc1288b85115e170c5d78b91188a164c1c34023834e1c6caeb801d17422e0c1c58022804b011c309860b03a62b2456595d70e360c9200ac0150222005400fcac10d920bc40194015809200dc00f83030342005412a825100ae3c4a00ac04906ae00dc00f83030d6606840e081a700560aa402c955f263605841378025002a254c3a28162802b07040dd8015075e12bc25c8f070f6a0dfa00ac303034207040d380c5077607b408d907b147e0052012c271040e0e640a98024805700dc022401592a6091c00a802b07ce0d82024c037003e0c0c0d080492352089402791f3049a4904121804a809f37c4025c1a9257d012618181a100c64fb47a84037803e069c0e082bf03f6195431f83030d5e43243658ee103120efc31f831306061b440d08049077e18fc0e0832908e9007e00f8037008b04247c88055232100de00f801d041e00dc9c4886d05ce0a24022401f841e00dc00f80f922d201164228751008a012c0ba8b788097198449b40458336402c0ca401f841e007c022819b00aa00b2022c16d0212083c178802d1616490201bc037019e0224178802d174900de01b808280733f9c0854037806e033c01c89f7242e07f201cc1050072028c281804380ea066a01cc0b905e200b45c94037819e00d68e28acc80672b34016c66102e1003e2ce80d30e22068407780030272047c00740278c1639149ab4025895e0eea011cfe7171d0076330838f1755004e0d38058801b140c5c1400b809a3692000c1f90001001e0d68000800b039c00040038002000c009800d024a052407385cb07be001417085e7000e47dc00e924502124cec168827f21f24b4c90e800b25910076003800d024a004c0a4800307be094c7db400b8c660fea003c001000e00340a4812500060094073801307be0b8400285ff001249640ac92f326760cb4164892d00c2488c95a90f902524bac18a80b4800f004c00484eb0081000e00981c30002008c0138013001a04940d680e70342002c2a78587000605b403c810105d23422001c001001a0524011802700160074073854f002606b42c381250bfe06840b6802d0cb2013c25a82f50006001c08083bf04d616fc12a402d8002052400e8125035a039c2ff8f91005a025c076402d812a05343e5884d054d0076049805f044a0072005c023004e004c0068149038a078c1428279005a002c00081250292039c0d08033078a00d417085e72b3100d64a294272b3100ce32c8ac7167e0a3463f810502e61f34034879b009e05e417a80771b6234044a29180804f004c0068125029207142298027001600cc01a8ac7020a02c45d04035878a0024a11893480670a3451583c5126900b600681e3002600b401980010292039c01a8a41044229fc1789258806b00040928149035a039c2ff80ed01b6025a019c08113b900b60068013038a0524229800b000204940a481ad01ce193442087e729be088407680330472025a013c001001a004c0a481ad00b23e4401382ed01d9009e4ec806b08a60a3c2ff8ee11ea60342011c001001a06b40b58001002600340928149035a0714138845304360a3c020884100a60f141e14013801a049400984cf03ca008a012c2f10049008e000800d0292039c09280dd002608ac1ef8a670ece009c0228022804f017c04e809280474b547dd83f32589004e00080dd001a04940d681a1002612b4890802303fe000e0b68003058d008e011800d02920a3a011c001001a50ec092814901ce17fc0e28023005a08c4013918f07d23d32016c001001a05240118231024a50ec00984ad0bfe07140138cf92311009e13382208047004c0168001001a04940d680e7012e02545338eeb006e0cca009c001001a0494533814901ce17fc0e28129004e031c009943b051e008c872802d05e20cf411091c28047028c1998266802700040138489001a06b409280230916037c0a4894501ce4f3c06e8147077e04a42298a670bfe06840e2835303fe0c3c0c783c106220ed40b683b7019a164c01a84d90142028c0098a2b06b6282201ac26b00f2089c42a8254804f0004097800d024a299c0a481ad01ce009c187854f006a07fc0b682fd009609ac03c8227020a428a01ac001001a049453381ad01ce17fca1d8035012e00b41998095006f0cf496a40278002003409280dd14ce05240d680e703ca135c10d829905fa0bdc02580c925a9008e000812501ce28140e8896b07a226f2006c001026a003200ec08100be) (q (ReplayFast.packedGroup 6 0x432a854f0012042406c802100260cec128816d0021004e0048003001605240008031002a038423f8a5c8023002c002923d24720fcc7c24009800e0054001800b0292000400980f904a252fc3f3802913fd001e001800b02920014000800904a205b400b8011000d005e001800b0292000400b40098006002c0a480010012005e0648b908013000c005814900020024008c2f102310026001800b000a0054000800905664b1c2f492608013002c0a4800500824964004810905920b14082865700364bbc2f681db13fd001e91e82b32569000e0038019002e002c2ff80030022005400f86cb00ba008c00a86cb001617fc52d801d26c9008e00f82f101fe005436593a3005a3102003c019001617fc0088015003e1b2c178805d08fe008c365802d1882001c05d8bd080471b2c0168ab0800f001c0f7401b800e0452008c01113fa0044049801b067a2e3a00dc011012600540829389038d004600a80a7003d00060008011003d00060038023003603e4006802526a6000424d4025801a0044011801b01f206540c4864b0aa2076c04c80888037006400d80110215006e00a801b00220624006802503120414021401b833e004600a80230056009c365801101f2006c2ff800d05e200b402e8b788023006c2ff82f100222802015c0150046009c006800b0bfe1b2c17880290fce21a447980ab0056004632080108057001c5bc8ba508ee01645a24029800e020408286cb276a205c23983172976365434f803b09de2de41e28b4500b22e92013c00b0bfe00543329389060d008e00a84830045009619e80a2804701f400a800b0bfe1b2c015401f8032042a003c007001500667f38014802f18a40054015801617fc00f81108023197c436400f824a002a006c0f10035002e006800b00360064007864100223f9c5d440118d96182c49b8038801f006c00c8fe717550036005801b016d002e0078015003608c400c82170016018c238931b060a4e24a45400b803600640068fe705e2007400587c31ced003600d80390031002e1ab801b003a068400a8231001e005c00c802303a608dc38d8011001a0094005835d2635009692591d304ae3e1a006c0030b9626dc01e80250c262e840068b8e804b476c16592631f260474345875710d21e9c9da81f5047d008e7448d01008e492c934802324c60fa47c9402385f226941fa92528037003c3868017003200540128023278e015400d8357006e074c16a401ba9624f1c5f5859d0342085c00d8107043e0b741df805b26ba197401394bf1cee24243f340278312022423480a28047003c1a58022804b009c00c86cb0052046433b802514b900a601380190d963bdc73a889f08e6066a013c0190d960d5c013802f00524d5c08b40298326005c0448189001e006400a8217045a066c3208f53033e09f4014859f12620f148ae402f804e19943058357001e006400a82f1060e00bc1a5822d03aa45a4934830b08e209ca017c6650c160064365865305e200ae0168a5e804f0d5c00780190d96005410b8119170a0bc40128a5d0c9a11fc98b948b01c2098c03340258032003c3658015042e0d2c5d7864108e60c7ca45889f10a6073a007c0190d96005410b802b001e1c3ca8187ed297e0142007c033005e009c1a9863f0536192c0158019002a085c07c800f004a10da019c649005e00ac01380190ece042c0428b40801f03e4007402f8056006400a821704622fac9e394b1003600bc326813b0f8a009498381a10b3a0b74117820326ba19744138732805f1b2c38795030f9e04ec33b805080371b2c31f871b1082227c00d82d503a6034a015c01700320a5c113802b048a19342b481fd167500ae00c8fe704aa009c365801501f20d4c32b82930536192c007838904a1009e00b80190d96005410b814d0f9e4ed438787e70c82009c14b826b11e60d22013c015042e00640a686cb0f9e1c3c32093b50fce52fc0cd40258f8a4c1c77b8019002a085c5a188730231006e01f8734802f006400a821706061b44013801b0aa2005c00d854f0236154401383030d6600941ab955f0286020c8b48770804b0c0c0d0801b0aa2044c2a780190d96005410b916921b60a0200dc02706061b4435681a700321b2c00a8217003600941a581151fee18fc015835728e5009618186d1002f005c017401b86061ab40d381a1004a05ac7448e59003500be0a687c5260e1cd200bc3030d5e089c14a802f029a09ac3e687cf1ea620740f080170c7e40ac12a402f860606841288665044e1ab40d3802502d609541368292804f005410b8027003200bc0a693b50fce4e543e781a706061ab411881d726221b2c3878e8b055e0a4ca5f402f804e05b400a830303424f1c01994ff2962042444881c1034e154413881e5040e00d41d381d505ca057483d83e1005d00d600a8beb040e21bc00c8027060606849e38217008a03fc18d801b0f9a00d41df881d187a089a022c1e5038204e2013c1c1034e005401380450aa20794065812302b5011600a830303420d5c00c8217010600d418d83371cea038201ac6d103421f149da93070fce1ccc9a294bf0419009e00a830303424f1c01994ff045e41c404180151972042418181a1112200644708073006a276401380e0806b0bb41a74033809a006a015c3030d6606841188e892636002c00d4019841e) (ReplayFast.packedGroup 1 0x3001e001400080191751001600680038006002c0a480010232001400a800300160524365800100ba2dda002c00305e2001c0058149000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38193 : (runProg 6 (evenMask 217) (s38193,get4 s38193 0) p38193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h47 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38193 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,Z6900,(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4962 u27 27) u91 91) u117 117),(R Z7615 u47 47),(R u1 Z830 1)⟩,⟨Z1797,(R Z5653 u106 106),Z1797,Z1797⟩,⟨(R u56 Z2667 56),Z6442,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z269,Z3861,(R Z7097 u28 28),Z269⟩,⟨Z1077,Z5250,(R Z7746 u28 28),Z1077⟩,⟨Z1955,(R Z5824 u117 117),Z1955,Z1955⟩,⟨(R u56 Z2885 56),Z6602,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z446,(R Z4267 u90 90),(R Z7275 u47 47),Z446⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3118,(R Z6737 u68 68),Z3118,Z3118⟩⟩,⟨⟨Z683,Z4483,(R Z7509 u47 47),Z683⟩,⟨Z1639,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1639,Z1639⟩,⟨Z2497,(R Z6256 u28 28),Z2497,Z2497⟩,⟨Z3424,(R Z6827 u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z6936 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z877 20),(R (R Z5025 u107 107) u117 117),Z7671,(R u20 Z877 20)⟩,⟨Z1838,(R Z5689 u117 117),Z1838,Z1838⟩,⟨Z2695,Z6488,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z7148,(R u7 Z306 7)⟩,⟨Z1113,(R Z5283 u107 107),(R (R Z7766 u28 28) u47 47),Z1113⟩,⟨Z1976,Z5906,Z1976,Z1976⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6642 u47 47),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4322 u27 27) u91 91),(R Z7333 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨Z1447,(R Z5397 u90 90),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u107 107),Z6102,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3204 126),(R Z6762 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,(R Z4562 u106 106),(R Z7529 u28 28),Z705⟩,⟨(R u1 Z1663 1),(R (R Z5488 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6312 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,(R (R Z6846 u28 28) u68 68),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z6979 u47 47),(R u1 Z45 1)⟩,⟨Z956,(R Z5201 u90 90),Z7703,Z956⟩,⟨(R Z1868 u68 68),(R Z5739 u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6522 u47 47),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4067,Z7191,(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R Z7798 u40 40),(R u7 Z1137 7)⟩,⟨Z2057,(R Z5980 u68 68),Z2057,Z2057⟩,⟨(R u121 Z2964 121),(R (R Z6680 u40 40) u47 47),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4350 u27 27) u91 91),Z7415,(R u76 (R Z598 u68 68) 76)⟩,⟨Z1496,(R (R Z5425 u27 27) u91 91),Z1496,Z1496⟩,⟨Z2344,(R Z6152 u40 40),Z2344,Z2344⟩,⟨Z3317,(R (R Z6788 u40 40) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),(R Z4636 u117 117),(R Z7560 u40 40),(R u71 Z751 71)⟩,⟨Z1713,(R Z5538 u117 117),Z1713,Z1713⟩,⟨Z2607,Z6356,Z2607,Z2607⟩,⟨Z3531,(R Z6865 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3808,Z7010,(R u20 Z160 20)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5220 u27 27) u91 91),(R Z7727 u47 47),(R (R u20 Z992 20) u28 28)⟩,⟨Z1908,(R (R Z5775 u106 106) u117 117),Z1908,Z1908⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6552 u28 28) u40 40),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z387,(R (R Z4196 u27 27) u91 91),(R Z7243 u40 40),Z387⟩,⟨(R u71 Z1174 71),(R Z5352 u90 90),(R (R Z7824 u40 40) u47 47),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R (R Z6012 u40 40) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6714 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z647,Z4391,(R Z7456 u40 40),Z647⟩,⟨(R Z1574 u27 27),(R (R (R Z5445 u27 27) u91 91) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6206,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3372,(R Z6805 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z795 76),(R Z4933 u117 117),(R Z7590 u28 28),(R u76 Z795 76)⟩,⟨(R Z1760 u106 106),(R Z5599 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,Z6398,Z2646,Z2646⟩,⟨Z3611,Z6884,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z6912 u40 40),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4970 u107 107),(R Z7625 u40 40),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R (R Z5663 u106 106) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2672 56),Z6452,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z288,Z3866,Z7105,Z288⟩,⟨Z1092,Z5262,(R (R Z7751 u28 28) u47 47),Z1092⟩,⟨Z1961,(R Z5839 u117 117),Z1961,Z1961⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6616,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4278 u90 90) u107 107),(R Z7285 u40 40),(R Z462 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,Z6068,Z2247,Z2247⟩,⟨Z3123,(R (R Z6745 u47 47) u68 68),Z3123,Z3123⟩⟩,⟨⟨Z687,Z4496,Z7514,Z687⟩,⟨Z1646,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1646,Z1646⟩,⟨Z2502,Z6268,Z2502,Z2502⟩,⟨Z3441,(R Z6832 u68 68),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z6944,(R u65 Z32 65)⟩,⟨Z882,(R Z5038 u117 117),(R Z7688 u28 28),Z882⟩,⟨Z1846,Z5700,Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6494 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3899,(R Z7158 u40 40),(R u71 Z318 71)⟩,⟨Z1118,Z5292,(R Z7771 u40 40),Z1118⟩,⟨(R u7 Z1996 7),(R Z5956 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6650,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7378 u40 40),(R u76 Z578 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5403 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6118,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3208 126),(R Z6772 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4582 u106 106),Z7537,(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),(R (R Z5494 u27 27) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2581,Z6324,Z2581,Z2581⟩,⟨Z3500,(R Z6850 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,Z6985,(R u65 Z69 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5206 u90 90),(R Z7709 u47 47),(R (R Z968 u84 84) u91 91)⟩,⟨Z1873,(R (R Z5753 u106 106) u107 107),Z1873,Z1873⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6528,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4082 u106 106),(R Z7199 u47 47),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5321 u27 27) u90 90) u91 91),(R Z7803 u40 40),(R u7 Z1145 7)⟩,⟨Z2069,(R (R Z5990 u28 28) u68 68),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6686 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z609,(R (R (R Z4354 u27 27) u91 91) u117 117),Z7427,Z609⟩,⟨(R u126 Z1530 126),(R (R Z5431 u27 27) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),Z6164,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R Z6793 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z773,Z4666,(R Z7568 u28 28),Z773⟩,⟨Z1724,(R Z5557 u107 107),Z1724,Z1724⟩,⟨Z2612,Z6368,Z2612,Z2612⟩,⟨Z3566,(R (R Z6869 u40 40) u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,Z7020,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5231 u117 117),Z7732,Z1046⟩,⟨(R Z1922 u117 117),(R Z5789 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6562 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4214 u106 106),(R Z7248 u28 28),(R u1 Z401 1)⟩,⟨(R u20 Z1187 20),(R Z5356 u90 90),Z7832,(R u20 Z1187 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6018 u47 47) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6718 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z652,(R Z4407 u117 117),Z7472,Z652⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5450 u27 27) u91 91) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6214 u40 40),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3378,(R Z6809 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z799,(R Z4944 u90 90),(R (R Z7594 u28 28) u47 47),Z799⟩,⟨(R Z1764 u106 106),(R Z5604 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2651,Z6408,Z2651,Z2651⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z6922 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4994,Z7629,(R u65 Z854 65)⟩,⟨Z1821,(R Z5670 u106 106),Z1821,Z1821⟩,⟨(R u56 Z2678 56),Z6466,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z293,Z3875,(R Z7123 u40 40),Z293⟩,⟨(R Z1101 u30 30),(R Z5270 u106 106),(R Z7757 u28 28),(R Z1101 u30 30)⟩,⟨Z1966,(R Z5853 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2935 57),Z6628,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4298 u90 90) u117 117),(R Z7302 u40 40),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5383 u90 90) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2254,(R Z6081 u40 40),Z2254,Z2254⟩,⟨(R u126 Z3195 126),(R Z6751 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z695,Z4523,Z7520,Z695⟩,⟨Z1652,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1652,Z1652⟩,⟨Z2506,(R Z6284 u47 47),Z2506,Z2506⟩,⟨Z3447,(R (R Z6836 u47 47) u68 68),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z6960,(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5052 u117 117),(R Z7693 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1852,(R Z5712 u106 106),Z1852,Z1852⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),Z3931,(R Z7166 u40 40),(R u71 Z322 71)⟩,⟨Z1124,(R Z5299 u117 117),Z7778,Z1124⟩,⟨(R u71 Z2013 71),(R Z5964 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z6656 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4338 u27 27) u91 91),(R (R Z7389 u40 40) u47 47),(R u76 Z585 76)⟩,⟨Z1475,(R (R Z5413 u90 90) u117 117),Z1475,Z1475⟩,⟨Z2325,(R Z6130 u28 28),Z2325,Z2325⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6779 u68 68),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4595 u107 107),Z7544,(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R Z5501 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2587,(R Z6332 u40 40),Z2587,Z2587⟩,⟨Z3509,(R Z6854 u68 68),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R Z6994 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z974 20),(R (R Z5211 u27 27) u91 91),(R Z7715 u47 47),(R u20 Z974 20)⟩,⟨Z1885,(R (R Z5759 u106 106) u107 107),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R Z6534 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4091,(R Z7217 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5328 u90 90),(R Z7810 u40 40),(R u71 Z1158 71)⟩,⟨Z2078,(R Z5998 u68 68),Z2078,Z2078⟩,⟨Z3018,(R Z6692 u47 47),Z3018,Z3018⟩⟩,⟨⟨Z625,(R (R Z4363 u27 27) u91 91),(R Z7439 u40 40),Z625⟩,⟨(R u126 Z1542 126),(R (R Z5435 u27 27) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),Z6180,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,(R Z6797 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z781 u12 12),(R Z4696 u117 117),Z7579,(R Z781 u12 12)⟩,⟨Z1735,(R Z5573 u117 117),Z1735,Z1735⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨Z3589,(R (R (R Z6875 u40 40) u47 47) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3831,(R Z7050 u47 47),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z5239,(R Z7737 u28 28),Z1054⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5798 u107 107) u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z2842 63),Z6576,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4238 u117 117),(R Z7256 u28 28),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5361 u90 90),(R Z7844 u40 40),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2161 u46 46),(R Z6026 u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3104,(R Z6725 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z663,(R Z4431 u106 106),(R Z7491 u28 28),Z663⟩,⟨Z1606,(R (R Z5456 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2482,Z6226,Z2482,Z2482⟩,⟨Z3385,(R (R Z6813 u40 40) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z808,(R (R Z4954 u27 27) u91 91),(R Z7602 u47 47),Z808⟩,⟨Z1779,(R Z5617 u107 107),Z1779,Z1779⟩,⟨Z2659,Z6416,Z2659,Z2659⟩,⟨Z3632,Z6892,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R Z6927 u40 40),(R u65 Z24 65)⟩,⟨(R u20 Z866 20),(R Z5016 u106 106),(R (R Z7647 u28 28) u40 40),(R u20 Z866 20)⟩,⟨Z1828,Z5680,Z1828,Z1828⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6476 u40 40),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z297,Z3879,(R (R Z7134 u28 28) u47 47),Z297⟩,⟨Z1106,(R Z5275 u106 106),(R (R Z7762 u28 28) u40 40),Z1106⟩,⟨Z1972,Z5878,Z1972,Z1972⟩,⟨(R u57 Z2941 57),(R Z6636 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4316 u27 27) u91 91),(R Z7322 u28 28),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1312 u28 28),(R Z5391 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,(R Z6089 u47 47),Z2285,Z2285⟩,⟨(R u126 Z3200 126),(R Z6757 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z701,(R (R Z4554 u106 106) u107 107),(R Z7524 u28 28),Z701⟩,⟨Z1656,(R (R Z5482 u27 27) u91 91),Z1656,Z1656⟩,⟨(R u57 Z2518 57),Z6300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3455,(R (R Z6841 u28 28) u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z6968 u47 47),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5197 u90 90),Z7698,(R (R Z916 u84 84) u90 90)⟩,⟨Z1861,(R Z5728 u117 117),Z1861,Z1861⟩,⟨(R Z2741 u61 61),(R Z6514 u40 40),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4059 u90 90),Z7180,(R u71 Z327 71)⟩,⟨Z1128,(R (R (R Z5313 u27 27) u90 90) u91 91),(R Z7789 u40 40),Z1128⟩,⟨(R u71 Z2021 71),(R Z5972 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6672,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4343 u27 27) u91 91),Z7404,(R u76 (R Z594 u68 68) 76)⟩,⟨Z1485,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1485,Z1485⟩,⟨Z2334,Z6144,Z2334,Z2334⟩,⟨(R u126 Z3302 126),(R Z6784 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4623,Z7555,(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5517 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z6342,Z2598,Z2598⟩,⟨Z3522,(R Z6859 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R Z7000 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5215 u27 27) u91 91),(R Z7723 u40 40),(R u20 Z982 20)⟩,⟨Z1895,(R Z5766 u106 106),Z1895,Z1895⟩,⟨(R u126 Z2818 126),(R Z6544 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4190 u90 90),Z7223,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5344 u90 90),(R Z7815 u47 47),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),(R Z6006 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6705 u47 47),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z632,Z4379,(R Z7449 u28 28),Z632⟩,⟨Z1555,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1555,Z1555⟩,⟨(R (R Z2448 u107 107) u127 127),Z6190,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3352,(R (R Z6801 u40 40) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4922 u27 27) u91 91),Z7584,(R u76 Z785 76)⟩,⟨Z1751,Z5587,Z1751,Z1751⟩,⟨Z2642,Z6386,Z2642,Z2642⟩,⟨Z3595,(R Z6879 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z262,Z3854,(R Z7090 u40 40),Z262⟩,⟨(R Z1073 u117 117),(R Z5243 u117 117),(R Z7741 u28 28),(R Z1073 u117 117)⟩,⟨Z1951,(R (R Z5807 u107 107) u117 117),Z1951,Z1951⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6592 u47 47),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4256 u27 27) u90 90) u91 91),Z7268,(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),(R Z5367 u90 90),(R Z7849 u47 47),(R Z1229 u84 84)⟩,⟨(R Z2210 u47 47),Z6036,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3114,(R Z6729 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4447,(R Z7498 u47 47),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5460 u27 27) u91 91) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6244,Z2488,Z2488⟩,⟨Z3412,(R Z6817 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4958 u27 27) u91 91),Z7608,(R u1 Z823 1)⟩,⟨Z1790,Z5633,Z1790,Z1790⟩,⟨Z2663,(R Z6430 u40 40),Z2663,Z2663⟩,⟨Z3645,(R Z6896 u40 40),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,Z6904,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4964 u27 27) u91 91),Z7616,(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z5656,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2669,Z6444,Z2669,Z2669⟩⟩,⟨⟨Z270,Z3862,(R Z7102 u40 40),Z270⟩,⟨Z1079,(R Z5254 u117 117),(R Z7747 u28 28),Z1079⟩,⟨Z1956,Z5826,Z1956,Z1956⟩,⟨(R u56 Z2891 56),Z6604,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z450,(R Z4271 u90 90),(R Z7278 u40 40),Z450⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5374 u90 90) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2243,Z6056,Z2243,Z2243⟩,⟨Z3119,(R (R Z6738 u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z684,Z4486,Z7510,Z684⟩,⟨Z1640,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1640,Z1640⟩,⟨Z2498,Z6260,Z2498,Z2498⟩,⟨Z3425,(R (R Z6829 u28 28) u68 68),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z6938,(R u65 Z29 65)⟩,⟨(R u20 Z878 20),(R Z5032 u117 117),(R Z7678 u40 40),(R u20 Z878 20)⟩,⟨(R Z1839 u40 40),Z5691,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2700,Z6490,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R Z7149 u47 47),(R u7 Z315 7)⟩,⟨Z1114,Z5287,(R (R Z7767 u28 28) u47 47),Z1114⟩,⟨Z1977,Z5910,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z6644 u47 47),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4324 u27 27) u91 91),(R (R Z7357 u28 28) u40 40),(R u76 Z573 76)⟩,⟨Z1459,(R Z5398 u90 90),Z1459,Z1459⟩,⟨Z2295,Z6104,Z2295,Z2295⟩,⟨(R u126 Z3205 126),(R Z6764 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4566 u106 106),(R Z7530 u28 28),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z5489 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6316,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3471,(R (R Z6847 u28 28) u68 68),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,Z6980,(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5202 u90 90),Z7705,(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1869 u68 68),Z5741,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u62 Z2777 62),(R Z6524 u47 47),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4075,Z7194,(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),Z7799,(R u7 Z1139 7)⟩,⟨Z2058,(R Z5984 u68 68),Z2058,Z2058⟩,⟨Z2965,(R Z6682 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z599,(R (R Z4351 u27 27) u91 91),Z7416,Z599⟩,⟨Z1497,(R (R Z5426 u27 27) u91 91),Z1497,Z1497⟩,⟨Z2345,(R Z6158 u47 47),Z2345,Z2345⟩,⟨Z3318,(R Z6789 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z754,Z4641,(R Z7561 u47 47),Z754⟩,⟨Z1714,(R Z5545 u106 106),Z1714,Z1714⟩,⟨Z2608,Z6358,Z2608,Z2608⟩,⟨Z3534,(R (R Z6866 u47 47) u68 68),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3809,Z7014,(R Z163 u12 12)⟩,⟨Z1023,Z5222,Z7728,Z1023⟩,⟨Z1919,(R Z5777 u106 106),Z1919,Z1919⟩,⟨(R u56 Z2828 56),(R Z6554 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4198,Z7244,(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5353 u90 90) u106 106),(R Z7825 u40 40),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),(R Z6014 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z6715 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z649,Z4392,Z7461,Z649⟩,⟨Z1582,(R (R Z5447 u27 27) u91 91),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),Z6208,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3373,(R Z6806 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z4937 u27 27) u90 90) u91 91),(R Z7591 u28 28),(R u76 Z796 76)⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨Z2647,Z6400,Z2647,Z2647⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,Z6915,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4975 u117 117),(R Z7626 u40 40),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5664 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6456 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z290,Z3868,(R Z7113 u40 40),Z290⟩,⟨Z1095,(R Z5264 u117 117),(R Z7752 u28 28),Z1095⟩,⟨Z1962,Z5841,Z1962,Z1962⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6620 u47 47),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4279 u90 90) u107 107),(R Z7287 u47 47),(R Z463 u12 12)⟩,⟨(R u57 Z1245 57),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6746 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z689,(R Z4514 u106 106),Z7515,Z689⟩,⟨Z1649,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1649,Z1649⟩,⟨Z2503,Z6272,Z2503,Z2503⟩,⟨Z3443,(R Z6833 u68 68),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,Z6948,(R u65 Z33 65)⟩,⟨Z897,(R Z5043 u117 117),(R Z7689 u28 28),Z897⟩,⟨Z1847,(R Z5703 u117 117),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6496 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z3907,(R Z7163 u40 40),(R u71 Z319 71)⟩,⟨Z1119,Z5293,Z7772,Z1119⟩,⟨(R u71 Z2007 71),(R Z5958 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4332 u27 27) u91 91) u106 106),Z7379,(R u76 Z579 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5404 u90 90) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6120,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3209 126),(R Z6773 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4584 u106 106),Z7539,(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6328,Z2582,Z2582⟩,⟨Z3501,(R (R Z6851 u40 40) u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R Z6989 u47 47),(R u65 Z70 65)⟩,⟨(R Z969 u91 91),(R (R Z5208 u27 27) u91 91),Z7710,(R Z969 u91 91)⟩,⟨Z1874,(R (R Z5754 u106 106) u107 107),Z1874,Z1874⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6529,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4083 u106 106),Z7200,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5322 u27 27) u90 90) u91 91),Z7806,(R u7 Z1146 7)⟩,⟨Z2071,(R (R Z5992 u28 28) u68 68),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6688 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z620,(R (R (R Z4355 u27 27) u91 91) u117 117),(R Z7434 u28 28),Z620⟩,⟨(R u126 Z1535 126),(R (R Z5432 u27 27) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),Z6168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3323,(R Z6794 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z774,Z4668,(R Z7573 u40 40),Z774⟩,⟨Z1726,Z5561,Z1726,Z1726⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z3568,(R Z6870 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R Z7024 u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,Z5236,(R Z7733 u28 28),Z1047⟩,⟨(R Z1923 u117 117),(R Z5790 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2836 63),(R Z6566 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4218 u107 107),(R (R Z7252 u28 28) u40 40),(R u65 Z415 65)⟩,⟨(R u20 Z1193 20),(R Z5357 u90 90),(R Z7833 u40 40),(R u20 Z1193 20)⟩,⟨Z2151,(R (R Z6020 u47 47) u68 68),Z2151,Z2151⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6719 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z653,(R Z4408 u117 117),(R Z7479 u40 40),Z653⟩,⟨(R Z1603 u127 127),(R (R Z5452 u27 27) u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6218,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3380,(R Z6810 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z800,(R Z4946 u90 90),(R Z7595 u28 28),Z800⟩,⟨Z1765,(R Z5610 u106 106),Z1765,Z1765⟩,⟨Z2655,(R Z6409 u28 28),Z2655,Z2655⟩,⟨Z3618,Z6889,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z6923,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5007,(R Z7630 u47 47),(R u65 Z856 65)⟩,⟨Z1822,(R Z5673 u107 107),Z1822,Z1822⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6468,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z294,Z3876,Z7126,Z294⟩,⟨Z1103,(R Z5271 u106 106),(R (R Z7759 u28 28) u40 40),Z1103⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R u57 Z2936 57),Z6632,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z493,(R (R Z4299 u90 90) u117 117),(R Z7304 u47 47),Z493⟩,⟨Z1296,(R (R Z5384 u90 90) u107 107),Z1296,Z1296⟩,⟨Z2256,(R Z6082 u40 40),Z2256,Z2256⟩,⟨(R u126 Z3197 126),(R Z6753 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z696,Z4527,Z7521,Z696⟩,⟨Z1653,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z1653,Z1653⟩,⟨Z2507,Z6286,Z2507,Z2507⟩,⟨Z3451,(R Z6837 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z6961 u28 28),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5193 u27 27) u90 90) u91 91),(R (R Z7694 u28 28) u47 47),(R Z913 u84 84)⟩,⟨Z1855,(R (R Z5713 u106 106) u117 117),Z1855,Z1855⟩,⟨Z2735,Z6506,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z3935 u106 106),(R Z7167 u47 47),(R u71 Z324 71)⟩,⟨Z1125,Z5301,(R Z7779 u47 47),Z1125⟩,⟨(R u71 Z2016 71),(R Z5966 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6658,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4339 u27 27) u91 91),Z7398,(R u76 Z588 76)⟩,⟨Z1476,(R (R Z5418 u27 27) u91 91),Z1476,Z1476⟩,⟨Z2328,(R Z6132 u28 28),Z2328,Z2328⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6780 u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4607 u107 107) u117 117),(R Z7547 u40 40),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,Z6334,Z2589,Z2589⟩,⟨Z3517,(R Z6856 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R (R Z6996 u28 28) u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z976 20),(R (R (R Z5212 u27 27) u91 91) u106 106),Z7716,(R u20 Z976 20)⟩,⟨Z1888,(R Z5761 u106 106),Z1888,Z1888⟩,⟨(R u62 Z2792 62),(R Z6536 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4095,Z7219,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5340 u90 90),(R Z7811 u40 40),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R Z6000 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6694,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z628,(R (R Z4364 u27 27) u91 91),Z7442,Z628⟩,⟨(R u126 Z1546 126),(R (R Z5436 u27 27) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6182,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z6798 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z782,Z4704,Z7580,Z782⟩,⟨Z1741,Z5575,Z1741,Z1741⟩,⟨Z2632,Z6380,Z2632,Z2632⟩,⟨Z3591,(R (R Z6876 u40 40) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3832,(R Z7058 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z5240,(R (R Z7738 u28 28) u47 47),Z1060⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5800 u107 107),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6580,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4239 u117 117),(R Z7262 u47 47),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5363 u90 90) u106 106),(R Z7845 u40 40),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2162 u46 46),(R Z6028 u68 68),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3105,(R (R Z6726 u40 40) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4434 u107 107),Z7494,(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,(R (R Z5457 u27 27) u91 91),Z1614,Z1614⟩,⟨Z2485,Z6232,Z2485,Z2485⟩,⟨Z3386,(R Z6814 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z811,(R (R Z4955 u27 27) u91 91),Z7603,Z811⟩,⟨Z1787,(R (R Z5621 u107 107) u117 117),Z1787,Z1787⟩,⟨Z2660,Z6422,Z2660,Z2660⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R Z6929 u47 47),(R u65 Z25 65)⟩,⟨Z869,(R (R Z5017 u106 106) u117 117),(R Z7650 u28 28),Z869⟩,⟨Z1832,(R Z5683 u117 117),Z1832,Z1832⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6482 u47 47),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z298,Z3880,(R Z7135 u28 28),Z298⟩,⟨Z1107,(R Z5278 u107 107),(R (R Z7763 u28 28) u47 47),Z1107⟩,⟨Z1973,Z5890,Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z6638,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4318 u27 27) u91 91),Z7325,(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),(R Z6092 u47 47),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3201 126),(R (R Z6759 u40 40) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z702,(R (R Z4555 u106 106) u107 107),(R (R Z7526 u28 28) u40 40),Z702⟩,⟨Z1657,(R (R Z5483 u27 27) u91 91),Z1657,Z1657⟩,⟨Z2530,Z6304,Z2530,Z2530⟩,⟨Z3456,(R (R (R Z6843 u28 28) u40 40) u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z6969,(R u1 Z41 1)⟩,⟨Z917,(R (R Z5198 u90 90) u106 106),(R Z7700 u40 40),Z917⟩,⟨Z1865,Z5730,Z1865,Z1865⟩,⟨(R Z2743 u61 61),(R Z6516 u40 40),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4062 u27 27) u91 91),(R Z7183 u40 40),(R u71 Z328 71)⟩,⟨Z1129,(R (R (R Z5314 u27 27) u90 90) u91 91),(R Z7791 u47 47),Z1129⟩,⟨(R u71 Z2022 71),(R Z5974 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6674 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4344 u27 27) u91 91),Z7409,(R u76 Z595 76)⟩,⟨Z1487,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1487,Z1487⟩,⟨Z2336,Z6148,Z2336,Z2336⟩,⟨(R u126 Z3303 126),(R Z6785 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4627,(R Z7557 u40 40),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5527,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,Z6348,Z2599,Z2599⟩,⟨Z3524,(R (R Z6860 u47 47) u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,Z7002,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z5216 u27 27) u91 91),(R (R Z7724 u40 40) u47 47),(R u20 Z983 20)⟩,⟨Z1897,(R Z5768 u106 106),Z1897,Z1897⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6548 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4191 u90 90),(R Z7224 u47 47),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5345 u90 90),Z7817,(R u71 Z1169 71)⟩,⟨Z2083,(R Z6008 u68 68),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6708 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z635,(R Z4383 u106 106),(R (R Z7450 u28 28) u47 47),Z635⟩,⟨(R u63 Z1557 63),(R (R Z5441 u27 27) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2449 u107 107),Z6192,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3353,(R Z6802 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z787,Z4924,Z7586,Z787⟩,⟨Z1754,(R Z5588 u106 106),Z1754,Z1754⟩,⟨Z2643,(R Z6390 u47 47),Z2643,Z2643⟩,⟨Z3596,(R Z6880 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z265,Z3858,Z7091,Z265⟩,⟨(R Z1074 u117 117),Z5245,(R (R Z7743 u28 28) u40 40),(R Z1074 u117 117)⟩,⟨Z1952,(R (R Z5812 u107 107) u117 117),Z1952,Z1952⟩,⟨(R (R Z2876 u120 120) u127 127),Z6594,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4259 u90 90),(R Z7269 u47 47),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5368 u90 90),(R Z7850 u47 47),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2212 u47 47),Z6040,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3115,(R Z6731 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z679,(R Z4455 u117 117),Z7499,Z679⟩,⟨Z1633,(R (R Z5462 u27 27) u91 91),Z1633,Z1633⟩,⟨Z2489,Z6248,Z2489,Z2489⟩,⟨Z3413,(R Z6818 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4959 u27 27) u91 91),(R Z7609 u47 47),(R u1 Z825 1)⟩,⟨Z1791,(R Z5634 u117 117),Z1791,Z1791⟩,⟨Z2664,(R Z6432 u40 40),Z2664,Z2664⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z6906,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4967,(R Z7623 u40 40),(R u65 Z843 65)⟩,⟨Z1814,Z5658,Z1814,Z1814⟩,⟨(R u20 Z2670 20),Z6446,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z272,Z3863,Z7103,Z272⟩,⟨Z1082,(R Z5258 u106 106),(R (R Z7749 u28 28) u40 40),Z1082⟩,⟨Z1957,(R Z5828 u117 117),Z1957,Z1957⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6610 u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4274 u90 90) u106 106),(R Z7283 u40 40),Z459⟩,⟨Z1235,(R (R Z5375 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2244,Z6060,Z2244,Z2244⟩,⟨Z3120,(R (R Z6743 u40 40) u68 68),Z3120,Z3120⟩⟩,⟨⟨Z685,Z4487,(R Z7512 u28 28),Z685⟩,⟨Z1643,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1643,Z1643⟩,⟨Z2500,Z6264,Z2500,Z2500⟩,⟨Z3427,(R Z6830 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z6939,(R u65 Z30 65)⟩,⟨(R u20 Z879 20),Z5034,(R (R Z7679 u40 40) u47 47),(R u20 Z879 20)⟩,⟨(R Z1844 u40 40),Z5696,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2706,Z6492,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R Z7153 u40 40),(R u7 Z316 7)⟩,⟨Z1115,(R Z5288 u117 117),(R Z7768 u28 28),Z1115⟩,⟨(R u7 Z1990 7),(R Z5942 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z6646,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4325 u27 27) u91 91),(R (R Z7359 u28 28) u47 47),(R u76 Z575 76)⟩,⟨Z1461,(R (R Z5399 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2313,Z6108,Z2313,Z2313⟩,⟨(R u126 Z3206 126),(R Z6768 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4574 u106 106) u117 117),(R Z7534 u40 40),(R u7 Z710 7)⟩,⟨(R u1 Z1669 1),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2548 121),Z6318,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3472,(R Z6848 u68 68),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z6982 u28 28),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5203 u90 90),(R Z7707 u40 40),(R Z966 u84 84)⟩,⟨(R Z1870 u68 68),(R Z5743 u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u62 Z2780 62),Z6525,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4078,Z7195,(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5319 u27 27) u90 90) u91 91),(R Z7800 u47 47),(R u7 Z1141 7)⟩,⟨Z2061,(R Z5986 u68 68),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6684 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z605,(R (R Z4352 u27 27) u91 91),(R Z7418 u40 40),Z605⟩,⟨Z1498,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1498,Z1498⟩,⟨Z2346,(R Z6160 u47 47),Z2346,Z2346⟩,⟨Z3319,(R (R Z6790 u47 47) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z4658 u117 117),(R Z7564 u47 47),Z758⟩,⟨Z1717,(R Z5549 u106 106),Z1717,Z1717⟩,⟨Z2610,Z6360,Z2610,Z2610⟩,⟨Z3563,(R Z6867 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R Z7017 u40 40),Z194⟩,⟨Z1032,Z5223,Z7729,Z1032⟩,⟨(R Z1920 u117 117),(R (R Z5779 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6558 u28 28) u47 47),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4199,(R Z7245 u47 47),(R u1 Z392 1)⟩,⟨Z1177,(R (R Z5354 u90 90) u107 107),(R Z7827 u47 47),Z1177⟩,⟨(R u121 Z2126 121),(R Z6016 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),(R Z6716 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z650,Z4399,Z7466,Z650⟩,⟨(R Z1600 u91 91),(R (R Z5448 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z3375,(R Z6807 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4942 u90 90) u106 106),(R (R Z7592 u28 28) u40 40),(R u76 Z797 76)⟩,⟨(R Z1762 u106 106),Z5602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2648,Z6404,Z2648,Z2648⟩,⟨Z3614,Z6886,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z6919,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4987 u117 117),(R Z7627 u47 47),(R u65 Z851 65)⟩,⟨Z1818,(R Z5665 u106 106),Z1818,Z1818⟩,⟨(R u20 Z2675 20),Z6460,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z291,Z3873,(R Z7115 u47 47),Z291⟩,⟨(R Z1098 u30 30),Z5266,(R Z7753 u28 28),(R Z1098 u30 30)⟩,⟨Z1963,(R Z5843 u117 117),Z1963,Z1963⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6622,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4283 u90 90),(R Z7297 u28 28),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),(R (R Z5380 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6076,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6749 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z692,(R Z4515 u106 106),(R Z7517 u40 40),Z692⟩,⟨Z1650,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1650,Z1650⟩,⟨Z2504,(R Z6273 u40 40),Z2504,Z2504⟩,⟨Z3445,(R (R Z6834 u40 40) u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R Z6949 u28 28),(R u65 Z34 65)⟩,⟨Z909,Z5045,(R Z7690 u28 28),Z909⟩,⟨Z1849,(R Z5710 u106 106),Z1849,Z1849⟩,⟨(R (R Z2718 u84 84) u120 120),Z6500,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3915 u27 27) u91 91),(R (R Z7164 u40 40) u47 47),(R u71 Z320 71)⟩,⟨Z1121,(R Z5294 u117 117),(R Z7773 u47 47),Z1121⟩,⟨(R u71 Z2010 71),(R Z5960 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2954 121),(R Z6653 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4334 u27 27) u91 91) u107 107),(R Z7383 u40 40),(R u76 Z582 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5406 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6126,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3210 126),(R (R Z6774 u40 40) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4591 u107 107),Z7540,(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5497 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,(R Z6329 u40 40),Z2584,Z2584⟩,⟨Z3503,(R Z6852 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,Z6990,(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R (R Z5209 u27 27) u91 91),(R Z7713 u40 40),(R u20 Z971 20)⟩,⟨Z1876,(R (R Z5755 u106 106) u107 107),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6530,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4086 u107 107),Z7204,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R Z7808 u40 40),(R u7 Z1148 7)⟩,⟨Z2074,(R Z5994 u68 68),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6689 u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R (R (R Z4356 u27 27) u91 91) u117 117),Z7436,Z621⟩,⟨(R u126 Z1536 126),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),Z6172,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3325,(R Z6795 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z779 u12 12),(R Z4679 u117 117),(R Z7575 u47 47),(R Z779 u12 12)⟩,⟨Z1729,(R Z5562 u117 117),Z1729,Z1729⟩,⟨Z2619,Z6374,Z2619,Z2619⟩,⟨Z3569,(R Z6872 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R Z7031 u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5237 u106 106),(R Z7734 u28 28),Z1049⟩,⟨Z1924,(R Z5794 u107 107),Z1924,Z1924⟩,⟨Z2837,(R Z6568 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),Z4229,(R (R Z7254 u28 28) u47 47),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5358 u90 90),(R (R Z7834 u40 40) u47 47),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2157 u46 46),(R Z6022 u68 68),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3102,(R Z6720 u68 68),Z3102,Z3102⟩⟩,⟨⟨Z654,Z4423,(R (R Z7480 u40 40) u47 47),Z654⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5454 u27 27) u91 91) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6222 u47 47),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3382,(R Z6811 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4952 u27 27) u91 91),(R Z7596 u28 28),(R u76 Z802 76)⟩,⟨Z1770,(R Z5612 u106 106),Z1770,Z1770⟩,⟨Z2656,(R Z6410 u28 28),Z2656,Z2656⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z6925,(R u65 Z22 65)⟩,⟨Z859,(R (R Z5012 u106 106) u107 107),(R Z7633 u28 28),Z859⟩,⟨Z1826,(R (R Z5676 u107 107) u117 117),Z1826,Z1826⟩,⟨(R u20 Z2681 20),Z6470,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z295,Z3877,(R Z7130 u28 28),Z295⟩,⟨Z1104,(R Z5272 u106 106),(R (R (R Z7760 u28 28) u40 40) u47 47),Z1104⟩,⟨Z1969,(R Z5858 u117 117),Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6633 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4306 u90 90),Z7312,(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,(R Z6084 u40 40),Z2259,Z2259⟩,⟨(R u126 Z3198 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z699,Z4530,(R Z7522 u28 28),Z699⟩,⟨Z1654,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,(R (R Z6839 u28 28) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z6964,(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5195 u90 90),(R Z7695 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1856,(R Z5715 u106 106),Z1856,Z1856⟩,⟨Z2738,Z6508,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),Z3967,Z7168,(R u71 Z325 71)⟩,⟨Z1126,(R Z5303 u117 117),(R Z7787 u40 40),Z1126⟩,⟨(R u71 Z2018 71),(R Z5968 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R Z6661 u47 47),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4340 u27 27) u91 91),Z7400,(R u76 Z591 76)⟩,⟨Z1481,(R (R Z5419 u27 27) u91 91),Z1481,Z1481⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6781 u68 68),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4614 u107 107),Z7548,(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5509,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R Z6337 u47 47),Z2590,Z2590⟩,⟨Z3519,(R Z6857 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R Z6997 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z977 20),(R (R (R Z5213 u27 27) u91 91) u107 107),Z7717,(R u20 Z977 20)⟩,⟨Z1893,(R Z5763 u106 106),Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z6538 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4107 u117 117),Z7220,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5341 u90 90),(R Z7812 u47 47),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R Z6002 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6702 u47 47),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4371,(R Z7446 u28 28),Z629⟩,⟨(R Z1547 u90 90),(R (R Z5437 u27 27) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2429,Z6184,Z2429,Z2429⟩,⟨Z3341,(R Z6799 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z783 u12 12),(R Z4716 u117 117),Z7581,(R Z783 u12 12)⟩,⟨Z1744,(R Z5577 u117 117),Z1744,Z1744⟩,⟨Z2634,(R Z6382 u40 40),Z2634,Z2634⟩,⟨Z3593,(R (R Z6877 u40 40) u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R Z7063 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z5241,(R Z7739 u28 28),Z1070⟩,⟨(R Z1949 u46 46),(R (R Z5803 u107 107) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6584 u40 40),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4254 u27 27) u90 90) u91 91),Z7266,(R u65 Z427 65)⟩,⟨Z1210,(R (R Z5364 u90 90) u107 107),(R (R Z7846 u40 40) u47 47),Z1210⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z3106,(R Z6727 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4435 u107 107),(R Z7496 u40 40),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5458 u27 27) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2486,Z6236,Z2486,Z2486⟩,⟨Z3388,(R (R Z6815 u47 47) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4956 u27 27) u91 91) u106 106),Z7605,(R u1 Z814 1)⟩,⟨Z1788,Z5627,Z1788,Z1788⟩,⟨Z2661,Z6424,Z2661,Z2661⟩,⟨Z3642,Z6894,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,Z6930,(R u65 Z26 65)⟩,⟨(R u20 Z875 20),(R Z5022 u107 107),(R Z7662 u40 40),(R u20 Z875 20)⟩,⟨Z1833,Z5685,Z1833,Z1833⟩,⟨(R u20 Z2686 20),(R Z6484 u47 47),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R Z7140 u40 40),(R u7 Z304 7)⟩,⟨Z1108,(R Z5279 u107 107),(R Z7764 u28 28),Z1108⟩,⟨Z1974,Z5894,Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z6640,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4319 u27 27) u91 91),(R Z7327 u40 40),(R Z519 u27 27)⟩,⟨(R u76 Z1439 76),(R (R Z5393 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),Z6094,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),(R Z6760 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z703,(R Z4557 u106 106),(R Z7527 u28 28),Z703⟩,⟨Z1658,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1658,Z1658⟩,⟨(R u121 Z2535 121),Z6306,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,(R (R Z6844 u28 28) u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z6972 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z918 20),(R (R Z5199 u90 90) u107 107),Z7701,(R u20 Z918 20)⟩,⟨(R Z1866 u68 68),(R Z5734 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2744 u61 61),Z6518,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4063 u27 27) u91 91),(R Z7185 u47 47),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5315 u27 27) u90 90) u91 91),(R Z7794 u47 47),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5976 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z6677 u40 40) u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4346 u27 27) u91 91),Z7412,(R u76 (R Z596 u68 68) 76)⟩,⟨Z1490,(R (R Z5423 u27 27) u91 91),Z1490,Z1490⟩,⟨Z2339,(R Z6149 u40 40),Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R Z6786 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4630,(R (R Z7558 u40 40) u47 47),(R u71 Z748 71)⟩,⟨Z1706,(R Z5528 u117 117),Z1706,Z1706⟩,⟨Z2602,Z6350,Z2602,Z2602⟩,⟨Z3527,(R Z6861 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R Z7006 u47 47),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z986 20),(R (R Z5217 u27 27) u91 91),(R Z7725 u40 40),(R u20 Z986 20)⟩,⟨Z1899,(R (R Z5770 u106 106) u117 117),Z1899,Z1899⟩,⟨Z2825,(R (R Z6549 u28 28) u40 40),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4194 u27 27) u91 91),(R Z7238 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5346 u90 90),Z7821,(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R (R Z6009 u40 40) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6710,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z644,(R Z4387 u107 107),(R Z7451 u28 28),Z644⟩,⟨(R u63 Z1568 63),(R (R Z5443 u27 27) u91 91),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6200,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3355,(R (R Z6803 u47 47) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z788,(R Z4927 u106 106),(R Z7588 u28 28),Z788⟩,⟨Z1757,(R Z5594 u117 117),Z1757,Z1757⟩,⟨Z2644,(R Z6392 u47 47),Z2644,Z2644⟩,⟨Z3609,(R (R Z6881 u47 47) u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z267,Z3859,(R Z7092 u47 47),Z267⟩,⟨(R Z1075 u117 117),(R Z5248 u106 106),(R Z7744 u28 28),(R Z1075 u117 117)⟩,⟨Z1953,(R Z5819 u117 117),Z1953,Z1953⟩,⟨(R (R Z2877 u117 117) u127 127),Z6596,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z436,(R Z4263 u90 90),Z7270,Z436⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5369 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2213,Z6044,Z2213,Z2213⟩,⟨Z3116,(R Z6733 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z680,Z4470,Z7500,Z680⟩,⟨Z1637,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1637,Z1637⟩,⟨Z2491,Z6252,Z2491,Z2491⟩,⟨Z3415,(R Z6822 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4960 u27 27) u91 91),(R Z7613 u40 40),(R u1 Z827 1)⟩,⟨Z1792,(R Z5639 u117 117),Z1792,Z1792⟩,⟨Z2665,Z6434,Z2665,Z2665⟩,⟨Z3649,(R Z6898 u47 47),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z6909,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4969 u106 106),(R (R Z7624 u40 40) u47 47),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z5661,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2671 56),Z6448,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z287,Z3864,(R Z7104 u47 47),Z287⟩,⟨Z1088,Z5261,(R Z7750 u28 28),Z1088⟩,⟨Z1960,(R Z5833 u117 117),Z1960,Z1960⟩,⟨(R (R u56 Z2900 56) u64 64),Z6614,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4275 u90 90) u106 106),(R (R Z7284 u40 40) u47 47),Z460⟩,⟨(R u57 Z1242 57),(R (R Z5376 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z6062 u28 28),Z2245,Z2245⟩,⟨Z3121,(R Z6744 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z686,Z4490,Z7513,Z686⟩,⟨Z1644,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1644,Z1644⟩,⟨Z2501,Z6266,Z2501,Z2501⟩,⟨Z3428,(R Z6831 u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z6941 u40 40),(R u65 Z31 65)⟩,⟨(R u20 Z880 20),Z5036,(R Z7680 u40 40),(R u20 Z880 20)⟩,⟨Z1845,(R Z5698 u117 117),Z1845,Z1845⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6493 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R Z7155 u47 47),(R u7 Z317 7)⟩,⟨Z1116,Z5290,Z7769,Z1116⟩,⟨(R u7 Z1993 7),(R Z5954 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6648,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4327 u27 27) u91 91),Z7370,(R u76 Z576 76)⟩,⟨Z1464,(R Z5401 u90 90),Z1464,Z1464⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6112,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3207 126),(R Z6771 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4575 u106 106) u117 117),(R Z7536 u47 47),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R (R Z5492 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6320,Z2560,Z2560⟩,⟨Z3498,(R Z6849 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,Z6984,(R u65 Z68 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5204 u90 90) u117 117),Z7708,(R (R Z967 u84 84) u91 91)⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6526,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z334,Z4079,(R Z7197 u40 40),Z334⟩,⟨(R u7 Z1143 7),(R (R (R Z5320 u27 27) u90 90) u91 91),Z7801,(R u7 Z1143 7)⟩,⟨Z2067,(R Z5988 u68 68),Z2067,Z2067⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6685 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z606,(R (R (R Z4353 u27 27) u91 91) u117 117),Z7421,Z606⟩,⟨Z1499,(R (R Z5429 u27 27) u91 91),Z1499,Z1499⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨Z3320,(R Z6791 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z762,(R Z4659 u117 117),Z7566,Z762⟩,⟨Z1723,(R Z5553 u107 107),Z1723,Z1723⟩,⟨Z2611,(R Z6362 u28 28),Z2611,Z2611⟩,⟨Z3564,(R Z6868 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,Z7018,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5227,(R Z7731 u47 47),Z1044⟩,⟨(R Z1921 u117 117),(R (R Z5784 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6560 u28 28) u47 47),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4202,Z7247,(R u1 Z398 1)⟩,⟨Z1182,(R Z5355 u90 90),Z7828,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z6017 u47 47) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6717 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z651,(R Z4405 u117 117),(R Z7469 u40 40),Z651⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5449 u27 27) u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R Z6213 u40 40),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3376,(R (R Z6808 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨Z798,(R (R Z4943 u90 90) u107 107),(R Z7593 u28 28),Z798⟩,⟨(R Z1763 u106 106),Z5603,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z6406,Z2649,Z2649⟩,⟨Z3615,Z6887,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z6920,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4991,Z7628,(R u65 Z853 65)⟩,⟨Z1820,(R (R Z5668 u106 106) u117 117),Z1820,Z1820⟩,⟨(R u56 Z2677 56),Z6462,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z292,Z3874,(R Z7118 u28 28),Z292⟩,⟨(R Z1100 u30 30),(R (R Z5268 u106 106) u107 107),(R (R Z7754 u28 28) u40 40),(R Z1100 u30 30)⟩,⟨Z1965,(R Z5848 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2933 57),Z6624,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4291 u90 90),Z7300,(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z6080,Z2253,Z2253⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6750 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z693,(R Z4519 u107 107),Z7518,Z693⟩,⟨Z1651,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1651,Z1651⟩,⟨Z2505,(R Z6276 u40 40),Z2505,Z2505⟩,⟨Z3446,(R Z6835 u68 68),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z6957,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5047 u117 117),(R (R Z7692 u28 28) u40 40),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R Z5711 u106 106),Z1850,Z1850⟩,⟨Z2722,Z6502,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z321 71),Z3923,(R Z7165 u40 40),(R u71 Z321 71)⟩,⟨Z1123,Z5298,(R Z7777 u40 40),Z1123⟩,⟨(R u71 Z2012 71),(R Z5962 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z6654 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7388 u40 40),(R u76 Z584 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5408 u90 90) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6128,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u63 Z3229 63),(R (R Z6776 u47 47) u68 68),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4594 u107 107),(R Z7541 u40 40),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,(R Z6330 u40 40),Z2586,Z2586⟩,⟨Z3505,(R (R Z6853 u47 47) u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R Z6993 u28 28),Z88⟩,⟨(R u20 Z973 20),(R (R Z5210 u27 27) u91 91),Z7714,(R u20 Z973 20)⟩,⟨Z1879,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1879,Z1879⟩,⟨(R u62 Z2789 62),Z6532,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4087 u107 107),(R Z7210 u40 40),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5325 u27 27) u90 90) u91 91),(R (R Z7809 u40 40) u47 47),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R Z5996 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6690 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z623,(R (R Z4362 u27 27) u91 91),Z7437,Z623⟩,⟨(R u126 Z1541 126),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),Z6176,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R (R Z6796 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z780 u12 12),Z4688,(R Z7578 u28 28),(R Z780 u12 12)⟩,⟨Z1734,Z5570,Z1734,Z1734⟩,⟨Z2620,Z6376,Z2620,Z2620⟩,⟨Z3570,(R (R Z6874 u40 40) u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R Z7048 u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5238 u107 107),(R (R Z7736 u28 28) u40 40),Z1051⟩,⟨Z1931,(R Z5796 u107 107),Z1931,Z1931⟩,⟨(R u63 Z2839 63),Z6572,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4231,(R Z7255 u28 28),(R u65 Z421 65)⟩,⟨(R u56 Z1197 56),(R (R Z5359 u90 90) u117 117),(R (R Z7843 u40 40) u47 47),(R u56 Z1197 56)⟩,⟨(R Z2159 u46 46),(R Z6024 u68 68),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3103,(R Z6724 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z657,Z4427,Z7490,Z657⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5455 u27 27) u91 91) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2481,(R Z6224 u47 47),Z2481,Z2481⟩,⟨Z3384,(R Z6812 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4953 u27 27) u91 91),(R Z7600 u40 40),(R u76 Z803 76)⟩,⟨Z1773,(R (R Z5613 u106 106) u117 117),Z1773,Z1773⟩,⟨Z2658,(R Z6412 u28 28),Z2658,Z2658⟩,⟨Z3620,(R Z6891 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z6926,(R u65 Z23 65)⟩,⟨Z864,(R Z5015 u106 106),Z7641,Z864⟩,⟨Z1827,(R Z5678 u107 107),Z1827,Z1827⟩,⟨(R u56 Z2683 56),Z6472,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z296,Z3878,(R (R Z7132 u28 28) u40 40),Z296⟩,⟨Z1105,(R (R Z5273 u106 106) u117 117),(R (R Z7761 u28 28) u40 40),Z1105⟩,⟨Z1971,(R Z5864 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2940 57),(R Z6634 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4315 u27 27) u91 91),Z7313,(R Z515 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2267 u12 12),Z6086,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3199 126),(R Z6756 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z700,(R Z4539 u117 117),(R Z7523 u28 28),Z700⟩,⟨Z1655,(R (R Z5481 u27 27) u91 91),Z1655,Z1655⟩,⟨(R u57 Z2512 57),Z6296,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,(R (R Z6840 u28 28) u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z6966 u40 40),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z5196 u90 90),(R Z7696 u28 28),(R Z915 u90 90)⟩,⟨Z1858,Z5727,Z1858,Z1858⟩,⟨(R Z2740 u61 61),Z6512,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4055,(R Z7170 u47 47),(R u71 Z326 71)⟩,⟨Z1127,(R Z5308 u117 117),(R (R Z7788 u40 40) u47 47),Z1127⟩,⟨(R u71 Z2019 71),(R Z5970 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R Z6664 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4342 u27 27) u91 91),Z7403,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1484,(R (R Z5420 u27 27) u91 91),Z1484,Z1484⟩,⟨Z2332,Z6142,Z2332,Z2332⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6782 u68 68),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4616 u107 107),Z7550,(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R Z6340 u47 47),Z2596,Z2596⟩,⟨Z3521,(R (R Z6858 u40 40) u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R (R Z6998 u28 28) u47 47),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z980 20),(R (R Z5214 u27 27) u91 91),(R Z7718 u40 40),(R u20 Z980 20)⟩,⟨Z1894,(R (R Z5764 u106 106) u117 117),Z1894,Z1894⟩,⟨(R u126 Z2816 126),(R Z6542 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4114,(R Z7222 u40 40),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R (R Z5342 u90 90) u106 106),Z7813,(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),(R Z6004 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3021 57),(R Z6704 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,Z4375,(R (R Z7448 u28 28) u40 40),Z631⟩,⟨Z1553,(R (R Z5438 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2431,Z6188,Z2431,Z2431⟩,⟨Z3351,(R Z6800 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z784 u12 12),(R Z4921 u90 90),(R Z7583 u40 40),(R Z784 u12 12)⟩,⟨Z1750,(R Z5582 u117 117),Z1750,Z1750⟩,⟨Z2635,(R Z6384 u40 40),Z2635,Z2635⟩,⟨Z3594,(R (R Z6878 u47 47) u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z247,Z3835,(R Z7077 u40 40),Z247⟩,⟨(R Z1072 u117 117),Z5242,(R Z7740 u28 28),(R Z1072 u117 117)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5805 u107 107),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6588,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4255 u27 27) u90 90) u91 91),(R Z7267 u40 40),(R u65 Z428 65)⟩,⟨Z1222,(R Z5366 u90 90),(R (R Z7847 u40 40) u47 47),Z1222⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨Z3107,(R (R Z6728 u47 47) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4439,Z7497,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5459 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6240,Z2487,Z2487⟩,⟨Z3390,(R Z6816 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4957 u27 27) u91 91) u107 107),(R Z7607 u40 40),(R u1 Z817 1)⟩,⟨Z1789,(R Z5628 u117 117),Z1789,Z1789⟩,⟨Z2662,Z6428,Z2662,Z2662⟩,⟨Z3644,Z6895,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,Z6931,(R u65 Z27 65)⟩,⟨(R u20 Z876 20),(R Z5023 u107 107),Z7665,(R u20 Z876 20)⟩,⟨Z1834,Z5688,Z1834,Z1834⟩,⟨Z2694,Z6486,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R Z7147 u40 40),(R u7 Z305 7)⟩,⟨Z1109,(R (R Z5281 u107 107) u117 117),(R Z7765 u28 28),Z1109⟩,⟨Z1975,Z5898,Z1975,Z1975⟩,⟨(R u57 Z2947 57),(R Z6641 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4320 u27 27) u91 91),(R Z7329 u47 47),(R u76 Z520 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5395 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u76 Z2288 76),Z6100,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3203 126),(R (R Z6761 u47 47) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z704,(R Z4559 u106 106),(R (R Z7528 u28 28) u47 47),Z704⟩,⟨Z1659,(R (R Z5486 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,(R (R (R Z6845 u28 28) u47 47) u68 68),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z6976,(R u1 Z44 1)⟩,⟨(R Z943 u27 27),(R Z5200 u90 90),(R Z7702 u47 47),(R Z943 u27 27)⟩,⟨(R Z1867 u68 68),Z5736,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2772,(R Z6521 u47 47),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4064 u27 27) u91 91),Z7189,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5316 u27 27) u90 90) u91 91),Z7796,(R u7 Z1135 7)⟩,⟨Z2024,(R Z5978 u68 68),Z2024,Z2024⟩,⟨(R u121 Z2963 121),(R (R Z6678 u40 40) u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4348 u27 27) u91 91),(R Z7413 u28 28),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1495,(R (R Z5424 u27 27) u91 91),Z1495,Z1495⟩,⟨Z2342,(R Z6150 u40 40),Z2342,Z2342⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6787 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4635 u117 117),(R Z7559 u40 40),(R u71 Z749 71)⟩,⟨Z1712,Z5534,Z1712,Z1712⟩,⟨Z2605,Z6352,Z2605,Z2605⟩,⟨Z3528,(R (R Z6864 u40 40) u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3806,Z7009,(R u20 Z157 20)⟩,⟨(R u20 Z989 20),(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z7726 u40 40),(R u20 Z989 20)⟩,⟨Z1902,(R Z5772 u106 106),Z1902,Z1902⟩,⟨(R u56 Z2826 56),(R (R Z6550 u28 28) u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4195 u27 27) u91 91),Z7240,(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z5348 u90 90) u117 117),(R Z7823 u40 40),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R (R Z6010 u40 40) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6713 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,Z4390,Z7454,Z646⟩,⟨(R u63 Z1569 63),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2451 u127 127),Z6202,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3359,(R Z6804 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z790 76),Z4931,(R Z7589 u28 28),(R u76 Z790 76)⟩,⟨(R Z1759 u106 106),(R Z5598 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2645,Z6394,Z2645,Z2645⟩,⟨Z3610,(R Z6883 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z268,Z3860,Z7096,Z268⟩,⟨Z1076,(R Z5249 u107 107),(R (R Z7745 u28 28) u47 47),Z1076⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u56 Z2879 56),Z6600,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z440,(R Z4266 u90 90),(R Z7273 u40 40),Z440⟩,⟨(R Z1232 u120 120),(R Z5371 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2215 u47 47),Z6048,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3117,(R Z6735 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z681,(R Z4478 u107 107),(R Z7502 u28 28),Z681⟩,⟨Z1638,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1638,Z1638⟩,⟨Z2495,(R Z6254 u28 28),Z2495,Z2495⟩,⟨Z3422,(R (R Z6824 u40 40) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4961 u27 27) u91 91),Z7614,(R u1 Z828 1)⟩,⟨Z1794,(R Z5643 u117 117),Z1794,Z1794⟩,⟨Z2666,(R Z6440 u47 47),Z2666,Z2666⟩,⟨Z3651,Z6899,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38193 ok38193)
