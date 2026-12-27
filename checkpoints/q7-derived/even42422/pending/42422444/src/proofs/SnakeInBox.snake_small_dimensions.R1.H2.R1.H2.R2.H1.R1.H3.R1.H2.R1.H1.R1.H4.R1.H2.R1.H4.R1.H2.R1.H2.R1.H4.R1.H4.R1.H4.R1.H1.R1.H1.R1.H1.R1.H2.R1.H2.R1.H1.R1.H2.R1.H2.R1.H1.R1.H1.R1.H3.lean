import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s21424 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900814488306286632) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 828750301493461000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 7305793449980110340134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3187075)) (node (node (lf 221195) (lf 1008900881645305900) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 666609716570521612) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 8781695128555888640080) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 10403111059) (lf 1116998268757737530) (lf 10403111059) (lf 10403111059)) (node (lf 105565935550622) (lf 7231871355800711905300) (lf 105565935550622) (lf 105565935550622)) (lf 15638225061) (lf 3539325)) (node (node (lf 8117414157133615939724) (lf 15033253984) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503794375) (lf 747685504979615776) (lf 15503794375) (lf 15503794375)) (lf 16040902862) (lf 13422878792))) (node (node (node (lf 1597575) (lf 1116992771199516712) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 828753600028393480) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 882798991359115306) (lf 7449862223) (lf 7449862223)) (lf 3162383)) (node (node (lf 112711552835717) (lf 1008911876090232884) (lf 112711552835717) (lf 112711552835717)) (node (lf 100067571941522) (lf 738667310608580620) (lf 100067571941522) (lf 100067571941522)) (lf 1843421) (lf 3162443)) (node (node (lf 954848892909928580) (lf 900825485704495168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197630113) (lf 7453367392674450538516) (lf 141300197630113) (lf 141300197630113)) (lf 61029808136231) (lf 1116978478555529244)) (node (node (lf 12819112095) (lf 104465953677374) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 8781532972581023940640) (lf 44535120437257) (lf 44535120437257)) (lf 974931) (lf 85765396955164))) (node (node (node (lf 4630683653) (lf 13690830888) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 882806691161735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1071953475720118320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3490077)) (node (node (lf 1302663) (lf 15033172020) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 882782498684698636) (lf 135802505339063) (lf 135802505339063)) (lf 1827023) (lf 3318163)) (node (node (lf 5972860937) (lf 112163608428616) (lf 5972860937) (lf 5972860937)) (node (lf 1613893) (lf 747680007421476886) (lf 1613893) (lf 1613893)) (lf 8781695141208057757862) (lf 94567328596012)) (node (node (lf 106113677910173) (lf 630578720528236552) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595131529) (lf 7231889378995314442276) (lf 128106595131529) (lf 128106595131529)) (lf 7986798647) (lf 10469408796))) (node (node (node (lf 319495) (lf 819749697295401004) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 8781587002582412951560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486509076) (lf 1044957171689521246) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3309867)) (node (node (lf 11879456909) (lf 7822338321638029361206) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 6125012668180596998164) (lf 136352328261814) (lf 136352328261814)) (lf 123709890896033) (lf 3252619)) (node (node (lf 1279039888305635348) (lf 116561923440716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13490495621) (lf 891795195497594902) (lf 13490495621) (lf 13490495621)) (lf 136355080093896) (lf 954863185889493046)) (node (node (lf 12013838499) (lf 5903633718300100444168) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 828755801064947750) (lf 44535388921925) (lf 44535388921925)) (lf 140754200477880) (lf 900805694495195164)))) (node (node (node (node (lf 286731) (lf 1116987273641295912) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 720650713075810312) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 7674737338654227218470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3350935)) (node (node (lf 1269899) (lf 11543593004) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 6051207673089068548108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5973385289) (lf 3506497)) (node (node (lf 1220629) (lf 1008918473160097850) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 747678907909849108) (lf 175926223028256) (lf 175926223028256)) (lf 15906709669) (lf 1105931)) (node (node (lf 2214846491) (lf 16643981418) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 7674638256163890004000) (lf 44535120453701) (lf 44535120453701)) (lf 16040902862) (lf 116557561544788))) (node (node (node (lf 1335443) (lf 126450682773544) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331913224) (lf 747672310840082440) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040730831) (lf 891813893100847152) (lf 16040730831) (lf 16040730831)) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 954873077803057204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461588500) (lf 828755799320117260) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101305045) (lf 3457357)) (node (node (lf 10256632915856606773254) (lf 8265096213702441074752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933327044768) (lf 7674755343157132083220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 135805726957799) (lf 105562176487464)) (node (node (lf 14966579355) (lf 1044949470611832912) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 936836689329520672) (lf 48933703852041) (lf 48933703852041)) (lf 679987) (lf 1008892084880736284))) (node (node (node (lf 11074084997) (lf 1117009263874179112) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1044936277747367944) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 909834889216999492) (lf 123709085524113) (lf 123709085524113)) (lf 3195173)) (node (node (lf 1187857) (lf 16643981364) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 8781695091172493295628) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018337) (lf 3490145)) (node (node (lf 1269787) (lf 8486511190180933402696) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 7305703369191469744150) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121032807) (lf 1035922481355735084)) (node (node (lf 123708011454621) (lf 6051198663690790535176) (lf 123708011454621) (lf 123708011454621)) (node (lf 8560226109437932765320) (lf 8560054952304818077732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2023655) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 7822320301741961707564) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 5682263784414951669772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295793812) (lf 8191246189211708604484) (lf 14295793812) (lf 14295793812)) (lf 3375413)) (node (node (lf 14026940553) (lf 112162400469046) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957909018) (lf 7010483405318030360596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1153045214564941984) (lf 3449251)) (node (node (lf 103914654638235) (lf 1035940071595622476) (lf 103914654638235) (lf 103914654638235)) (node (lf 14295801989) (lf 999881586957287446) (lf 14295801989) (lf 14295801989)) (lf 1941613) (lf 100064887128118)) (node (node (lf 15235080355) (lf 828744803935240200) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386436) (lf 792724799788285990) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 208915397509228) (lf 112160655638556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682724392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 6493992579054663139336) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465223) (lf 1071947978161979430) (lf 5436465223) (lf 5436465223)) (lf 3211529)) (node (node (lf 42334217805837) (lf 1008906378532012084) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 6051225687487578062860) (lf 105564995944592) (lf 105564995944592)) (lf 8120967257) (lf 3227973)) (node (node (lf 5704687637) (lf 1117009263874179130) (lf 5704687637) (lf 5704687637)) (node (lf 106115691389089) (lf 792714904183635988) (lf 106115691389089) (lf 106115691389089)) (lf 129757943185572) (lf 85771235524636)) (node (node (lf 2080595991) (lf 81372115566612) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 855785095008075808) (lf 48933703852103) (lf 48933703852103)) (lf 7449747505) (lf 15033524320))) (node (node (node (lf 1089541) (lf 1035933474257109032) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 765686709349597192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1071957878195994672) (lf 14966972615) (lf 14966972615)) (lf 3408153)) (node (node (lf 647215) (lf 1035940071326974004) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 828759097855049740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832803997) (lf 3244369)) (node (node (lf 2214780949) (lf 123158187999296) (lf 2214780949) (lf 2214780949)) (node (lf 5033730115) (lf 1044916484390453268) (lf 5033730115) (lf 5033730115)) (lf 128108608413863) (lf 136348502523944)) (node (node (lf 1318945) (lf 5682227753418909384712) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 1044923081460219936) (lf 114912455614661) (lf 114912455614661)) (lf 1859763) (lf 10469310492))) (node (node (node (lf 13221601413) (lf 15033172008) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 7674728314962298044424) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 108863999901766) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227943)) (node (node (lf 5435957261) (lf 1008906378532044854) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 6124994653782087483412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 10671595675) (lf 1035937872572366920) (lf 10671595675) (lf 10671595675)) (node (lf 13490495683) (lf 936849887629803542) (lf 13490495683) (lf 13490495683)) (lf 57731273269289) (lf 1116987274916986924)) (node (node (lf 1008911880453079184) (lf 7010429355525432049672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 8560081973902582349860) (lf 1663051) (lf 1663051)) (lf 13872496543863466164312) (lf 7822284264148849655836))) (node (node (node (lf 79174032212100) (lf 9150485875051465343020) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 6272559594774731063308) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 936857580050448454) (lf 14966907031) (lf 14966907031)) (lf 3506485)) (node (node (lf 7674638256168252833928) (lf 8486511180285328752694) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 8781370836397368541204) (lf 12684992669) (lf 12684992669)) (lf 7181492323) (lf 3187075)) (node (node (lf 88521223348365) (lf 136353133035596) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151028807) (lf 828753601236353050) (lf 56630151028807) (lf 56630151028807)) (lf 893005) (lf 126453166161978)) (node (node (lf 29140078370853) (lf 7674521149379438624776) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 882806693175001126) (lf 130306155323595) (lf 130306155323595)) (lf 1941725) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 918834384642424872) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 8560027915313891016712) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 792726998811541546) (lf 6375989323) (lf 6375989323)) (lf 3195149)) (node (node (lf 112709673787525) (lf 475188) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 6493974566855176880140) (lf 3557187603) (lf 3557187603)) (lf 14899970250) (lf 3260743)) (node (node (lf 85771907383428) (lf 16643981370) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557105825) (lf 101165002588180) (lf 106115557105825) (lf 106115557105825)) (lf 1892455) (lf 85771235573788)) (node (node (lf 6375596055) (lf 936836691678330912) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1071957877122252832) (lf 48933166964745) (lf 48933166964745)) (lf 1657385143260479536) (lf 15436177510))) (node (node (node (lf 1409392645) (lf 1117002666804314152) (lf 1409392645) (lf 1409392645)) (node (lf 11544125578) (lf 7453277314084833198088) (lf 11544125578) (lf 11544125578)) (node (lf 53331750395977) (lf 8191246178216592326704) (lf 53331750395977) (lf 53331750395977)) (lf 3195163)) (node (node (lf 1302673) (lf 1035944469373550644) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 882806691430170636) (lf 101717107957927) (lf 101717107957927)) (lf 1576312652513787934) (lf 3490133)) (node (node (lf 5972959255) (lf 8265060189303468556360) (lf 5972959255) (lf 5972959255)) (node (lf 15235326147) (lf 6272631657866327261206) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 94567060111404)) (node (node (lf 53328528777233) (lf 6272523563778688778248) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912455614601) (lf 7305658340891777351716) (lf 114912455614601) (lf 114912455614601)) (lf 958517) (lf 954848888547082268))) (node (node (node (lf 7231862348606289805445) (lf 868392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 8560181037701221892104) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1044946176573243466) (lf 48933972254741) (lf 48933972254741)) (lf 3424553)) (node (node (lf 5436088337) (lf 7527172402059630149686) (lf 5436088337) (lf 5436088337)) (node (lf 12886417590) (lf 7010438369321756573716) (lf 12886417590) (lf 12886417590)) (lf 123710025212065) (lf 3457393)) (node (node (lf 18143888236565) (lf 8265096220299510841420) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 855766398478565398) (lf 117111747322053) (lf 117111747322053)) (lf 16712016103) (lf 116557292929076)) (node (node (lf 2885984291) (lf 7674512142180183867400) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 936838888352776228) (lf 13893214411) (lf 13893214411)) (lf 141303956300009) (lf 7527172387765978988572))) (node (node (node (lf 109960827576454) (lf 8265096202707324796972) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468971) (lf 7231790286609372577804) (lf 7449468971) (lf 7449468971)) (node (lf 14899789974) (lf 1044943972181147718) (lf 14899789974) (lf 14899789974)) (lf 3359035)) (node (node (lf 1812127763) (lf 12214681654) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 7674584206371291693076) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363) (lf 3416479)) (node (node (lf 103914386137229) (lf 14227947604) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106405347334) (lf 6493992592248802672672) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1941677) (lf 900825487919087680)) (node (node (lf 11611185285) (lf 693629115311538184) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323589) (lf 101166210547750) (lf 130306155323589) (lf 130306155323589)) (lf 17249018081) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 918828887084204072) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 7231844327605877866504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 7674728331454972461094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3195139)) (node (node (lf 352267) (lf 9150593961442522431532) (lf 352267) (lf 352267)) (node (lf 3288703017) (lf 8191020978444014092300) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769429) (lf 1044957166320730200) (lf 66526963769429) (lf 66526963769429)) (lf 3408193)) (node (node (lf 12013723795) (lf 12885426234) (lf 12013723795) (lf 12013723795)) (node (lf 12819284126) (lf 7305658332095684329492) (lf 12819284126) (lf 12819284126)) (lf 15906660549) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 136354475212896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503777987) (lf 828759099197227040) (lf 15503777987) (lf 15503777987)) (lf 1958118) (lf 112159515033676))) (node (node (node (lf 1204363) (lf 12214255656) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 7231871349203642138632) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 8781695107665167712298) (lf 14027448523) (lf 14027448523)) (lf 3211535)) (node (node (lf 112711552966797) (lf 1116998268757737524) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 8560027917512914272268) (lf 29140480991253) (lf 29140480991253)) (lf 1810645) (lf 3195211)) (node (node (lf 116558702747780) (lf 9150485886046581620800) (lf 116558702747780) (lf 116558702747780)) (node (lf 7121298999747529801888) (lf 7674728321559367811092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 108203214782563847118798886) (lf 94567060045864)) (node (node (lf 14966595743) (lf 114361558278224) (lf 14966595743) (lf 14966595743)) (node (lf 48933166948361) (lf 891800693055733792) (lf 48933166948361) (lf 48933166948361)) (lf 974899) (lf 819740897712603164))) (node (node (node (lf 4630814725) (lf 1008922871206674472) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 891813890416492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 8781695110963702595632) (lf 123709085573321) (lf 123709085573321)) (lf 3522845)) (node (node (lf 1695879) (lf 15435874356) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 7674737324360576057356) (lf 101717107859607) (lf 101717107859607)) (lf 1826975) (lf 3342687)) (node (node (lf 5972959241) (lf 8486457146985404858440) (lf 5972959241) (lf 5972959241)) (node (lf 46734412161093) (lf 6494019608349008805910) (lf 46734412161093) (lf 46734412161093)) (lf 9076843046387410583718) (lf 954857688062918700)) (node (node (lf 123705863954589) (lf 5534689829625983565832) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035209) (lf 7305676355290286866468) (lf 128107132035209) (lf 128107132035209)) (lf 16712130791) (lf 819740897981153308))) (node (node (node (lf 581639) (lf 1116987273641410604) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1044909887320686600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330671253) (lf 1071984267011932264) (lf 121510330671253) (lf 121510330671253)) (lf 3457325)) (node (node (lf 14026940557) (lf 8265060179407863906358) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 6051252713483388846100) (lf 16644571321) (lf 16644571321)) (lf 141302345375905) (lf 3375481)) (node (node (lf 1279039888305635340) (lf 8486511192379956658252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295867589) (lf 8191246163922941165590) (lf 14295867589) (lf 14295867589)) (lf 61030076604459) (lf 1008906381418037302)) (node (node (lf 15235063971) (lf 6051207670890045292552) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 828759099599880230) (lf 44535388921869) (lf 44535388921869)) (lf 136905708339384) (lf 109961632350236)))) (node (node (node (node (lf 548875) (lf 11543085096) (lf 548875) (lf 548875)) (node (lf 100066766635142) (lf 8560009900915381501960) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854109071898083468) (lf 891803991590617126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3482023)) (node (node (lf 1400971) (lf 136350985551916) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 6272568601973985820684) (lf 106114751766673) (lf 106114751766673)) (lf 8120901717) (lf 3522881)) (node (node (lf 29139004465171) (lf 112157300195386) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926222913568) (lf 8191102047635353419796) (lf 175926222913568) (lf 175926222913568)) (lf 15637979301) (lf 85771235426332)) (node (node (lf 2214846487) (lf 936825696159399948) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 792721501253402656) (lf 48933166964805) (lf 48933166964805)) (lf 16040902862) (lf 1117009264881107028))) (node (node (node (lf 1597587) (lf 7114014760) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8560036922513145774088) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 936849889374634032) (lf 13893198023) (lf 13893198023)) (lf 3326223)) (node (node (lf 7527046286980976582794) (lf 1008916274136809524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 7305676342096147333132) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3490125)) (node (node (lf 10671546515) (lf 9150539929242110165056) (lf 10671546515) (lf 10671546515)) (node (lf 9445602263833815416992) (lf 909808494495481876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407277777095) (lf 116557561364520)) (node (node (lf 12819095703) (lf 130850138996824) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 8560226086891635212320) (lf 57729796874249) (lf 57729796874249)) (lf 111830139851395718072385586) (lf 1035913683047612444))) (node (node (node (lf 13221568645) (lf 14227767336) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 1071957875511640072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322191048) (lf 936856486981271620) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227941)) (node (node (lf 1140957193) (lf 864791188308705334) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 5682272796012252938260) (lf 135801968320663) (lf 135801968320663)) (lf 53332689952801) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 1008916274808094792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953868503918561476612) (lf 7674638250666331865110) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7047274569) (lf 94567060553772)) (node (node (lf 864779649745649808) (lf 6124985639985762959368) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044945627757707400) (lf 828759099465662500) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577781943) (lf 1116978477548388380))) (node (node (node (lf 1630343) (lf 8265042159511796252716) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 5903624713299868942348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960574849172) (lf 909834882774548548) (lf 120960574849172) (lf 120960574849172)) (lf 3391797)) (node (node (lf 11879587985) (lf 8265096208204882935862) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 7674566191972782178324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1153045214564843680) (lf 3473785)) (node (node (lf 121506840682651) (lf 126457528238156) (lf 121506840682651) (lf 121506840682651)) (node (lf 7822338331541218279556) (lf 1044917583902081046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 893035) (lf 1116992772206690358)) (node (node (lf 12013887651) (lf 7010438362724686807048) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 8560081975002093977638) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2105581) (lf 8486457122796149047324)))) (node (node (node (node (lf 1106053) (lf 136347495333928) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 828752500516749320) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 8781695105466144456742) (lf 6376005711) (lf 6376005711)) (lf 3227913)) (node (node (lf 80999653353768227677749252) (lf 1116992771199516724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352016) (lf 6125012663782550487052) (lf 12886352016) (lf 12886352016)) (lf 8120901705) (lf 3162439)) (node (node (lf 46732801187861) (lf 14227767354) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691323553) (lf 8560081965106489327636) (lf 106115691323553) (lf 106115691323553)) (lf 127558517031076) (lf 819740903148535836)) (node (node (lf 4228112411) (lf 101165137092630) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 936849888300892192) (lf 57729796874311) (lf 57729796874311)) (lf 7315726417) (lf 126453166194790))) (node (node (node (lf 872488965) (lf 1116998268757737512) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 828759097586614280) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 882802289893998640) (lf 16040714439) (lf 16040714439)) (lf 3424537)) (node (node (lf 81605370723245044590002182) (lf 1117004865827602484) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 7305703363693911605260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832738461) (lf 3342673)) (node (node (lf 1543675913) (lf 126456722931776) (lf 1543675913) (lf 1543675913)) (node (lf 5033746499) (lf 1071938082557329428) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 136348770959400)) (node (node (lf 2214830097) (lf 5903588682303826657288) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 8781695102167609573408) (lf 128106595147973) (lf 128106595147973)) (lf 16510632114) (lf 774704901304713244))) (node (node (node (lf 11074183301) (lf 126450951569448) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 882780299661443080) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229187940496) (lf 1044943977549987910) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260711)) (node (node (lf 3288473609) (lf 1116992771199549494) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 6272568606372032331796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457250336) (lf 3506539)) (node (node (lf 10537361555) (lf 126457259802696) (lf 10537361555) (lf 10537361555)) (node (lf 117111747289283) (lf 101165136805910) (lf 117111747289283) (lf 117111747289283)) (lf 8121032777) (lf 11543830572)) (node (node (lf 1008911880453062800) (lf 7231790284410349322248) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175202411205714526218) (lf 936849888569327652) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1693419988264583272) (lf 8486367050803601473564))) (node (node (node (lf 900799099506311300) (lf 109962706092076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 6493920523659648335884) (lf 7449485359) (lf 7449485359)) (node (lf 16577716375) (lf 8191291226307494019142) (lf 16577716375) (lf 16577716375)) (lf 3522869)) (node (node (lf 1204243) (lf 1008906379203444790) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 6125057704176870785044) (lf 1564735) (lf 1564735)) (lf 1892579) (lf 3219847)) (node (node (lf 103914654638229) (lf 8486511196778003169364) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027628456416746422278) (lf 101165405241370) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 892973) (lf 9329000506)) (node (node (lf 88253503491431971867082756) (lf 675614716802023432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 891813892429758502) (lf 114912724082829) (lf 114912724082829)) (lf 1941693) (lf 8486511165991677591580)))) (node (node (node (node (lf 1597573) (lf 954863182198259752) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 8781388844198808289288) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 8560081977201117233194) (lf 7449731147) (lf 7449731147)) (lf 3244301)) (node (node (lf 95118293082253) (lf 900825483422728244) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 7231844329804901122060) (lf 3959873587) (lf 3959873587)) (lf 14899970202) (lf 3293511)) (node (node (lf 954848892909928580) (lf 7822320312737077985344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288670369) (lf 1044936278552674324) (lf 106115288670369) (lf 106115288670369)) (lf 61029942616135) (lf 954848891969896476)) (node (node (lf 6375858207) (lf 101166479269930) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 7305793446681575456800) (lf 57729259986953) (lf 57729259986953)) (lf 1657385142991847472) (lf 136348770959466))) (node (node (node (lf 2483134469) (lf 13422362664) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 792708307113869320) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436448841) (lf 936845485422542896) (lf 5436448841) (lf 5436448841)) (lf 3277083)) (node (node (lf 1695889) (lf 116555346772020) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 909828289194442764) (lf 101717107957911) (lf 101717107957911)) (lf 1576312652513787934) (lf 3539285)) (node (node (lf 5972877321) (lf 8486421118188385828936) (lf 5972877321) (lf 5972877321)) (node (lf 13624729795) (lf 6493992586751244533782) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 94567328546860)) (node (node (lf 53330676293661) (lf 6493884492663606050824) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147913) (lf 747687704002871332) (lf 128106595147913) (lf 128106595147913)) (lf 2023543) (lf 1035913683047710748))) (node (node (node (lf 1105927) (lf 16643981352) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 909801897425715208) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623812) (lf 114361558040656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3457321)) (node (node (lf 5436219409) (lf 8265042165009354391606) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 7305586274501646270484) (lf 136352328261814) (lf 136352328261814)) (lf 141302345490641) (lf 3482023)) (node (node (lf 18143888236557) (lf 8486457149184428113996) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758963909) (lf 7305793441184017317910) (lf 13758963909) (lf 13758963909)) (lf 15638257865) (lf 116557561364532)) (node (node (lf 2886000675) (lf 666607517547266056) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 999889283538681892) (lf 13758980291) (lf 13758980291)) (lf 141303956185273) (lf 7822320292945868685340))) (node (node (node (lf 109960827576452) (lf 954857686116761644) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 7305577262904345001996) (lf 4228243495) (lf 4228243495)) (node (lf 16510599318) (lf 999913472794493008) (lf 16510599318) (lf 16510599318)) (lf 3391803)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550622) (lf 738671708655091732) (lf 105565935550622) (lf 105565935550622)) (lf 15504007331) (lf 3441021)) (node (node (lf 6936696433977169445004) (lf 136353669906516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 738678305724858400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906480301) (lf 12886007872)) (node (node (lf 94569074278532) (lf 6051252706886319079432) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724033677) (lf 999900283486847014) (lf 114912724033677) (lf 114912724033677)) (lf 17249018049) (lf 126454307012636))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791272) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 7305631303900850290696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707800064226900869260) (lf 882796792335859750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3252619)) (node (node (lf 614411) (lf 123156845821996) (lf 614411) (lf 614411)) (node (lf 4362477613) (lf 8559955859918876213260) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 1071984262045827160) (lf 6510288981) (lf 6510288981)) (lf 3440961)) (node (node (lf 12013756563) (lf 1008916274136809530) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 7453232284685629177876) (lf 1581121) (lf 1581121)) (lf 15235326117) (lf 94567060045835)) (node (node (lf 8117414157133615890572) (lf 15435907174) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 7231916398394055458848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040902862) (lf 1008922873824018516))) (node (node (node (lf 1335435) (lf 112155286781992) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 7305658325498614562824) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448519) (lf 855785096081817648) (lf 14027448519) (lf 14027448519)) (lf 3244303)) (node (node (lf 6346382602072256233604) (lf 12885426228) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461703204) (lf 6272640659568023879692) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1810637) (lf 3244363)) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545760) (lf 882786896731209748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 108203214755541699262988326) (lf 94567328481320)) (node (node (lf 10671579287) (lf 114361558327376) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 8560181050895361425440) (lf 57729259970569) (lf 57729259970569)) (lf 1007699) (lf 864776894657396764))) (node (node (node (lf 9463472261) (lf 1035944469373550632) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 936849886690279432) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 104465953390654) (lf 123709085556937) (lf 123709085556937)) (lf 3178785)) (node (node (lf 1695903) (lf 136347495776308) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 999876089399148556) (lf 135802102669479) (lf 135802102669479)) (lf 1843297) (lf 3408225)) (node (node (lf 1261025489326342152) (lf 954873079279550536) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 97926090784102505085681668) (lf 828759098526138390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870068535266164902) (lf 954857688331354156)) (node (node (lf 106113677893777) (lf 5682263782215928414216) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044949476249747652) (lf 7674611236765148987428) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2040055) (lf 7822239228152575868956))) (node (node (node (lf 1122439) (lf 9150449846254446313516) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 8781695088973470040072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14765695172) (lf 7674737355146901635140) (lf 14765695172) (lf 14765695172)) (lf 3178801)) (node (node (lf 10805715081) (lf 918834386655871030) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 6125039689778361270292) (lf 34638576050203) (lf 34638576050203)) (lf 1153045214564942032) (lf 3408249)) (node (node (lf 1279039888305586188) (lf 9150593979034708475980) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 8560181045397803286550) (lf 117111747289221) (lf 117111747289221)) (lf 109412288176133265261609034) (lf 1035927978913873974)) (node (node (lf 11476983971) (lf 6124994647185017716744) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 7305703377987562766374) (lf 42336231399437) (lf 42336231399437)) (lf 1007723) (lf 918820093004709916)))) (node (node (node (node (lf 286739) (lf 100059182432296) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 6125057697579801018376) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 936839987864404006) (lf 1695823) (lf 1695823)) (lf 3514795)) (node (node (lf 1663115) (lf 918834384642424884) (lf 1663115) (lf 1663115)) (node (lf 12886352044) (lf 6493929530858903093260) (lf 12886352044) (lf 12886352044)) (lf 66526963769417) (lf 3547567)) (node (node (lf 3557007381) (lf 13690830906) (lf 3557007381) (lf 3557007381)) (node (lf 106115691421881) (lf 6494019607249497178132) (lf 106115691421881) (lf 106115691421881)) (lf 15906414757) (lf 774704906874748956)) (node (node (lf 4228128799) (lf 720657312494387220) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 8560081971703559094304) (lf 57729259987013) (lf 57729259987013)) (lf 7449944145) (lf 1117015861950873696))) (node (node (node (lf 1597603) (lf 136347495383080) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8781397851398063046664) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 101166881636400) (lf 14966972619) (lf 14966972619)) (lf 3227927)) (node (node (lf 7527046286980775231620) (lf 1035937872303685684) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 765688908372852748) (lf 34638307581975) (lf 34638307581975)) (lf 15101304989) (lf 3178833)) (node (node (lf 12282159251) (lf 116561118134336) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 936830092259754004) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 123154362794024)) (node (node (lf 14966579351) (lf 5460866824533992112136) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 8781587015776552484896) (lf 57730333745161) (lf 57730333745161)) (lf 2023651) (lf 85769020833820))) (node (node (node (lf 10000375941) (lf 1035951066443415592) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 855758701897170952) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 941365585509941392) (lf 107764488273988) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162407)) (node (node (lf 2214731789) (lf 900819985864540214) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 5903633724897170210836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287299617) (lf 3457383)) (node (node (lf 10404098780955983101962) (lf 9150593976835685220424) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11953868503918762827780) (lf 792716003695263766) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7047274537) (lf 94567328989228)) (node (node (lf 1008894837821505680) (lf 6493920521460625080328) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044949476249747592) (lf 7305703376888051138596) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2023607) (lf 10469457948))) (node (node (node (lf 4899282953) (lf 8486403088396713525292) (lf 4899282953) (lf 4899282953)) (node (lf 3288719403) (lf 6051198665889813790732) (lf 3288719403) (lf 3288719403)) (node (lf 120960574849172) (lf 936856480538820676) (lf 120960574849172) (lf 120960574849172)) (lf 3424565)) (node (node (lf 14027071633) (lf 954863183674900534) (lf 14027071633) (lf 14027071633)) (node (lf 12953559213) (lf 720657310145576980) (lf 12953559213) (lf 12953559213)) (lf 1153045214430625952) (lf 3506553)) (node (node (lf 86322065875085) (lf 1117004865827848268) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 6051252716781923729434) (lf 1630279) (lf 1630279)) (lf 7315742797) (lf 12214919222)) (node (node (lf 15235113123) (lf 7231799291609604079624) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531337228) (lf 8781442903887011250214) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2105565) (lf 954848890023739420)))) (node (node (node (node (lf 1138821) (lf 426024) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 7305649318299359805448) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 828759099868315690) (lf 7449747535) (lf 7449747535)) (lf 3326217)) (node (node (lf 81000833945388945089052676) (lf 12214255668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 6051252709085342334988) (lf 3691421747) (lf 3691421747)) (lf 14967087307) (lf 3211591)) (node (node (lf 117108525670547) (lf 15033172026) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557171377) (lf 8781442893991406600212) (lf 106115557171377) (lf 106115557171377)) (lf 129757540286628) (lf 819740903416971292)) (node (node (lf 6375596059) (lf 765696606900404250) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 101165807894560) (lf 44535120453641) (lf 44535120453641)) (lf 7047094321) (lf 1117019160485757030))) (node (node (node (lf 2483101701) (lf 12885426216) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 7010555456314998652936) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 7674737344151785357360) (lf 16040845519) (lf 16040845519)) (lf 3490073)) (node (node (lf 1187979) (lf 13690830900) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503480342) (lf 792710506137124876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1826911) (lf 3391829)) (node (node (lf 5972877333) (lf 12885770304) (lf 5972877333) (lf 5972877333)) (node (lf 13356277955) (lf 828750302432985110) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 1105960)) (node (node (lf 4362346525) (lf 6051162634893771505672) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 6494001601647080685604) (lf 110514274869385) (lf 110514274869385)) (lf 991349) (lf 7822194192156302082076))) (node (node (node (lf 13221666949) (lf 15435874344) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 7674737322161552801800) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 1071965575314260038) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 5435957257) (lf 12214288438) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 6493929535256949604372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401054597152) (lf 3285391)) (node (node (lf 711654513434574986) (lf 13422641224) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13758931139) (lf 1044936278686892054) (lf 13758931139) (lf 13758931139)) (lf 8121032745) (lf 100064886702132)) (node (node (lf 1335331) (lf 7305577260705321746440) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 101166076330020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1693419988264583256) (lf 9150449837458353291292))) (node (node (node (lf 900799099506311300) (lf 918828889097732140) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 828743704692031500) (lf 3154468903) (lf 3154468903)) (node (lf 16577519767) (lf 8560226107782356140102) (lf 16577519767) (lf 16577519767)) (lf 3359031)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 6272631656766815633428) (lf 35738356244535) (lf 35738356244535)) (lf 1859779) (lf 3375485)) (node (node (lf 121506840682645) (lf 123159530176596) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 1044936278955327514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315497005) (lf 136348770959418)) (node (node (lf 10773096719422698307588) (lf 5903651732698609958920) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713566560397) (lf 909828290939273254) (lf 112713566560397) (lf 112713566560397)) (lf 1810621) (lf 1008892085552283676)))) (node (node (node (node (lf 1204359) (lf 1035927976698888232) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 6272640657369000624136) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 1044936280029069354) (lf 6375989319) (lf 6375989319)) (lf 3293453)) (node (node (lf 112711552868493) (lf 918839882200645684) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 720652912099065868) (lf 12282388643) (lf 12282388643)) (lf 14765605018) (lf 3342663)) (node (node (lf 116558702747794) (lf 8265042170506912530496) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197695665) (lf 1071957876316946452) (lf 141300197695665) (lf 141300197695665)) (lf 61029942616103) (lf 954848892238331932)) (node (node (lf 10805829787) (lf 101166881873968) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852101) (lf 7674728328156437577760) (lf 48933703852101) (lf 48933703852101)) (lf 1657384043480219696) (lf 16644104312))) (node (node (node (lf 4630618117) (lf 112157300195368) (lf 4630618117) (lf 4630618117)) (node (lf 11476942986) (lf 8560081958509419560968) (lf 11476942986) (lf 11476942986)) (node (lf 6510223437) (lf 999895880608448560) (lf 6510223437) (lf 6510223437)) (lf 3293467)) (node (node (lf 1302667) (lf 1117009263874179124) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 936849886958714892) (lf 105015777091751) (lf 105015777091751)) (lf 192420910841886) (lf 3162463)) (node (node (lf 2214764553) (lf 918844282260521032) (lf 2214764553) (lf 2214764553)) (node (lf 15235342531) (lf 738672808166719510) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 819749699241558060)) (node (node (lf 6510092321) (lf 7305541231908302716936) (lf 6510092321) (lf 6510092321)) (node (lf 128107132035269) (lf 8560036937906308562980) (lf 128107132035269) (lf 128107132035269)) (lf 8121147495) (lf 85769020932124))) (node (node (node (lf 73735) (lf 954857684640104492) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 936823495189987336) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623764) (lf 1044949475108126800) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195179)) (node (node (lf 9731940489) (lf 900819988146356278) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 675621313871790100) (lf 136352328261814) (lf 136352328261814)) (lf 123710025113761) (lf 3506545)) (node (node (lf 15944730714125) (lf 954875278302806092) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 882787996242837526) (lf 112713432342661) (lf 112713432342661)) (lf 136904835915977) (lf 136348770959412)) (node (node (lf 11208532131) (lf 8191020976244990836744) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 8781695104366632828964) (lf 927853687049044106) (lf 927853687049044106)) (lf 140754200477928) (lf 8265042150715703230492))) (node (node (node (lf 1138699) (lf 9150539918246993887276) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 7453151215494289850380) (lf 7449468967) (lf 7449468967)) (node (lf 16510402710) (lf 1044949469739286608) (lf 16510402710) (lf 16510402710)) (lf 3473723)) (node (node (lf 10403094675) (lf 900825483422728250) (lf 10403094675) (lf 10403094675)) (node (lf 12886466742) (lf 6494001592850987663380) (lf 12886466742) (lf 12886466742)) (lf 15906709731) (lf 3473789)) (node (node (lf 8117288054694580748428) (lf 9150621011627589025888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512067) (lf 6494001599448057430048) (lf 13490512067) (lf 13490512067)) (lf 1957999) (lf 12885426187)) (node (node (lf 1368103) (lf 6125039683181291503624) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1044936279760633894) (lf 130306155323533) (lf 130306155323533)) (lf 17248821441) (lf 10469851164))))) (node (node (node (node (node (lf 155659) (lf 94565113888808) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 7674566185375712411656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 8781532975879558823974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3318163)) (node (node (lf 1155211) (lf 1116987273641803820) (lf 1155211) (lf 1155211)) (node (lf 4362477609) (lf 8781316788803793485836) (lf 4362477609) (lf 4362477609)) (lf 66526426865737) (lf 3473729)) (node (node (lf 801725406134829203) (lf 13422362682) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 35738356162593) (lf 7674593213570546450452) (lf 35738356162593) (lf 35738356162593)) (lf 15906709701) (lf 105562176487435)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7305703374689027883040) (lf 1646665) (lf 1646665)) (lf 1958094) (lf 1008922874092453972))) (node (node (node (lf 1597579) (lf 123151745237032) (lf 1597579) (lf 1597579)) (node (lf 10920940892388331929608) (lf 7674593206973476683784) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966989007) (lf 882806693846089776) (lf 14966989007) (lf 14966989007)) (lf 3260687)) (node (node (lf 7526974222789667537028) (lf 918844280247222324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461703188) (lf 828753600296828940) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1810589) (lf 3391821)) (node (node (lf 3691241495) (lf 8265060184905422045248) (lf 3691241495) (lf 3691241495)) (node (lf 9445602264933595480224) (lf 891794095985967124) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 128108608643271) (lf 9328607272)) (node (node (lf 12819095707) (lf 114357464399952) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 8781541979780278698016) (lf 57730333810761) (lf 57730333810761)) (lf 1007667) (lf 954848888546983964))) (node (node (node (lf 10000343173) (lf 116555346772008) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 101164197281800) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724066449) (lf 1044939579503476798) (lf 114912724066449) (lf 114912724066449)) (lf 3277089)) (node (node (lf 927828394321723526) (lf 868404) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642841239) (lf 1071933684510818316) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018385) (lf 3440993)) (node (node (lf 1261056276323008520) (lf 116561655005256) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11953832472922519257092) (lf 7231916392896497319958) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1908841) (lf 1008900883859898412)) (node (node (lf 123705863938193) (lf 5903624711100845686792) (lf 123705863938193) (lf 123705863938193)) (node (lf 936859236700815496) (lf 765702102512386084) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712130743) (lf 819740901202378780))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 5534689831825006821388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14765695124) (lf 891820484265033796) (lf 14765695124) (lf 14765695124)) (lf 3309873)) (node (node (lf 11879456905) (lf 9150503894947532996662) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 6493974571253223391252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1013431976714698912) (lf 3424633)) (node (node (lf 88521223397525) (lf 123158993305676) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931077) (lf 936831191771381782) (lf 13758931077) (lf 13758931077)) (lf 109412288176133265261609002) (lf 100064618692662)) (node (node (lf 12013854883) (lf 6493929528659879837704) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 7453277330577507614758) (lf 44535388872717) (lf 44535388872717)) (lf 1007675) (lf 9150503880653881835548)))) (node (node (node (node (lf 548899) (lf 116553870114856) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 6272631650169745866760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 999890383050309670) (lf 5436465227) (lf 5436465227)) (lf 3178761)) (node (node (lf 1155085) (lf 954863182198259764) (lf 1155085) (lf 1155085)) (node (lf 11879678096) (lf 675616915825278988) (lf 11879678096) (lf 11879678096)) (lf 6510288969) (lf 3195205)) (node (node (lf 5704491029) (lf 116555346772026) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 828755799856988180) (lf 106115691389105) (lf 106115691389105)) (lf 129757943185604) (lf 85770967089180)) (node (node (lf 6375612447) (lf 101165002874900) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 8781442900588476366880) (lf 40136939708425) (lf 40136939708425)) (lf 7449944113) (lf 15033491552))) (node (node (node (lf 7158066364012550996100) (lf 1008911876090232872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 6494019600652427411464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1044936280431722544) (lf 16040714443) (lf 16040714443)) (lf 3277079)) (node (node (lf 647199) (lf 13422362676) (lf 647199) (lf 647199)) (node (lf 11437260579116744491030) (lf 8560054939110678544396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832804045) (lf 3211601)) (node (node (lf 819742003734659206) (lf 9150593972437638709312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 999880487445659668) (lf 4765294659) (lf 4765294659)) (lf 135805324288199) (lf 9329000488)) (node (node (lf 14966841503) (lf 5534653800828964536328) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485861384) (lf 999887084515426336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2023603) (lf 1116978477548240924))) (node (node (node (lf 11074117765) (lf 1117015860944044072) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 7305793433487435923464) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322190992) (lf 1044942878038360132) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211559)) (node (node (lf 3288473613) (lf 954863182198292534) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 6051207677487115059220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457315920) (lf 3441003)) (node (node (lf 10404224882845061103626) (lf 123158724870216) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111478853827) (lf 855785094336987158) (lf 117111478853827) (lf 117111478853827)) (lf 66527500754985) (lf 1116987274648551468)) (node (node (lf 1008911880453079196) (lf 828743704423596040) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044949476249731208) (lf 792723700276658212) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2039929) (lf 7379562406379015110684))) (node (node (node (lf 79791760605864921497911300) (lf 900814490588217388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 6124985642184786214924) (lf 3288719399) (lf 3288719399)) (node (lf 16577716423) (lf 999906875724726340) (lf 16577716423) (lf 16577716423)) (lf 3473717)) (node (node (lf 14027202705) (lf 116560447045686) (lf 14027202705) (lf 14027202705)) (node (lf 12953559197) (lf 8560009907512451268628) (lf 12953559197) (lf 12953559197)) (lf 1859683) (lf 3539321)) (node (node (lf 103914386186389) (lf 13691076684) (lf 103914386186389) (lf 103914386186389)) (node (lf 56629748359235) (lf 6125039693076896153626) (lf 56629748359235) (lf 56629748359235)) (lf 7315742765) (lf 112159514787898)) (node (node (lf 1351717) (lf 7305586267904576503816) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 855785095410728998) (lf 114912724082885) (lf 114912724082885)) (lf 2105533) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204357) (lf 100059450884136) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 738665111585325064) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 7305703380186586021930) (lf 5302214727) (lf 5302214727)) (lf 3178765)) (node (node (lf 81000834017446539126980612) (lf 136347495383092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 6125039685380314759180) (lf 3959857203) (lf 3959857203)) (lf 14966939803) (lf 3227975)) (node (node (lf 117108525670533) (lf 868410) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171361) (lf 936849887495585812) (lf 106115557171361) (lf 106115557171361)) (lf 129757942939812) (lf 85770967138332)) (node (node (lf 4228112407) (lf 101165405528090) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 1044936279357980704) (lf 57730333745223) (lf 57730333745223)) (lf 1657385143260479568) (lf 15435874315))) (node (node (node (lf 4630585349) (lf 1008916274136809512) (lf 4630585349) (lf 4630585349)) (node (lf 94569476931722) (lf 7305703361494888349704) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 891809489148756016) (lf 1712209) (lf 1712209)) (lf 3162395)) (node (node (lf 1187975) (lf 1008922871206674484) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 8560081960708442816524) (lf 105015777091763) (lf 105015777091763)) (lf 1576312652513787934) (lf 3424597)) (node (node (lf 2214780937) (lf 136352327729216) (lf 2214780937) (lf 2214780937)) (node (lf 13624713411) (lf 720658409657204758) (lf 13624713411) (lf 13624713411)) (lf 135805726941351) (lf 1138728)) (node (node (lf 6509830173) (lf 6124949611188743929864) (lf 6509830173) (lf 6509830173)) (node (lf 128107132035271) (lf 828753601907441700) (lf 128107132035271) (lf 128107132035271)) (lf 958549) (lf 900805692213329948))) (node (node (node (lf 13221798021) (lf 136347495776296) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 891787498916200456) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 936859785516154954) (lf 48933972369429) (lf 48933972369429)) (lf 3326247)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 828744804740546580) (lf 136902151184567) (lf 136902151184567)) (lf 123710025212113) (lf 3408241)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 1071957876451164182) (lf 14295802051) (lf 14295802051)) (lf 7047028777) (lf 109960491499572)) (node (node (lf 2617548835) (lf 7453151213295266594824) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094859710474) (lf 1044936279626416164) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1693419988130267224) (lf 105563585773596))) (node (node (node (lf 109960357789828) (lf 9150503889449974857772) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 7010429357724455305228) (lf 4228243499) (lf 4228243499)) (node (lf 16510599366) (lf 999907975236354118) (lf 16510599366) (lf 16510599366)) (lf 3473719)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 6493992585651732906004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1859747) (lf 3391869)) (node (node (lf 103914654638221) (lf 126458065109076) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736542807803314182) (lf 6125057710773940551712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941709) (lf 1138746)) (node (node (lf 11611185315) (lf 6493947543058389352456) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301381) (lf 936849888703545382) (lf 121510062301381) (lf 121510062301381)) (lf 140753327849660) (lf 9150593952646429409308)))) (node (node (node (node (lf 1335431) (lf 100062672109608) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 6494001586253917896712) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 1071957877793341482) (lf 7449731143) (lf 7449731143)) (lf 3326221)) (node (node (lf 95118293049477) (lf 954868679756480564) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 7305649320498383061004) (lf 12282388627) (lf 12282388627)) (lf 14899822746) (lf 3408201)) (node (node (lf 116558232961156) (lf 8486403099391829803072) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197695649) (lf 855765298966937620) (lf 141300197695649) (lf 141300197695649)) (lf 57731273252903) (lf 85771235967004)) (node (node (lf 10805829783) (lf 101166881923120) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 882793493800976416) (lf 57729796874309) (lf 57729796874309)) (lf 1007735) (lf 16644137080))) (node (node (node (lf 2483200005) (lf 1117004865827602472) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 855785093397463048) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 1044931877553242160) (lf 6510223433) (lf 6510223433)) (lf 3440925)) (node (node (lf 1695883) (lf 14227767348) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1044936278015803404) (lf 105015777091735) (lf 105015777091735)) (lf 1843423) (lf 3277151)) (node (node (lf 5972959253) (lf 9150503904843137646664) (lf 5972959253) (lf 5972959253)) (node (lf 15235375299) (lf 828753600967917590) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266394278) (lf 819749699509993516)) (node (node (lf 87046201075363972919820304) (lf 7453115184498247565320) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455598217) (lf 8781397866791225835556) (lf 114912455598217) (lf 114912455598217)) (lf 8121147447) (lf 1116978477548339228))) (node (node (node (lf 188423) (lf 1116987273641361452) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 8560226073697495678984) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 127555697705048) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260715)) (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (node (lf 16644513974) (lf 6051225691885624573972) (lf 16644513974) (lf 16644513974)) (lf 141302345490593) (lf 3391859)) (node (node (lf 18143888187405) (lf 9150539935839179931724) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295834821) (lf 7674737329858134196246) (lf 14295834821) (lf 14295834821)) (lf 16712016073) (lf 100064886734902)) (node (node (lf 11476967587) (lf 8781316786604770230280) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 6494019617145101828134) (lf 1679437) (lf 1679437)) (lf 1153058410315186360) (lf 8486403079600620503068))) (node (node (node (lf 106507) (lf 116559775957036) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 7674512144379207122956) (lf 7449600047) (lf 7449600047)) (node (lf 135254830006422) (lf 1071971067906162768) (lf 135254830006422) (lf 135254830006422)) (lf 3309887)) (node (node (lf 12013707411) (lf 105560230330426) (lf 12013707411) (lf 12013707411)) (node (lf 12886466718) (lf 828753600833699860) (lf 12886466718) (lf 12886466718)) (lf 15638225093) (lf 3506557)) (node (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893181639) (lf 828753601639006240) (lf 13893181639) (lf 13893181639)) (lf 7449960551) (lf 1008916277022687304)) (node (node (lf 56628540153895) (lf 6493974564656153624584) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1071957877524906022) (lf 121509793800333) (lf 121509793800333)) (lf 141303889002688) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p21424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a350c6f11a791a3637886a08d171a3434546738d1a19ca321c68d0c851b2636586c88d731b2c35c46ab8d961aaa320c6cb0c811b3636d86d08d871b6c36646a98db61aa2340c6810d851ace34086b28d7f1b5435f46478daa191a008c6f300211a3e379868e8c931bcc32445e98e0217a237ec6ff0bd11bde37b85e88df71bf42f446038df617a2008c603002133ee0308cfa9a5716e46954d718b8a178211bc08b046d332e0298cca994f03b465340ad810e02b2054c0870151082e034820a87bb02341ee420f80d2083a106c069041908460348210846b022c11a423b811608ea1c2c06b070904be033812e80f3019403c40a7810e029a052c087014902ae04380aa80eb019403a41558112055211ec08b0479328e0248ca2995703a46554d6f833e340e0338d028cc719bc36d866299e315dc2fb417d80ce067c097417b82fa17d40bd465f8af6098a31dc067033e33c2224c5fd05da1122194c57b080108ce040814f0466197c31d4323865217bc19146378c2e1bc431b4d6d803a00a410546e180fe033c124803b0125192e370864b03e935ae13480e1052534ce034819f058604ba666c19f018d12e60248ccc816712e40598d330d7d189e31380b29a0b01140328d049ad301246564d67877601d26b2c0ef1ac7109c06346098c12025a678c12f002e33c203dc04b00f53586349860e9abf03e40c8862c9abb0f7c2264cfb84ea33ea6adc6950d471bcc3514d598116031a310c05d01661884378860f00de000c36f4d5781d607326aac2c90605354e03480c69aa31844379868f068d353e1d084409a97064c0408d4a9a9b02ec1474d4b81f20ab43164d498066025a6a3c0bb052534fe06984171a7d351602e839506e9189631280b29a87037c06346258c4a184c037462b8c5602ca6a0c0b9051d34fe112839b0c0b0174302483585060a1441a4d3d8c4202ca36fc629040516ae37c86df0b55342602981188d8314b42c5469d802202cc68486028d23077c69e414b832602040a5467f8dc21a4231ec6810d390bde187829282e305c4664414b85ee052c33f86c10c79182630480b284af013c12b81df03f5188e31180b28c730b940598639029534f604582510475344e0ee8d129a77184c30d422f85ca08ba33dc6f90cf5197e36a865e9a7301940238cf0917703ac14947ed8d661a0430f46618cc21b0430e47bd8fda22ec08787bc8fdb043408887ec9a6f174c69ac5e90dca1be437b465b8db6196a699c6d50c4d183630686b888a7114c2684d318ab21442697c3b708991b9e37486e68d6b1be435a4d2d8b720a5c15345818a321602695c297054934a60d383029a4f10a42c34d25886a161a691c429018d1c0e2dc870280e301940388d1d8176161a67ec067035633f2381c2970e0533860ed8521040d194637086508c271b84309462d80be18b2381c2a519c20ba233cc7030cf134562dc82a519ce174a039c04700e5186637986188cbb1bcc32e465583920caa326c0611a39182631086f10c2d181e34e80b30c1218aa300c64d0caa1804303860f0d36345234bc6250165181605986210c4a1804302860f0d2e345668a806e9a431b8434b4d1f8caa1b0434d4d1d83b6080a68dc33306f532ae0248caa9a33011c0384d17811a108c063462d81661894302862d0251199e30386669a2b00141ba4d1380d20af41054d118daa18ea680cd010c99343e378864c9a1b022c0ef823c8d271bc43494d0b81661894302869706e518e631c8d098de6188a683c1a106260bfa682c0dd00e1340e07d812e9a031bc43074239811608e267fc6070ca933f615f812e8c53195405986070c5133ee0ed82008ccb0a2405986650de2188267cc0b9060533de03481dd041501de03280768db31664305c60b0db133d600d8cf3805a07ea649c04b19251bd637a85e899e303940384cef86be1192676c35919d712bc2324ce199c219e20f3c1e703d216ca306c60d0dd933a60db84d099cf1b94335c6f90cd533962e385fb05ae1782671c1e3005d19d6381867499c31c0c3344cbb854e19b62f48cbb0cd917562da85d48d6f1ba435b4cdf81da0caa31ac60d0c6933760e484ec99b71ba4336423783da08da66cc2ef0bed1b1e26784538dce1ba4363444b889602ec2294cd78a1e33562f8846499a7005c015836a99a3022c0ef8236999f11c40834ccd80ca039c0384ccb81fe0462664c0fb0231330e6618a5d0726295a661ccc314be0e5c52a4cc78b8a178a662c2ed0bed330e1d3839114b1330603585c9070901ce03280e500e532fe34c862f8daa18ba297c3850a4e14bc2d94cbd817e030c0174cbb8dd21bea0f1c1e103c616ca65cc5c908f201ac2158384996f17142ee4cb5886a031a659c5ad08f532c60728caf833e0732656c0e50d7b019403841d38de21af20e7c1d30172073a655c065078601d2654c57b0bed329e26e8ca5884e1142651c06501ce01d2650c065078201d264fc0eb193b0c6c1494c9b89c613842fb4c9989b6135c2fb44d98346072c0e685fd09b217da64bc47b08f217241d8c42500d60ec419a8384992b019421283b90709324e03280e9077e01ca648c5bf09221752647c4b305e217da11ac1e5046932362f486630db61bf2224c57b095617da221c4430892031a645c5b50b7e1752644c573050a16722e8c5b50ba1321e21d843f12c9) (q (ReplayFast.packedGroup 6 0x34ac33986ef159505160a282de95a716d469a8acb8aaa174a3c3c4ad039206023c1c5b509061bf430186b91bbd1d6e2da87610f0e1cae69a8c908c6b15bc3c141458c6a051238cc4a70bed18d617782b3010e008c00a8089023e129c0c14231810e02240848111030612c43b04145804a008c15085fb1c7205140118015023202fc01385c508d211f411885dc8567023404484a309390516011801502320acc0a287150ec218d40468db51c961d8a31ac0bd016a023431a42b38566043c086875a85671c44088871c828b05140118015023200941058e39017a02d4046871d056618d66da81cc85671cac05a80150d7a021c0448acb0c6a04e409b89da828b008c00a8119004a082c05a86bd1c7202f404580891c9a1c64388870b05360a9c33486710cea1ae40a286350566272c4e182ad06062742159c29b026e050c56982b30b42117231acae5138e2b34156821915d20c3c573414585361c4415386710c6a008c00a8119016a1af4045808903620c440a28e511c9e04ec1568b08828b05144e882ad13952b2e5658a6702b62b32728cad315b1393e4e8813b163d2b4e56982e51595393671d8023002a046405e80b5094207343c88e4b890a06dc5764e4988ba1aee15386730d75368e0438023002a02246d1817a9af3005401281fa932b0a4c13046cd8df6182c2cb42eb8bce022c04482eb132a35e233ec56f045a0bac2b386cd0cf9391e36c86fa9c8b099c05a82929c8713cc2d94e419bb6159a3a3c08d1b6a1d1a3a6c56b0ae61d32173c5e705cd38ce3398e328ed315bc3b44e3f88a2101a71ec297197538ee0468089093938e601180bd025d1836306845c9c6f02d41474de19bc2180a71acdf308b538ce37785d29c63079410642e78ade08b437a867905cd07ae0f581ed0b6538be0ee820c9c5b03bc2274d9f866a367a715c41b066614841bd4e298a420de2713c3dd094a126a712c22517f9388e06780d71365388607581a1018d387e07581a3018d38560338e149c3b0f8c1f08a789c3716d469a8c8a8d9f1b3c2b34e198b32182c3754e17950204ec5334e1580d611e26b0c0ed01be29fa15ac411072a35841bc42af855e168c15a4e1380660f8c04a4aa584da09bc5524e1180a6047a346c41b0ac603441f180950c2e1a341eb4e0f8d921bf2706c057005d382e05d820d003201d26fdc42b1bf50bee0d382fa9c13336c3424e07864a05d42fb4e058966028c0c24d8d865636342764e038bf617da700c4a908c9048e07e8154823b048c00b811c9bff157c65b4dfd8b6e1bea6fdc33b070937e62bc85f69bef16e437d4df58df6182c2ce4df38d721bf26f8c4a308cd37be1b1846a9bdb173423f4deb86be11a26f4c35f08d9379e1b185149bcb07241924cd786be335a6f1c4f7005d378635b845c9bbf1b9c22e85a10ba937760de84d49b6f13dc6db4ddb8d9a1bea6ecc5e90b3e17526ebc6f5052e19e41754dd59a6a17426e9c29705d51b3e37386ce9ba334d42ea4dcf80c21a6c6908cff0d2e00241014d43810e350a6e6c01703f5372e252849c9b9301440534dc78c321a526e2c3751ac335840374d63834603b46b146f980be1be465f81289b8712b40c24c33871e0e646194dc1885216126dfc10102f9130626084989b7b0694080815489d715ec20444e789d617b42734dbb81ce32860258ca09b7306940974db789ea00ba6dac4a1097e12626d9c0fd033a36c60b381549b5f034401e83e7012d36b6077828e84b7096c2fb4dab896217da6d4c33d0b6518e604182770c71340668082029b4f0c8418c85f69b4b10941c24da3823e12c40c04da181de0a4a6cfc3b30709367620986a09b3713740e84d99805204626cbc3150bed36560d6812e9b2733f400b86bc999b019c6664d91895e17da6c7c64903e936360d78d64996b06bc65a4d8b899a11026c4c32f06e5361e21a85888127035c0af80390125361614b82e69b070f9c04a4d8185560bea6bfc3c100ed024e121809284bf037c0e5425d84be09742fb4d7d8a0216ca6bdc52b0b1135e633c86f49aef0cd41b54d75800a0dca6b9c2031acf195c31e83769a9f055c0904d4b82ae04626a4cd0119f53516309806e8cc30cd41c2426586220b62130c2650be60982118c3b30a5d024e0498661046134fe2f4868b06110ce619c85b29a7b011c35e4d1f8dfa1b242674d1b8ca618bc0944d0981f63422169c5cd059d0b3616685af05a5346668f837499c303e4094460980fe182236fc0610dbd14be035852e9987021469f460180c6180265cccb908f508be041822e8e0703546a744bd884212f2380c27b1a951bfe0318ce08df3106468d46f78a8e330a379c06b1acd1bc62088d448dd301fc6a446db8bce1c0a36ac05303f501be02e806e8acf17942b345658bca1592100c0610401025e03f80968463020c118414d810205320a7c081029d0dde031837686eb018c1ba409380fe024a1eac08507a90dce031837286f7018c1bd437980c60de2103c061040d080e0308202840b0184102412980be04a21e9c08507a50f5e04283d6812b01fc04a42a78b720a9a154c5b9055111862db846088bf16dc22f445d8b6e1172152c5b90549174e2da85d285cf179c17342eb8bce0baa174c5e705d1175e2da85d688b716dc22d46d180ce346232cc6e90cb118ce37486328d971be437b46a78df2) (ReplayFast.packedGroup 6 0x26ec4fb8417019a1c02144c30505020a24176826a851331e40328e2300ce007c11d87050cca26bc14489e3142e04e44fd428980d2019c032803b012e18743338289042628a44fe813913c926be034806504de09b450e466580ca388c035806900ce016c4de89b3136a26fc4db89af154a062c10984170cc931e6032801f047e08ec63a89b5048226e23a9c72d07f2151470a8c991b42142c1fd875298eb090c1248a0e8ea70d8c032801d0026007c09082f104761d4c63a89bb142209145174c75850a1dea1fbc02100260fdc231836a981317dc598c3f908992cbe121860887e3030c05b83f108992be67298d2c95b70084009857706d515162a2878e93bb01ac0348c0b1cca3022398c73107520eac63c473198e20eb463a472d8e5a019403589d500ce2b6c09d8b268e5b1cc41cd839916621cc42a2838713ba18dc1c7839516461cb42858af88e5b01a458382150e5927763988399072a2cbc596806709ba2b7409b8aec8e63395c03289dd0a8a1cc425f84930f191cc603289da8a8b13142a2843f070e030c05b806b00ca1cc42288a5497b30bbc08c46338c66051a398c545070e030c05b84510e6129862798510945716b423e47959a0228aa398c43f1cae030c0348065144e29742468e750f2a14842c48a608d8f158427985148a8b15142a3843f1ce60e643638e7307320e3c2a2843f070e395c06180b700d211446068c6d0a162f6410a87309ce7395c739848d0f3939ce21f83871ce539d62e48e5a9ce7030c05b806b1ce9151621f8387018602dc03585451ce60eb473ac45118e139ce1c380c3016e01ac2288c748a8b0e641cd843f070e030c05b845118f915062a285ad0a811b1e36385d682f305e40524e718a0e17da12dc3ff04b537be2578dee9cdf15ec051840a9b8b181c1bd49f586660f4a4e2c6e50cd60a923a2c7450bad26c64d889c7135a056c4e249b1936226cc0ae89f49363057c0ac89b0974b003c0018dc496cb2d9409b8ba49cdb183c34983729b8f371c04a46358b8e0b5c31a4e6b82221182734c6831ccf0a1c1854be580d601a40328a2517732ee410f8be49ccb01ac034806507220ea45124e638426085451d4e618432050457b4e5f93ce04d44e64b8180d2019c0328a29168204dc5c04e5d80d2019c0328e5d13ca05045684e5d80d2019409d81351395396e035806708f930f66d08c3c9cb3161c2a24e5780d6019c2e2847c9c0b381403380651c93291c09c89e89c0b01945004d1b9a36081a6efc0c1016e35160e882ef039934061098a3c99c30bc47024cc58bee12c4259836a992302dc1494c25843208545e54bed8af2145a5f3c4f30a852f7e10c8c288c6f030c05b84508c031804101414d81a206540ae8d830c6e05325a2c32f07160dca587c27d04052b2e08f8119155312c42324763888235143584045808a1d8a4cdccbd0709265e21983849327031405d81d08f2302ec2c4414d81ee05740a6478983ce082a3b9c19119c11dc619f85b28ed309d410343d9894a0f64260476381ba01d23b0c36900a614523afc16f02451d6e217833f07b91d663ac870f02221c6a3acc10f021a1d623a6c069041a009406347478b9a16ca3a0c5fd19891cfe02380768e7716842d18e488e6f06040bf804d015115a627985688e5715d404887278df61aa41f6471f8b9a11da2b2c57f09e2159238ec2f10af6028c133471586a20d84017466d8b7219b2385c5fb196d1b8e2aa87368ceb13cc1c08542846707bc2dc82328c6b17ec2ef42eb89e60ac62e485b28467180c66d82a48237046c1758775028a1d7c2df8e390c6a0bcc56585bf0b6a1d046ef808b01121b9437186750d96169c2f2899b1326265c158827503b6064407c82328c6b046c0a2875f0e8238e405a80250c6a1c9a376cd0100dd18d6141820b051e134e5a28be3055a30921acc4b509a50bae08d875f028a17ec17585c50bbe15643b88741017e02d4046808b0e4e0a3c14181ff17ce2f7c3b985850ac62fb208dc11b06b21e7a2b4c55b0a1d0d660a2823085d7009410542479c1e1342118c5fb1ae1046e0468231023636d43b1411b85661cec1188145048e1c2c1ac822d0ade0a6c0438023002a022c1758aa902ba046c58743598f12179c2df85b50e9a1b2c372848b0ba9092e0438023002a022408f8182848f1e1c3c842318e761cfc11882470b6a179c1258c910dca1b2c2b7871e849713142da85e70e5612c405f80b5011a021c2b485750c6a10241ac8406848f08c412384c50bce092c38a84830dd91c563ad856f0f111bb60d885b50bce023404386ed0d92135421b8c8b0dca1b2c2b485750c6a1c46259840684970bbc6d14247828a08c42df85b50bce021c045871d09061c442ea86e50cd61b2c695824b048e2aa2118c71505de08c239fc73f0e8e0acc3b047478e7616d42f385730e551cfe39d85b50bce120c39f85bf0baa1b942b986ca8e7f1da408787828ddb16d42f386ed0dfa322c3b4473b8e7e0acc39d47458dca19ac696473b8e760a6c2da874502220a9c33986ef19221d1a1acc35908a139561538e538ce61bbc2ea4e51810e022c727c57904cd2b2e56587269c9b0a5408682a69c970a54153478785de021c04487869bbf15bc3b947558952119a118c5e70b6a1da43aa82311c792ba6571815b14d919b63368d2a8e171c2c38885bf03e2))) (q (ReplayFast.packedGroup 6 0xd161ce83e7007a0344208832f168a1a54690868f0d620d14242844089af020407c81910d390ff60408063032a181c5a24179865e10446d7861b018734841b9405b8a422c3a010c067070e030c1fe805b00420e641ca8b670c6e019c02d83fd018600841cc839516ce05e45b484dd027b04f459b402180ce019408489f307220e2c4f889ed00423854033806513e613741fdc13f13c10c7e325861a851312cc678417782121d520b4c31d05c5053670784d480b7016c09980c280430e1c0108013029a37c41b5405b818604d402d414d9bde395c1448481090e1e3207ac30b09aa1b24344405b80ca0ff40618387018202dc0988a0900b6294c1c48a5d01ea136c0e840f5821218dc270846d09ad016e03280c3026228243338109070e030405b80210026016c0e681d11bbe0c7c66283870be205a202dc387018604243338065026228240a6805b063e0c5c0b485f680b70e1c0a683fd00ca030c0848131141218a452e80c1016e072c02d80f502d3119c56d40f587f617da02dc157082201a40328a2901ea030402d801f02ee05a417889c113f208ec03f80d1032228c413a86391abe36045264667818601943338133026a291a333c3fd00ce01944f4839916a518a626d863687fb030c1fe813300d6019c0a08b608c3b12c42354545850a0c2a26dc4dd1c29135e0e4875888c708545e643fd818601ac0328a5700ca01ac033813513dd0fee26f8e1487f312c423342898f0a12343c5414d8042004c2548288808301040a643f78492025a1f8c4f30a1d0c7618e8d96852319cc15440c3818605e625a8e14819b174c67382a681870e1c3968545019a136c1fb8395071e0e641f881790186316c64f84ec81870e1c1ca838f07320fc426d80b7003a004c06186670bee0fe45ec82908187030c05b8c4d1b421bdc22643f188c631bc26b8c6c82f303341fb872d0a8a136c1f881790c3a13b20bcc72d0a8a03341fb83f107320e3c033861d02f22e7c09b8b5c86e3076c36f41798e5a151406683f707320fc430e839b00ce05e45d8813716d505e63968545019a0fdc1cc83f100d2019c1b88b4d1682142c10c8b3d07f205e454782490e450fe600e80130ebd0dc639680cd07ee0e6430e8371026e2e2a1b8c72d019a0fdc1cc861d170203341fb83fd07f20fec11f837087f3033410c872d07f21d4c38343fd870e1c221fcc2190e450dc61cc83df06e204dc54e437184de0864069839900b600cc04b861b0ca204dc2858b7b03ae0dc4093820087e3136c1fc8399071e0e1c06180b700d2019c02d801f0bee199c6378b5d180a30cc26e83f101a609bc5cf844d18d6062c1ef857b07fa105c11d8ac10c5230821fcc39907360e3c1ca8c7d1ce231b21fbc72d0a8a033426d806b00ce0fdc1fc83a902762d7a1fcc06b0e620e1c63883a10e0a319a1fbc72d0a8a03341fb806b00ce13741fc8b61026e2e8a326c2750c991c2606180b708990fe606683ad0a8a1cb41fb84dd00d6019c1fc8b648ccf030c05b8b3087f303341d185450e5a0fdc26e806b07f2199c5cd46f7862a32a4147466780d6019c09b8b5a8c5300cc59743f9816e0e1c061844d0a8a1cb406683f709ae136c28583f90bee18a43a986670dee0bc43918707850a1ca237bc72d003a004c08c4667850208645f246298bee00740098bd900d6019c648813b16910fde26d8387018602dc0358c7707460ea46348c7307ee13a430e8c0889b701ac2fe86290cce1bdc26d8da118711bde0358c91186a0ea461b46678bfa0e541cc866709b6324461d4667987a31ea314c387018602dc034806700b6034c3148395071e0e6c1cc866704321bdc6378c7b16d2320c28584e3089a2f6c5d783df07f600d40c5837115891bde03384df09b62ea409b8b668ccf303c26d8c0c8c53199c035813b026e18a2333c06b00ce2d845b183a909b62d7a314cc7709be2e8a066c5450e5a0e1c0358065019a1bdc3148a5713ba295452c839d149e142c50a87050bfa324451b82130e6918a603580650dee38541c389af14ba298c1c4841114a6118c2858a170cce01a40328a2903ae019c4f980c100b617f426f8c91141228ec0c580d904de084c3148a4d06020aac10086510e121a5a314c26f0316016c156830704021c1c31449af80d6019437b8e15070e019c1c8838b13e2297c528870509be04e4503470588c6199e2768e710c3b007400981730231118e010801308c60a26255836a819b151470a84dd1c0a0e1c06180b7089a15143968e15051203321b8c26f03ae09241b84179816e004c0bc43718c12025c1b8861b0ca2080a066c61d07be137426d84d7070e02dc035806700ca016c00f866714ae27cc5048a1714a6062c02187050bee0fc42bd83fd14b60a3c11d89c1082e28ec4d780cd18ea1822382c065142e01a4514801d00261c1451d82130ea61ca414287230ebf0bc408c4753803a004c5ec466789ba01ac03380650cce27bc09c8a048e0b0c546d0466780ce01941c589ed0272280a30ec01d0026007c2bb86d519320bc470081208513187439685451c2a0f7c1f783fb07f20a24332ce5705c50a2626e86650512135c00f87410da91996035806519320c5451e8a37072e28ea30ec3f907f60fbc1ef85450e5a385426e80c100d601a403380650a161d4c1448c99061a0c543af8a35146e287c4ff89e71472) (q (ReplayFast.packedGroup 6 0x225275ece990e8d3aee0a9849a9cdf015c28749af807a26ba6e6c5b103c239ba576c0291b9927ce19b802e827b04f457689db026e2b7209eceb9027a27ca75cc13102662822462c8c510bd3ade5238c2d04322fe24f8c5b913e103de13b82e501ed3ad621883849d573aac4454eb392320bd447d4b1f894e054c58f8e0309392c7e2538e9709360f740a98cbc82a3054424d48399072213c21c883e949b293458f4ea18b963a642d94c259d42284c6128bb69d6307c46954eaf835e11e2756c2bb08f9231644b822d11893aae4c4822d12313aa6435848310d137462da8d811ba13a6614e8e989d2301a4748487190e2220c240887c9d4b03141c245ab8b6a16aa750cea51d413a6614f802e9a3f3a6468f4ea782a61272752c21f042628826b1cd6308f13a8e5248c2f04322ff25acc5cd053e16ca4f0c4b1005e0454233492b9b262d62388c0a30e21248e2dc89e09237246c491892b090224ba48dc91b090e120c48e4b5992ae25ec2408982949b2d640998a4c9d432f8c6128a329d3f015408f4e9d895a296a74dc0ff0b653a367468be3043a28ca74cc1a302fd13ae25984ea9d2f129c24c48d1852e0a544684e9583a205ea749c5b3020611f2748c06701820bfc1664e8f81360602746c21b044a2882745c5c90a7d3a2623e8d9508ed2dee1e68b7b0d793a1e1c083ca9d0b17944bc4e838d461aba229c2951d05052e0d8845281ef03dc0a54e839cfa119a740c5c90b661a2627c86889cff0e041e24c37986e180a73ec10919752cde14a8b369cf716dc1234aa5887a053235bc4850222180c65d86b7154939e61428dd29cef04cc5a64e27852a17947134e75837a322a704ce09061139ce07281849c1338241534e7189e217042bf852383fe148a1f4c43b07d139be287805703f522ae24488aa8e17157c3854e6585061662723c2851c8d394e00c8029023d1b7636486dc9c7f01440c14cf38e2a143a1b5ccf306d538f61b085129c6b17142ac85dc9c530a54713c1111975388e2c18c409c1f0a0c4094e058bca2622701c42d07b9378e2f286ca9bab13cc6ea4ddf87020f326edc295197537662458ac49baf13cc2894dd5870218a26e9c1bd061536e600c802d06d534066808673054a169c2d18dd09b47259c1a1894e8d9f1b3c2e94d939b26365e24889748e0f15ac3834d938906121c4a749299ade325a48dc929091a246a6c1c087011a02d405f8e3e9b0316fc2de88f68acf13c42bf85669abf10f42cb49dd8b6a27726aac0b5017a07446d14d3583a2060265dc5b91975347e0bf818301be0742680c6ef1bb133c620480e308a1339e21e8d1e998b0cdc1ee4c7b8ad631ea641c56b190532a6654856d0ade21da654c8870aea25b264cc5590bc521d62b5887490c315cc4304c9183e20a92646c4f709e6266a56dc57715b515966ed8564973f16fc5cf4c8b8d961a0c1854c838ae6221a63dc573111131e62bb851498ef128c23248758ae215cc43a4c758b7e23e24fbc9f70b3e169c72a4c7386c633aa268c1bb09a118fe2dc863f0c86336c2f485a7054d31be2e584fb0b650d961b2840a93ef16d44fb4c6b8b6a3742634c5b51ba927de5cf86030b4627da626cb9f0b7a1fea61ec5bd12d52816502823a9873044c3c14a0589ee281261ac673186930de66d8c358b460a92562c111158930ce06f80a48d771aec2304c218a2e14441b38de28c6718cc3424c0f8b9a390a604c5b71c6927164e28c8a97cb17241c0847697b7120c5cf4bd9852a0a92148c2910bd12ee604886fd0d560faa5d8c48302262b125d7c04f014d2ea60dd8d3e958b1cec562445f8b52117a5d2c14909352e8e33886730d7217a42d2845e973f16e46e84b9b9be611825c0c33b08560f725bdc3c500960f324e2c29513892dae25783ef08c92da6211845096cb03141804b6385da380a5b0c0210f012d7e363851696bb00a411e4b5b8292374a59bc111054d296e2fc85f68b57179427885bd0b56296a598c5e7165f16e471e41ed83da077c2884b0f8b5a11da56dc35b0ad12b162ea8ac18dca27b633586b513d92a962d4845c953b03b42284a8f8222117252dc6e50ba514f62ac84f30a790fc62ac83f094b337cc22f4a3d8b8a11da29ec5c30a7928e666d82a888ff04bc23f4a359c120c2a518c01f047928762bf8976940b077c28a444786b614521aec44706ba102a501c36713f307e428a49f799b60a9a4f8c5b50b6e22f24f7c1bb02c1048607e812093db11742d482a693c3179c6eb49dd9a6a175a4e0c5e5118d1d8e06a87628c73064c31c49bf885e389a1fec41d07f926f60728078856b035415a46f983321be2049c26d01250fde01d83f6936f107c71449af81a2360a117c277045d12f60cd84bc8dff09e437f43d3881e0f4a43dc4b31cdd1e360d58d548acb15ac2b2478b820236e23c2c0e71b251bce07386f28dd3032c37447698bf235c23afc3dd066e11aa3a9c01904751cc629086008df716e42f386fa849f3234127472d80160dca394c32f06ed1c8e217858a8c032e9430041db83b61da2384cc5918c6158c60e47078ae621ea382c9530afe255237bc5cb09e614f234ec1a902451a2627d802e87a70cc41f083d28ccf14ac4cb446397720864231404380860e7c1a3464b820233f231bc01b066e2b2a314c5c90a79181e2d684e183ce083226dc0510149) (ReplayFast.packedGroup 6 0x354e0328d531ab229bc02d86ff14e13d1e2ca8a729e8b03540374c9d94ea039464e43c58a8e03941b684371e8a0f1403c4f45809632b2784c39115013bbe0c68197032629ac5338a69058636fa751c2c314e90af615e8a7486e3020c1b84e8d995634662c78a8498db086c1098219150a29b44d68591195629fa398c0db04fa08641ca873094370fbc78440018a3a000450d4bd794ce1bb62388a828c97192c53a4001800200243764ac38b222a1a37fc6ff150a1e1610b84b914d91bfe7a083871b7629e41dd83c314f62b0c290832f1a3236ec53c80e7010609f403085210dfe107c19782ab0c7629ac53a878514ee01e41c383c306ea283c53f4bb58a420cbc20f837a8ccf0ecc3334a53976a294c1ca8c6c976b0e241c78a5c967711bc0f34b35972a280409d8b34959b24b44988483126d2a2609d814102862b3243ec87d048a0904546487d9512090c59d485d9dde21f23dac5cd08f51ece42e87b502221eca42ec10d021e2172594c11d00b105462538150964738745914a1f943e2ca41f28a7e943f0f9c1f08a7c8cbb006c1c2422f8cba08ba50dc27d043a1882509ca1317ae2ff410a8a489427286c10e82171425286e5db822314411fae5bf8b3f026e28823ddc7eb02221eea508ce8d1d4520be088810f0f811ea610b821d14351e963d481bd036e1e923d4c82f036a1ea2506c10502a91e563ca8a1f176a28343ca8a1f176a28427a1c8ef12260bd44964a1f8f2a08841118217143d283610d8a0c9e83039c03c445f8226117c65d42e785360bd41734f3f8ad6323e0898cba8dc71b8c6474ed18aee3b4279ec35f1c013b4625783631da137a62548de89e3b16d46454c8f8f3e151c5174aad8bda17bc5564b6d848a090c57b4ae98af6323a56fcae915bd2a5654a8b6d02ba2b8a5dac21d044a088c5da4d838bce06ec6454a979a423b8a4ddc5771b060d6c76849b982ba2a5a4dac9b91e3a26d412089ba9e3b090c1228a10945f023404485c50bba17b424e4a0f8c7a3c724dcc9b9141e09245174c218aee308279dcdfb1b4a101a79cc02d00560a8279bc5770a1d28c61348a311ab106a60158dcb035212624fcc57906d227e279ac2691e6703840534b6b86c621ec5b584ea9e6317942b58c6a9c67055c6e34bd98b7e38cc5ec4f2f839213a26e3c0d11dc60f8c6e34973892225ca3f7c7ef02221efa291c5c10a451b3e278857f0a921b3a6d5c2f11b553cb634e84989b1f363c2334beb8af214425dec0e50399286621a8e1e8f2b2ef43ca8a18977b2ef410c821517a12ef65de821f17d53cae26581be9e53119c2328f2780aa3322792c7550952363e02a8464800b092400780051b1e193a791c5770a2d3c8607e849a9527057c0ac8a928e63107c3984d51806e0cc41f28d511e3f032c0374f1d831a03643154f1b9e362f5c617821317f93c6e78d8221042e2f8a78dcbcb04362eda78cc5b70d952b865708a6e9e2f006c03a4ae195c2056c572405b94f229bc53d841f03ae0cbc1c5805a863f00ec124831f07ed39262bc874096a72d4c72449e793ce050c09b8b4c93cf3c644f34b3d9e2e050c59e4f19827228ea78bca170272278a5a9c143026e2d4a162c211041a0b140f34f15805208ea789c1e50a5a0832788c05502313c3e74d81189e1b0ccc20b83749e1702e4062844c9e13108c66241a983520552561c415083e2b0a783c04903f615e428747d38fe606f43e94f0581ca067c0e84f0381d20f0c22880450896108c2044f018bf213b2698c4f31a613bfe0738292823f011c08f4efd81ca074277dcdcf06ea002e005800f0dbd3be677c8931036e1f5a77cc1bd036a1fe277bcd470b11362e1c88d8a867f0cfc24e849b0a263bd619b8e029de717e465b433f8936127419f8e029de316bc23d487d90fa12144414eef8922122c43c4eed80ae27ca775c5210a3a314a41ec56b0ae220f2774c19d02a9189602e86248e4b022c04382610e49010e1f080429dcf10745a24ee588222d12771c41706660dca094c19902513b86251849a967b04dc59e4ed981a601ba70ac67f068d1e7617a82e88f1f044c72542e9852e0ba23c0c4911db1052e2588cd88043052c01087810bab0d7c63b414b8f1e1e7470a84b50b76019c032801d0026124408f85d5029604f23cec5c50f393b7e51085211485183630685d09d870d7c2b44ebb83d608f2275c0a309d5280e2bd8a029bcf15dc6f343f7819e0fda69ac4a11a6939862538eba9c0f15e4761440585de381a201c2151cc10d2620285f1080500fe01f8397065e11641a4405b8a42346402d4a35946a34b25cdc5b717353b7614580c69db7044c6964ed9821a39524b6c56b0ae225b276bcb19148e04cc5a94ed5847a09a2769c04b00ed2ab6044808715593b46043808d08113b3e0968a2a9d9b04b4765c47d1d6a11ea764c12d05a13a560448087016a02f474a4ec789ea0d5c28744c1894e13023bfc49109261dfa760c4a71d8114de29b85b29b870bbc0e48dc29d2f06bc17f44c19d2e127426081a9018d3b162e585429d8713dc0fb851083db07b411e4ec19c762c7c0174eb39d6624da4acc49112b10936116824c9a6b12fc24d4c1986c6102a5e3c5e70bca245a55ac5ef03092ab605a80bd1a6927ce04689f295432a8460c8ab5048a2f3a550caa1048209245564aa19542090c5e34ebf85ea)))) (q (q (ReplayFast.packedGroup 6 0x29dc10681d91dfd11d62998536857f29bc13a8b5d14e109965408e17028629d453582bf04c90f1e26384130d0212dc1e2c199032a066c5338a690c9629da0f3ca81005a00641e28385077626b40f384751c2d0f1654380bb06fe3d4c1d4870486f309dc5384331828629aa17bc2191db106b6265818f14f6104425d8a80835702342168437000e32d41e341a78866001c65a80150dc61bcc542418781ce0bda0bdc3c301de01e2058c0e900f1001e6b989ad000e0e1c7ac4007950202c453f800708262a0c0d68a670346003609c8a6a800f0034535800714ee06ac021c3c514cd001e0588a7f01aa010c0038a67150206b40bd8a82800f3d3453780b114fe035413d800681af358c536400d9e9a003475740d581aa03647ab40438a32035c53d80b114fe3d345378d73135a002453584c907760ed45428a79150214742668a8706f23d345378061030e010c0d386270d7e130c25b8a82834f035c53d833b1e9a29bc13d8a77034e06bc4df4043816229fc7a68a6f00c2061c53e8a1f0662110435886ad0cfe1a84021827504de29b4538869114e5132606b8a7b018a02e478b838486f302143918a7c81af3d3453780d714ce06ac53b827b030e06945348081016229fc0cf8a6b01b2018426489ad072a104434b8d21018a0de2264c4c91eb1195e1c48d88899302c453f841101ae299c0d28a690102061c7a68a6f00c2067c53580d9035629dc13d86971a4203141c3837986f226dc28c8589150d05ee0bd84c9150d035e54080b114fe10447a68a6f027229ac006819d034226b45348a7701aa1c02058cf4d14de35cc4d68f5b150a02c453987851ae626b40048a6b1502035c09c8a6681af02c45398d73135a035c7ad8a851e9a29bc05c81ab097229dc53686bd04f6075c00d8c950405035e32b863d1eba3d6c5428d73135a3d34537838707720efc53d8a790a3e1ca2058cf5b150a35cc4d6800914d63d345378187043609bc06b8f5d070e0ee41df8a7b14f2147c1978efb1ace02c264ac5190a3e325453d4f5d9ae63d644d64f5b9ae626b41e18f59817201e2000c21d04fa000220ec3ef089902c60588f4d14de147c20e8205150606b40d78a67055a29da069c0d701a63d5e535800913590af615e8a769eab14c41064f4d9e9a299c05c8d73135a1af400c8ea304153d365a28eaf9ae626b21fec28f14e506ce0d58eae82f72a0405c8d73135a002453586bd027200645338a7502f629bc161820a82f72a046b989ad001229ac09c8a67034a29a4040817b01721af40248a6d0096061c13d81d707fa2a1410b8f4d0dbe06cc6eb87aa9e9b03142c044c98172069453481ad1506067c53581ab14ee09fc1fe8a850842050c4d684c9030e01e435e804b14f212ec53d83b9040d12ee77384bb1e971afc34c43fd828626b46508a7900f20eec1e18a7b14fe03641fe4d739502385c0a1819f14d5358e2858a7884a309441474d3380d6346e37180c6968b002453583c582722a0206dc4110d6234845a2400981b629ec0068009150a1b8c03283c514fe29d465680171a66358a64ec3b91e2e3252103c58d14fd07a62c78a7281b7003407281e9041a0e0403c400d94de002454280e5193a29cc0068a7b00f20ee402fc59514fd00360048a8504362a041e28a7f192629e419783970a3e09bc6b48a6d03ae35ca004c00d14f63d345408009083a10445418a7f0786329a004c0e5194229e47a58a6f064a2d1406d869b14ce33fc31d82ab1ad20024536400d877626f2004c1d70402084c7a64007832e017c15680070d2e18b4328800d040d001e00380091a353d4e03a89ac8ddb385c4d6418b8316063429cca67059229da0ecc52d150a02ec05c80b503b226b40748cb503eb3d1c53f41d983b214e453d852d150a032401a839b044601bc30786110dda1924539824103e91bb60778a7f0dda104420a8a7b0a722a1a376c0ef14fe00d428c86ed056a29ea376c0eb14d6032402e80830a722a1c13c81370d42299c0c786ec9ea304bc5334dbf833206540c78a6714d236fc5354d6194fe35840748a6b1e2726b40a18a809dff29d46898a6c9ddf012453682131e8229ca772c3bb00f1382e1dd85311c160e12706c015011a02d43718a7d150a01d41e18a7f07760bec53d4cb580ca039c0634b3b87322a0254bc15514d1201604182770d2d188e19c8e0c89af165454242fb85f60364031840f010a019426b8a73064a2a5c34b818d031e062453b8a8314d202242c88a871a3a32d226bcdbb1c3a03642078a811b162a5c358432584da09bc1398a7114de3c4c54342fb871229e4025838700ed08be2c88a72844307940ee826114fe1044031823f193a29ac06c822105da09a42f585f1030a08bc1878a74845f0794538808303aa00a453b83251dde09dc0aa8623045e29a2110c1e503ba3bfc13041e983ba29b4110801900ea0eec0f482fa844307a40f281ef0176039407480e714e6098411083bb05f70ed4289422183ca29c41208a8114fe29ac266802d070a2cec29884e7150a088440240db9e9629bc13780e500c632845408a79065e29d46b48cad00f229b401883c303ae084c53f841101b63b9426b869b14d233fc10082ab055a29dc18882fa9e973d2c543852d041a00646564f4b9e9629cc07280790786164453f4f4f878601e27a6ca731e9722ec7a4c31b14e9) (q (ReplayFast.packedGroup 6 0x104406983950c0214643988a8706da000c2c4402780d2017c0698009135a017400381bf14fe345c53e8085004e29ec02184170666089410f80d714da29d45438e2f1a2633dc16182730a3229dc53381971b89009e0df8a7f00d2001c21280c7004e1b8c5428531076e3692021c1bf14fe01a400380431506109c6ac80c714e21b8c06b81ac808700244d68b3b082e02140df8a7f00d2017c0698009135a076c06b8a8704e614e430286250a3200d402141db80be00244d680070dc6031c2148a870a3609cc1e28cc2837f017c14081bf1e8e2a120dfc05f037e14b456141bf837e29ec02f8281000e08bc10681e50e9906fe29881e70a62001c219874c835b2a1c2b1872e80bf017c53941a7889a1084228857b0e81062e1de841c8313002459d89ac81ab0e547a2405f852600244d68a8102860dea02dc57f10b1010e7178a6c8013017c28c818b0086002453940438316016c5438043150a1b8c03280070596010c26b405f80862a140c4805f14f6010c54281a714de147c02d8a870dc60194003800914e61654165400980be29ec02d8a8700862a14371800914d601940038379099229fc0638a7d01aa10441c9843506662a0c1ba84cb1a421ac42208e1d0357012c35e41a780be29ec02d8a8700862a143718065000e08340c580c7085229fc110859507f9062e0218a850313039c07481f480bf010c542805b150e069c539818901d2017a0c4c05b150e10cc0218a850dc6019400380c680b7010c542805b0a32146c53d8207030f03a464e405b80862a140c481ab14fe324c540818b14de061c536821700b5061e0d58a7f031229ec20f8043150a324c53c838d065e0dd434d8cff031629bc13e81ad01d23a34539825114e2193437f8a7514ce0ab40c38a76835b03a40218a85040a076c10d821714e229cc1288a6c831706b43cb818914f6107c0218a85035629fc6498a79071a0cbc1ba863d01d2018c0048a6b1c6229c413c8211031618ac0698a73041a381c14741ad8312010c542857d0dc601940068541035a01240ee802f09f218a20d6c043035629fc6498dd6831306242128a7f0357010c29b418980862a140f48043150a1b8c0038cb4808700245358043031229fc0ccc3c3016106260048a6b0332063c0c48a8314d211c453d82fb092e29f20ccc00914d6001c0cc8a731b76039c70681bf099206b45438a83085a11c454081ab1aa6328c53641bf801229ac53e82fb064a29ea0d6c4b5033229cc6dd8a79001206fc21b81ad07761bcc19d8a8109ce382c1ce88371dde29ba0d6c19914e636ec53c8009035a29aa264c42f19690c960cc8a7301ce3b920ccc00d000e066453d8a75077601e4097807701760aec00d852e8333066453c804b1afd06fe0048a6b099a2a020ccc32f071200245358411064a035454084cd14ea018c0048a6b001a001c67e8a7706e60c1c34c8d210c8e1a5c0df808102ae2a5a001ca7b14de09bc03180d5081a1644543842f086a29f4541808506663c24685800d000e063c0cc8a6b14ce00244d68ee30d3618f467f86150992000a0f2ca87085e29f421a8a831e120ccc042806301aa10340f28a7104da342c29ccdbf0332066c29c45378b1a2a120f3c1e71ea914ae01a80c9028601bc535821f01d629ca15ec26f001a001c3098651057a385c264c2ab025d12f619a8595150a16443338a86878f18541e38a8308e2385a0bdc399074629ec53c84251b3d035e5408a85097a03a44d6817b01ae29ca25eca81150a05ec5398f4f135a035e1988429000e002407689ad01ae0864537852d0e99035e54080d3085212f406b8a710c1e13243608a6e81af00244d684290a5601bc01b803501ad14ae1d1839914f229ec2958d9e8993343c2c0864c897b00244d680ed0852022c6668e1689770cd4333417b950a05ec4d68a8114ea327c1984421889a12ac228437b9e9229aa1bcc0ef1a450afe2908c6d0017373c005837a820b04140ec414f9ab229c2094ca67168a1bb2006c12914ce2a040a780090019000e001806e857b086417b8003800608020a7c9ad0252385a000c6210c4a000428c8037150a367c53c4129800e04a453b812d060504a60948d11020229a40148379032603cc172814e82530afc210810114d2064c15e8a6f00c20204094801d0046001c313840d018e12ec54184bd082211c453d44bd857e04045348193010204a415e8a6f00c210843138023003a001c20680c709762a0c329802914fe35940748a73135a08642c485190c9a0de225dc4131ac1108600e8023000e032406a82cb818e10a453f42bf857a29bc00e8023000e2a1c15f80c901aa031c53f8425084e108c53d8a83059629f21bcc23d14e10b2e7158f4b09790afe543810114d2064c15e8a6f00c2020409482bf0c4e1a5c35f8d21059629ec2908bb5136e0dec53c8387001e1b7c769806d13590b2e23884bd15050afe08181010842107c5418ccf14f50af67518d6c83b314d429d85b282530afc014820b057e04a4543827f057904a615f80f3005207642148433086a10bc53f8a7b150629f425d820f05563c241658a67025232fc77142cb80520afc25d820f05960b2453b8ebb06f112ee0ec8519085e29f421a8a83086629ec15f80f30052001c11e8a7104ee29dc181878d05561be453341d9857e00740118029000e031c11e8a7104ee) (ReplayFast.packedGroup 6 0x2c620dfc1bf1d7918864b387e917622582306cc0f066115be18485f505e2126c6de87b483b3076416a43fd92ea06ec3f8433b8f9a244c5d88918861310742b882f105da0cec1fe83090bde17d41bc856e87fb15ac47f433b85da0cec2b5893486770bc420e85f507fa18042f982f5067612fc2b7c56b0add10ae2b587fc8677126c24c81491b7a1b6c23d8cb308f207bc19d842b1982181628a83b30a210ff61fe86018ad6231a1fec2ed05e215c420e86010bde181446588cf0f8606ec5d888d31bfe2334240843f07fa205a302c2ed05e215c420e860111de235c3e48113037628d414388228c0323a42fa85ef06f215ac4794379835236d425f84e5088a0de22bec40f0c5915be46389810ffa245c47c8979052a06ec08982f51c11159e6de847a861325843f488b5121a23a4089829505ea0a9c334866b0cf21a0c3ce8309029206ec69a89668a8312d45d2453b8b8a3ca423e427b84f609dc5f0441d8bea0bc463b836306ae37c420e82031c063c8229cc7cf037a1f721bcc37909350f6e67785c508ca119c65b836906ae080c664855919723ad423e41a987b606a2126c56f049914de0d18d9a897b00a425e452f84323892295c41713e90e362fe838c89f3104432b438980663c7a0bcc38902f1135e1768ed4899b16e468044c98b6e2e8a25ec017163d10d609a8eb8885313d4646435d853a31ba04cc09906b9107e0298ce2883b046408e805518ed034e0698a5307320e441c58a5081a7034c20e83a3073a295220ecc650752293a069c0d318cd03d60dd80f487fb0a1c07a43d78ae2357a06bc5fd095a0bbc6c680d687ab38642e943c7895a33721e2c4f31bcd06262db818886ef11941bb8466877b043c306438d895a3cba14cc5730c05034e0698c7083e7156431a413782260582085c9870afe262201dcb9916ae04dc5254011894a15dc1ed83550811001610981d700c2092401d807f0c9e001430c864900221b841fb81f3053215c40858cba86f70b4c097415189860542117c22f10fa2a2a1bccdbd19710dde272892909d1074607581d086eb11f407d8e8886e31534738433189c20b42197c10d1bb50c962b88aa485f716dc6f042f78b7e0b2e2da8d36857f121424788690abe131442e42bd8b721ada13ec10d02221f4213cca031d7909962fe85f905b909461ad8f22845f023c43e8b3904922d0a111c24904862f02110c7bb021e043445c4217894a102a103c42508f1080e796849c83eb013405341e983d207d44ff821516f907d610f821313f907a65bc89fb04322dda0f3c04900ed07966db851283b7076c6098bdd042a29920edc7a9145a088c5df41bf9d9e36da0d6c4f30ab638f20cdc10d1975062e2cf89dc8313043c6f0417b8056006c08c414f910610f443b4129891625ca004c009156e2a8c1208aae824f06745de40f19dae03c456b814113d103c609d8135139d035e2fe82ef1bc9034e52983a114ad02be0778ca480df2d4c59a406b8aea2ee202fc56b0acd010e2bc8514806f16b466b40278af61c42010c0211cb50036209819b0d41002e17783268013002460d824517a1002612482431791001e2f68ab4800703646ce4001801226b470b8001000603ac53580091e25000e0038a7b150200244d68a73000629bc10c800b14fe12f453c83c70109002e5408009135a00040768330800f29cc0018a6f04de00244d68219000e183c3498d0f0312002c0218203001e0dda005c0070c1e1a4c0c48a73000629bc1378009135a000410c8d0f001a29fc078841106e6003c10082ab02f9001e0068007025e00244d68a73000629bc10c8001019202dc05a800d0b9a2a041cc852b00de29b401b812903c6188c53c4003801a001c751812e8003000453b800904ca26b2000c001000606b453d4001801629c4045800314f601ac00380c700be000c53d800114fe10cc561400b800229fc005800314f6017c0138a6f04de00244d6821901a6017404183710d2e1464309808514f20cd40578997158502be00489ad00be009c53783870579021601b83a11e8900060018a7b00d6001c21280011a36035a000c00314f610940358009135a017c0138a6f0432001c0008d5914e202143528651024e33ea042c18b000629ec21280850a320e1419680af14fa2a1c003806b1ab229c42b1800b1aba0f52042c0af14fa2a1c0018a7b084a001c035818b1ab229c42b1802714de002c02f8009135a0864326864f0d4611341ef83d68003000c53d8425001601ac02f802714de09bc00489ad0432034c003800106e2053a000c05f004e29bc13780d3015e29f40428009135a002c543800314f6109410c8001037e2a1428c817b150106fe543858f00bd06b60cb819b17ad062e543800314f6017c1db8d1882530034003812f057629d2057c00314f610940358009135a017c0138a6f0432001c6ac8d3314e22a141db8dfb0a32062c3268a791a1e00dc30782f707462a02005c009135a385c0018a7b00d6001c2388a830826106453f8d1714f9000e00180af0015000e00489ad00be009c537821904de000c53f804301a62cec30041278556003400381271ea1010e29081ac801704a4033800b082e010c53e400b800629fc02f802714de09bc00489ad0432034c00582bf035b147c06b8a868087000c53f80071a2d000e0138a6f001226b402f821904de))) (q (ReplayFast.packedGroup 6 0x132415385a70b522962293c55f06be17742f6846489ab13dc0ee851082b3056456f415f8b1a16546204159952a057c0ac8a90887317f427443c18782079a20dc5cd08f9025e20783e308821fb404b43c19c5e0f040ee841b0a5a14cc783441b8872106c26a443999ee10e471744d59c5e0f040ee85351e0d0f061e084d48a472024142883289ab135402480b50d79135626a8cf703ba019438a820d0a662d6226ac1dd09aa082a272c33709c913560ee84d5041913961ad83dc89ab0ed437b44d189da068c27243ff87fe3722267c5bd0d9d130e2dc8113052111765878b810931114e2af8cc68873156c37b441d885e0f7220dce0b0a6200b4106441999663a2a0b1c16319651006243848310d50ff65b6800087e731fc2c78c3a8107020c136869687df14ac6ad8ee287b717f419582c100150f662d785b10a7d0de60bd875e86b306d4733433b867622ac45b433b891e121445442f58b7e0332174c43d0b390b7619a8eb484fb06ec73342778ab62982130cbd5185a084c5fc410581a20412123c56b13b907662788522837315ac78c418d93a204ec56c41898272270a0b2c82f0fe2043445f41639d6a28aa0b0ce9b083d05567038cf2816722543e4811311dd02060408419016504de20d862c820b0f8c207860881431fbc087810d117901662f785f500b20bc469a8dbd097e36d42f9847b09ca32cc23c85c9192e37ec1db850e80b3016408280a11182058c48a40a185da0bc405087d7031a2292050c5f505da0bc402c80a1026e1734082815502c206240c681650f99063609b85cd05da0bc402c80a10b7604140aa816311aa0a543c041899d7e22620b0c5b505fa06243e08161114906260c689030312235a0c6c5b505fa05843e687c90313179c229416197520b744d041558ffe260c4648937123223ec0dd85b90371041617682f100b2028409b85bb0b92173408288c10ff224544ba88d10bce323a082c10513e205542f3833b113105560aa87d7114a30e4496415582aa1f045ed87f082ab06ec6e88d3f09063d0a09bc0a105da0bc402c8137020a073c77c815502c21fe43e687f10bce0af20b0c11d021a26340ec8975091606220aac8c1113222fc2f3848302c104de2fa81370936028417682f100b2063477c8df1021216d425a8247118222642f38154848f0764598891483b312444fb41b98bce0bd469f418d919224640b1c2970bce39f46f841558922091a09bc2f106b21a740508137113224546f8833a826f0de42da82f106b2130c0aa80f3092e1a7425a8dbd0292028417680590bce1bd433c8163114a248c17482770efa24c43eb85b50dfa190436586c51be224b4566827d026e2e7c56e84cf165606340dc857c82c701641bc85b505e2179c36586c506b21a7425a816311821f0426884831be222fa0b1c5e700b20bc41bc866d03de16d437a867902920ba4179892304560a5c1ac84c3141a1a746de847d1be2058c3fc81650fe2120c0ec8c4c82c716d437e864105e2323c1fe81631e3a023c140826086f30bc41ac869d0292028417680590ffe260c4648937123206ec2dc85e70dfa19046f8813712f504163ff88c9123225ec2f3810486b30bc42b3430990b60a1c49b416585ea1f22050c2f10142171469a84bf0acd028617880a100b20bb4184889905da0bc402c80a1061217bc2fa83db12260c2448185ef0bea0c243e685b902ca1bf435c845f057a24241a18dff12090596089863f0b4e243448a82a7037627bc33884c902ca052436483e706b2126a184c5ef0bea0f6c18487c10bce0de445f85b71182360c143881486f32274450889f06f237fc44d43799e321b142db8343087212045cd84d502be1c9a184c3db0bce0c2459740a18b8a17bc05085dc82c316dc78c86c50f8217a432188c10bea06dc0878ce90a8205820c4c10d031216a465d4309821a04443f8422595de271c1128ae6835306a45c4858f175906a62ca858d171d028617682f100b202820cdc5b1066102862ac85ef0bea0de405083d9035217141c2853b08ee11f425a8dbd093a2f1c0cd88a5125a0c243eb419b978e066c45787c1117e230424081bb1cf5066e1e88bc707de1fc4489829703350fbe2dc8bc706121ff42b287fa861316e408986fd19761ae42d4829708ba241c2408914820b044c59740a18bde37fa02cc5ef00b237fc050856f097e0bc420e8571020909762b5895c837f122c4ac410592e2188445a40a185e217d40d480590ade0c2420e82ed0be62b6c12e835b07de145408284010816125c05084bf0b6238ec01081bf1b6e11c408e8106820b0d6c0d484c3097e38ec1db81050786008424e81bf07e62ca21f7c5f505e20c240d485cd1c7607e428082799cb63af212ec2ed05e20c242b784c300b22b6c2fa81a91c7617cc12e8105093a0fbc28b850f03f209e40338471037d09e62d885cd05c61832082c5cd0209097602c85f50bde17cc1ad825104ba102a082cdbd141a0b8c19840598ade130c18485cd05e20bb42f780591b7a28340aa847d0e8e36a475a81050a4e0b442ee82e280b315bc25f82f1061210742b882ed0bea17bc24e80590c4635c42e68e0317023ab43b840598bea1274178841d023a0c242b784bf004238ec2f981a904f213cc6fd81bf1d9e07e41b380a100b23084781840a8c47073c08e82e312561fa45b98b9502b2) (q (ReplayFast.packedGroup 6 0x1b7e089898f191d0b6e3958adb0aaa20f40aa85b50a8e1e8c40d881f0bca37cc16d46bf8bca376a2b4c4bf17c9153e2a785690dfd153e2a785550a921cac0aa85470ad21a066768701088915a6395854f1d8617c4677872a8a9f1afc10dc21b0e56055437185471cfe0e0433a83610a62082c22fc0290c9511161af881d10a617942b442db89861c9c22f421b8e56153c1ad85471e6e13dc128857704360b6c257868085b71cac2a7844505b5153e39585d50a9d15a62da85e9052a19cc38882a48a9f1cac2a3854f08ba1bfa2a7c5550a92086c43a872b0b6a151c22e854f0ad217a433987fb0f1e21122a7c5470e5611742a4815511ed11766938dd484371cac10d85471e7a11140aa85490aaa20f4379845d0eb221143d5872f103911762aa88148437086c176872b02aa173c2a387590d7e33b46f58cef05be00dc1ba85ed06fe1b7a16dcadb0d7d086e395875f0436111463986be84371d7c39581550b9e151c22e86f705b6381c1078f3d039e153c6d08b7f1706086c376445d8ebe151c37f85790e2e36d425f84a114361174287475f82aa1cac2a387599c0e1d3e10586748e972d3c09d8a3e8cfb2b8454989b916dd0a6e14d867c8e93122c4bb4745892225fa340c68103f51d0e2f28e85090626023a0c4b10e7b17241c0837508cd11fe0a88e6108fd1ce60158e888e6b23d424188ee8e63179447c46758b9219d235dc1130d751cbe14a8c8e8e57154c2aa883a8e5315ec6c844cd89e61c4a071c0e3175d033606684cc8e4f07bc39340cd83de0334393c3411bad1c862b5857310dd1c6e2df82950222122c72a462786ae189a360c3551e6d1a7634e8be684bb15c412e454f8f4a153c36046ff8aaa1bfa38bc69b0aaa2b1429f46f78aaa1bda38ac5490e011afe2aa86be83cb045408b81e48dc30d5c370471386c63cda388c1ef0df91c3e3a384f70c691c3625685fd19b119c66da8b810ce11c062b5857112d11b2608887828ad317944c241558aaa0554376453f8a9221120aac5470b9613cc386870102aa143429f8e8682ab1c0438684f30b961b8c2a3856902aa0e04096847c8ad315a402b86c88e1b151c6eb84f30dc61c040d683510c551c062a9883a8dff152440846d5805a1b5237eccd50a2d1a6e2aa85490d36213237cc57902a91bde2a488308de7179442c46d58056006c67a85790da91afe2a486bf10991bb62a488548a7f012435e83c11a3a14fa370c4f306d2190a36fce2d19be113a340c01706d21ae42a38ec70dc6143c2d686808db71b1408c46d58dc6151c2d086410a1d1b3e09682d48d93172c0fd84d50ce91b162e68ecc8d8306d43e946bf90221eac5d888448d731b8c2a385170a221ade1b486408d4b16c46e685108d4313d40b1469d87820f2a1a7c34f0c4d1a6e24188448d2f3b8421682038946080a344c05904d11a0620f846a883704b420d4671897e1c7a104c2091d8919a60a981068ccf10f449d4665887a1caa1dec48b07790dde25483768caf12ac276465585be035a329c0a30966060200ec48b0039002e2fe81c90015035e0e4878701ae0e321bcc3791c051946328865307c60f8455c465398920f9c55d4651957a315c1f28c4a816f0bc405b464f9ad6098a142c28507a9058612488008157038405540138026058220fc013083d0556009815481af004c06b41e580260792326c0130d11192e0098e808c93004c68b464780263bb2321c0131d4119060098db68c7f004c76e463d8026286231ac0131d81130600984c08c5b004c4f9462b80263af2313c01313c1188e0098e988c1b004c61045a180261c522b3c0131c3d110e0098e2087b7004c6a1423b80263592063c013018d06ee0098442805f004c01740f183760c92066cc090b4231aa060c57b16c502de2bd80a304d102a62de82ca80d317944aa40678ac21442032c4ff0b65004e72b801280430a5408480cc8027004c39a401f8bfa0bbc32a401380262d8200ec11115f1004e01080a90c1a01a4033801d0212189c084801f002607ec05b828f01820724032401d816e0a3c060801d05de07241ed8e5a803b007c00981fb003a1c3408c870f03e2188a034c4a9095a1c8438787170e361d642aa848b0e89019e72480c080cb01a403281e900ce279c59e813d04263972054c0f10ed6183438980c1095a0bbc2aa85fd016e004c00f85f70af215dc147873d01521d9c11d82831b86159c36a87650ab60022306c60d018218a62bc84a10e81183605b828f02ae0074009801f03f6046430686230c4f37a43ac460d8026183400e8157023201a403280b7051e007c0fd879503e21d3c2ad8de90e921d2c3a185bd09163cc2311c06900ca2bcc4e4821915ed18360ab860d1e7a1d62306c157016e0a3c0348065003a004c00f81fb0c1a0464310cafd139a085457b460d85061ce2078c0f105560b7a078c0c10026019c03280f1003a01bc0e481188b77128c235459d9cee2c422cbc9e50426278a2c7c14102762b52060c665018116362a485668afb15e46d545678b7a159a2b7c57f118d159e2b5857f07a90bd614a82f48acb0bc4051857b04d5134e17885791d39030674880c08603170c2f040c1816e0a4c3bd80c100d2019c180876d0e6a0a1c26945438ad615fc2cb4541843e28a229dc1c51d1d14ce02a8e3e8a6316c42d787890a8513260f78250854f) (ReplayFast.packedGroup 6 0xba461e41ed8a0600840f684f3101a0a2c0218dc90ffa15e41768269011613cc02185cb13f209e23fec80d0af20bb40f684f30086140c1458dc9058209a22fec9dd04ba376430041ed8a06173c406857905da0a2c5af85611b9207b413442e985d225fa13cc35704f10ade2e584f304f1007e2e584f3003e002c15b85b28a0700843fe84f3101a15e4176826304d6010c728805105820d5c32142c19b7208f20f2c2ef096217f400f878700160adc16085610bee140c0f2861c8a07140c2d947fd8b9e1ff4406481d8ac22faa40dc43b12d52036066838390ea0e0a36dc4671b1e1b6a400c7551e4a1b6e0bd86da8ffb15e417682630ac21fee703823c8fd315ac3f4462793f2189a3f7c4b100861a5c23547ed8af213dc320809f09ad1fa62b8890a8e77044c39d8ac10ba11f762d289dc8e2b15ac38a4247848e231a3eac55b1bad1f4e073826a8fa301a436547cf8af209aa3e6cdf1024705ec09147c985ee23ba22dc5b50d9617944b743f388b60fca327ce310c9d1f0e11e877488bf122c22f43f3925a21fc4b083f3128d117e3a4845f12f11f062ad845d1bbd02f627f80bd0c811e76249848b128d1d362b588608a471e742914725909e121442440a98152277205ec0bd011602d405f874d0d7a1c923ddc6410b651c9637180870e4902a605481288f6b022c04380b513291c9600487950e49038e0718da104cd1eb668284b904cd1eae3d7883f012220223d4c463144a084c51b479d850e1e723d2c54d12f91e8e4b2848512bd1e7614188648cdb209c41588290cda20923cbc5731c8d1b7636e859a8f1f15fc25640d5805e03ec23d4035806a03523c6c3fd15e91e2605487488efb1df43c481bd0fed1e263be87d4849f0244127478596d210223c1cc5f172e04e45aa4781943a25e23bacf3504c508b63a8822d0ee9085664382148e971d2c622477d836e06d4497477b8bf217823b8ceb51de11db60a18b968ed736042e947599d6a0e143ac847a8e7b09140a743ef87ca0fba1d5c73d07551136077842708991d9e2c181da82b305644d84765943e2c8c590475f9392084c4e54207994e081c2264759818a340a33ec4650be2145201dc7050075085649f843d129905660ac82150cf90e561ca8a208e9f2fe409d8b3e8e8328941c58a228a37146c28e851f18a9146e5f9851b17fd1cf639e8a270746300a39ec3a9073a288a1cacbf3072a2fda2a0c5411cc6285c10c8bce8a832fa42a08bba8b3b1cf410c859c8e7b2c240998b40875728a460283a118190e965148c05071e302a1cfc3a50e7a0eac1cf8a408e7b29241d08c4e8e6b0d8c225415f82be321461f859118f91cc611684ac8e5f31545ff851f18c50b4610682d0874b317452283a518951cae2538df889a31904315425f89a2097a393c5bd02511c6e75d80b68e2f159438e887b004e077c5ae86468e2b15c447247118116021c72246ff868601a2363c08b010e09a235fc55b0e9d15b62e785608aab1584703420b8aee1b1c79140218d7e082c01084930916124446e88ed1e7a23ca010c20b0d7e122c4bc80210d7e1244249820b0aaa3cf44aa45558b7e03342e986e50cd615543fa40218d7e122c1058979041616fc06684b108ce0084463420b8dfe1afc24588ef0d7e124424986ff019a082c2548cef11bd082e63985e511b6238c1af856d04160b2c2de88f08dff033437bc5e50ad60bda35fc6bf11f21afc46380cd0b7e1744372866b0d7e2cdc4bc80cd0b7e1744372866b1c9604246f846ed8ad6378a36fc50b10f51b2645d85648d833c6440746bf819a091e2f282468d4301e4022873f1ce51a6e6f78de70d2f045c08a86408ceb37bc6f38117022a3b44320466d8afe0f5a31bc38f1491183608781110f6d155672688c68a7713cc35044cf85da14ea22fc56b099d036606c845e888b03642224549896a183229fc55b1ba914de2ad8674878f17f41e340378abe00da264c0ed0a6d12f601584bc896b13d436044ad8bca390223fc02b0c6d000e0c7800288bf10446c54445831e3caa200c5e70cd9080e101887087e710ec64442039d52100424688788247080c1ee80c502461a5a1dec5a50bca3a141de87fc87072f1c4ee421b80560e0c744420b870217241ba846882bf057c1f940cd8a9215541058155103a0554105821b0e621cac2aa85470a9214fc79e844510360334406444584361cac79e869a843715242aa820b02aa20740aa820b088a1cd410d85e511da2b14463421b843616d40aa820b088a1cac56d845f0e6a15242aa853f095a339c25a83810b9211fa256c8e10d92223222fc73511222b1447544458e56153c10d420b8e5611142a381550dc619d41c085310416006422f44458a8e1cac2a485550a7e12b40aa88530bca1bfc22284c88a7f15ac4298adb107912b610d85550e56055425686f30e821a6c70d44ad843612b42aa872b0d7e33bc29f46bf8e361bfa34dc5550e56151c16d848b0a7d13262df872b0a8e1a6c35f89c509921c5235fc69b18d51a062f585ef04c5153e2588cee85b737541c0845d1a3a2dea10dc2db04361bfa16dc2db0e5605542a385490aaa1a0416d854f0e5612a40aa873c85b70b6c2aa853f0aaa15240aa87ab10a6207414a85e51e7d0b6e3958adb02aa173c08e82df0aaa20f416d86bf0f4e389c3d646bf852a1b7c423810d0d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x157c54e86df0d9106ce01381f70d91068e01380a309660bc40a98e61030613240d180ff0b8a21ec0e885b30a0a1592013c02707aa06cc28584eb10f6108c1a781c50382031a1a7c1b307aa142c0fc82f119c2194c07e8aca8367009c2598565069e114417880a303660de41fe44518af2369a1eac3d5004f023405a80bf0f0e009a1eac4b505e20f542288ce101fa194a228c4b30af21fec6d3871c804f009c275835b08a10a9e2db82a68a7315ac2b8893c820f16c408342b7856e1e3200cc0191b3114ce3208f368a6316d461b8ad28a5b170c64c45038ae6399223ac5e9186a0b2a141c5c515520fe41ab875906e9093614181f1049a198c75841f783f207dc01742c581be2eba0ebc2c508ea14b415c8530800b075c109800504de080225fc185030203f408f44a18ab22faa203c087011a101a223c577088d0a462dc82908873103c0dd44358922122c421440f897e128421c43e188de078a1e9c3e11d060f4a201c53b18f10fee74d8e1087c3103c1f0870283130504201813b15a104f609e8a89031210d41fd4189951206244e344ad895a2d245a58a8d068a2d1a256c13917122a645c28345170d0636526818d028204d44f5446380f206640728f0088bf34143e98078836f14e40db81b51239117602e8063148506762f785ed000e060c0ce8efc88b70d8c791422d845a1e6a226c6e3011a022c384879a881713740e641a983522eac5d9859117190ba61748602877b0ef42d043fd8af23b521f9c4f503c90f56703802f03f215220f2c5cd0c46079401743bd841a0a4a1c6c57903f20e0e1b48b5e86f315e427b81f70a290d9e25280c085271734149434f86c61fba195c5c70ef50c3e4c48eab130e13c425642ff86c6082a122c245182d0be62db85b911510bb635b801c85d315cc2b58806859f0d541b38622859b1e1422542c18b8e138416642b780020ff41248b0c85270a7c764428b8bd617cc19542858962045c299861c84f31224735426782162b2461182431885097624188be8497022c0438266840703a420541f5869e2aa20d9c0a305e212cc67081b3030106ee2458d96836703f474f419b83763b520cac02b0d8900de01b852681af10b41bc40a98ab6117204dc55b0d3902060ca808080e30a5414b881680a3283c1b9400b8042002c054807100a213cc4fc804306ae1ed415b4051815213cc03880430af209dc00580591b723b5402882c10eea098c04d829280e30084054807105661b8463b4071815201c400580cd0f3a21d406b85d70dca1bac35a860b0fba0fca0c5c62d093102a6054800b03da062c0fa82f103360d7c6aa87ee833702a40fa82f10af2002c01085cf0366010c3da85ad09ee066c096823d0c82027c13441b3815207d4178800b0042062c1b083510f6a188c28180cd0b9e160c17181b30bf907d60c580a90a9e07b413c41e5825a0cc20c5c1ed0152002c2e785ff031615f401080a903da062c25881e51019062e2e781ed0016033405485ff03160bc4395418b90ea2f1c4ee85cf0406246c0c58727050906ce2e685790766193c17182cf03660bfa04bc0d1012d07b63388020837701343e140a9815200842ea84a30db5066e171819a815306ec01080cd0a7e02a20ddc021019a02a412e86010e021cec2de85711e621f92054c671015206b62cf83bc81af27742cf80d683171e04243870481af17443728c6908b61bfc742401f88c61ea450a400b8042007c0c5800b0faa06b413b85f106a20d7c27982ef0496190a005c01f00160d7c554818a803b1a5c30e400b831603340dd800b05020c3c06b801c8017062c00581bb05e615e4177826b04c634141158e310e1a117c06685d70a821b94375867b0c1619b46c288148377062c00585790e1a06ec14080cd003b140c393812903da16341ea88c704ba00743f441bb803e062c005857905de098c7288e31004206ec0fa8042837717342d886cf0fd9002e010800b05f2062c00f80cd10ea2f1c054878703760f1a005c00b0502062c066887505d20e0c39381ed07a9002e0c5800b04f32f1c0668875015107d61b083510b95062e1768281003e062c1af87d5089a033413c857900860a2c27b846903ea135a13cc8750e1e1b5c37282790ba50bb60c5801f06be0e343ea844d019a0bb437285d30e8b16f43a2438d803e062c066835f0bae1b94176880d0af2010c14584f709ae07d46f542ed803e062c1af870f0af20bb41c682628e1f2f1c2da870e8317007c038818a8bfb318c0f6c48b0f01062e226818b0e8603342fe418b819a062c12e8ac50c01062e0c581ec8e1f21d4365444d803e3cf42268071003d1136314844c8bfb1e2429fc48b04b911362268bc710ea03343c4444d8c5220321c6c04309ee08f20f6c3bd13b901c629f87c1035a01c200fc1ed003e17f41c680211b2612c40f2438d878e11341c645fd8f9a17f237ec3570d8a02f61b4835709a1007e2fe801f017919f62bc870c803f12c40f680210b9e007c0f2c77f08ca119c1b48357022a134200fc01f03c902f62fe81ed0042173c387877f017a13cc370867c817b1b6c2b085f10dfa144476383690d8a02f2387c0210bfa1d547928e011002046401186e08bfb1e740f6c1ed0042173c281880d0af22d7c1ab8369097a0acc3f686431039172e311870e8a0703345e385fc85d336b41e342798b7a) (q (ReplayFast.packedGroup 6 0x1acc38184c5117600346ab819f0e9d003604a8b7f06320c8411f8daf0c2e2fbc0e0863f001a09ec13f825517fe17dc202863d02d62bfc5fd804116e100365f780d100fe000c0068bfb085a130206dc003051d02765f78089011602345b88be106920b943b74051802a28845f18aa700a20f9c30d86e907ee08fc121834f176d014651083410c260e24612805115fe014c5658aff01f61d3a00acaa707ce00f404e80150092011c5db8aff01b603ac5f18f1b07ee0c7c30d800f1c2903ae1f3803d012a2dfc06180eb0cfe0d3422c8bf881d70f9c068809516fe186c35889af0882055c0ae84c5024e2dc206dc00300f20eec5fc834517e503663188146818710542098bff0c7a2fea04ac003059e288404a8b3f026234f457f409d80061af204ac09515fe04fc5fc4097800601e204ac2cf1442000c3684085944201460a08bf8800701441698bf7010a02545b8849b0be217d4252809d154e056c0ae8b7f15fe03940758be30006014c02a8c25176e09ac5f8824907ce200a001c003010a02545b8809d154e057457f80ff00a23b846a74095810a055c00180b9141902161698bf700a22fec04b809516fe03ac07280c3154e01440428bfa812b000c05c80db17de036404a40db80a22fec1698bf701b611141838be301ce13aa06dc05117f6063c1698bf70996104c06d40c385a62fdc0288bfb0826000c05c80e101be2f8c5bf84cb031e030c06c8bef060e111406dc64503a612da06cc103058e04ba061c0df01ba1faa028c0c301ca2dfc0288bf308e202565fc8139167d01460288bf101ba2a9c01e82d317ee0f9c27c86950d46186404a40c380a22fc41698bf71442030c5f98bf9068a027455340c388e21d3a028c2d317ee014420a841117fe2fcc25d847117fa030c064c74f1441030e16984b517ed01465fc80510006030c51081430e9e05045bf82c71ade2bfa061c0030b5e02d402580c308fa0cd43118cf88187000c2d782c7020611c47444051817602d45f7809d154e01445bf80e50ace28845f1827117f2030c0c98b71028236cc57f40c3944200cc5f1807f09be03240e8862480a32fbc1678a2100962fe41678a2101ce2f8c138809d154e01fc00184df05a62fdc05c80b5027e04e457f8b3f08e2340c5f9862300c60cb4028409d81ba037c297400397f2030c5108003154e037c0a18b7e8007030c5108bf900060b4c5fb809d17e21d3c1a283fc813b027405a80bb000603645bf8567018628845fc82d317ee1d3c0a08aff01f611cc2388339083e00d45f9409d87be027400140d989d6030e0618bf317f203945bf8003027211c459f40c381ba2a9c5fc800305a62fdc0618bf101b20f7c1f18ef517e903661698bf7082203945bf8bf90006137c06c86b10d5e348435186191aea025606e8aa701ca02545bf40c381ca2dfc06e8aa705a62fdc1f380db01b100d65f18bb7006a34ec1fb409d85a62fdc1f18bf507ce3bd45f840958192025429583d480070b4c5fb8bfb0006025e2638bf8810716545fe400397f6101c5f98083154e000c5bf80e501d60216042809717e902160728a21006603ac5f182d317ee104c26f80c9010a11043b186af184a1864374823f04860d3a042c2d317ee02ec1ef83e704e5000e03f806305a62fdc20984df019202ec04280030d5a11041ef83e307ce09cc5fa4085810a0b4c5fb841309be0b3c51080e717c609b45f0809d0d621abc690861901863b8c5fa40c385a62fdc06183f71a1a2eda061c3df07ce107419b8bf0813b137c1698bf7019211042ca83df07c62ff41b98bf4810b2ffc228853e8107101c5f98bfb010a2fec5fa833301be2dfc0c780e117c6018c1698bf70826137c064809d17c2030c041409d97ea038406e82d317ee027412b80359442309401a8bb6813b0ccc1698bf70826137c736408581c22f8c1698bf70826137c06480850c1e185434986b3013a11042c8832d07be10745ff408581c22f8c1698bf70826137c0648085088216542c883df17fa2ffc1b9c75b0e4614a42d94273998a2fc204ec4df05a62fdc2098372810b037c5bf806305a62fdc20984df0d621ab469080850e5a000a042c0e117c6037451082d317ee02ec1398bff010a0f7419685810de102160708be304da2f8406e8a2105a62fdc04e83f519a22fc46128084880f101c29fcbe301d6039c297cb7f09d70b3c510440785a62fdc2c8859517fe101c5fe4097944200cc5f182d317ee104c26f83e3012e1d8c11f8243069e309226fc2d317ee2fe41d4839d07220e9c5108bf117e62ff407384bb17c616445ff43d587aa2fd225ac0e70b2a2f8a228c2d30b222fda203c0bb1af50ff62388bf287ab056c24b8b70869f33445f042d381d228840768b7f059f050c5fc41d18a5e142c61241c7830608ac5ad41c59d4e00ba0e1c1f90f7506ce2bb85c707e213cc16785b2834718343ed810d1151010e3d3810d101d009e31182d280232ba40138ce105e2194c07e8011016e2dac70840119d76009c67082f10ca603f404485af0b5a280c0088549008617641ad864b0ac100460138ce105e2194c07e8089014600440fb4027814600440d182f10af2326c0518579034612cc20381b3004e351c38b41b3838e070c17885790e32137c73081f71461068e01381a30bfe2ba20d1c0271326071425a84b31376068c0d941c5804e) (ReplayFast.packedGroup 6 0x145c2f88cef04a22fb4003800b0faa25b44f8810b061d009e00a80270072144c3ea86068073009c682801504a2002c00383bf06c206ac07380e5005a08d401c85eb0be20a2c276852318562f2c60a873d156100e62888a6109aa0fcc107402d80b21f3a013cd05002a094400580070a6e009c35e81ab0a26145c5f685f119de011c1478f1b109220244098111046e0ada013c987017603a407385851e36012c41f83b51702194200ac02700921af405a864100a2143c2f88cef0be617ac37c8cd10a6621d41e08537017616140748d6909723414003805d09da12fc00a85bd02be1d0c5698434802b042c0168015190100b60a78267005a10f401c405d804e012435e80b50c82014428785f119de17ac1e08537017616140748d690972001c4c384ed00b9014601380490d7a02d432080e91ad212e41e08537000e0ed41af835100c61e4403f8051130d01fe35e8791016a012c31582de80c7001c02486bd016a009c171835f1d3e16840ef81d5076a02ec6b484b91a0a0f0429b879109ca012c4c3807f02aa2e5c58d8abf0e1230740498c2e804f0f0429b8049000e009c1da841b00c6020c35e82e10f22012a041c3b5083601fe010898680c7012401383b50836001c35e84b91ad20b7c67c832280bb04a40af40518872057a025c00300833bac397403f9d662e4201cc7a5109d00b62a6883e804f0f040138293005614dc02480071a0a1af405d80e915da15e410b83dd1a0a00844c380030ca220fc0ff88e6804f00ac01183c10092001c01385cd025a188c16a8d0509720b8c014823d061a393c5764027800e0b7a00ac583019a261c085854d0f561c945634007996e331c2e285fb002a001c23e812d05b1001e00a8cb70bd617146638ef3000e135401683c10796009c2d08479058638e2016cd310c0e1442003c0150b8a11f477985c50a4e32dc2f5802d023e14dc2fd8f051a0a001c01a804909721af43c880e91df206a201ac5170a220d840d580b50c8100b600a8ef30b8a32dc2f58a3d004f0f2c1b0835b079a109c22780b50b4219040f18510802b32dc2f685c5002a11ec24d878b002a32dc2f684990b8a11ec24d81a5020228bc1be837f0bd6331c15d87470c820f7404c80c6802b0054238837d0b8a331c65b85ef0bd617ec016802700a601241e784c90279009e66385c5196e17ec2f585ef06fa005401685ed0a4e00e401a80271c22004425e4035996e17ec6638015007217ac2e285ef06fa00b428785b107c211c477985ed1c76070c0838669092e073c01a8329077204f201cc01507c207ea01ac1fb047a1eb407183ce805b0d8428285b31b9a0b643888622802b11c465b85ed0bd6171429385fb1de6145c12883b506c200540e7833f024204f200ac3b3196e17ac2378335005a0d6c1af80150a0a0fea00ac0150c6900b61d98cb70bf62ab42f785ed0bd611bc19a8d1f092e07140f1801589ee1812006c4251a5d000e04a8b7f002a28843a78bf902822bfc07d819f1b6234d404a8b7f002a28845fc814115fe000c3a7819f039a059c0ba800d17ee192424e4015801a2fdc04a8b7f002a13745fd8bf919262fc404b83c307722ff45f98ee70d2a1a3c69c8d6915fe00fc5db4015812a2dfc00a8d3915fd009e232811c802b2fe40068bf719262fc404a8b7f0006042409a8b3f033e32c430e80270bda12cc00a864917e900565fc8015154e0f940df8d710f45009e0068bf71926042404a8b7f17f204d459f8cb10c3a000c0cf8d451e0a2fc400a8aa703061e2c672892b070e0ee438f8bf3092e0fbc5fa4015812a2dfc6828014801b0034682800d012a2dfc00aca21010a2bfc3a7804d02e100360068015019100360068bf1000606aa00ac09516fe067c0068bf10006009c0978d03002e2bfc00a8bf9028228841da8074802b2a9c04a8b7f033e009c00a812f0046030c0688bf300c602545bf819f1a062bfc3c58b7102ba04bc0798029005a2fbc31c8034805b067c097802306262d942214027802a02545bf8d0700a22ff43718aa7001a2fc400a802d0082055c57f8039052602545bf819f06f60a7402e8335004e2fe40258141144101765fe86e300062fcc1c98dc717ea18b4323804b1426288415a851b085e3332028c00d17e200b457f800319420212020caff05260aac04a8b7f033e000c0e5830506262fbc1bd8ee9053a2dc40ae80f7006b08f45f0402d852602545bf8015001a2fc4553800300aa00b46508041006a022c0468be117ea352c510803301a210dc709868d0c362ffc69084bb17e60e547714041944200cc02a8437066e0cd45fa8bf3072a38cc664402d801a2fc402a8293002a2a9c04a8b7f17fa1b8c0aa8035005a0cdc19a8bf517e6332474f83e30726331c0fa8353127d00d602a8d07004d00560068bf1154e000c5f181ab144200cc00a815717f20ea40a08aff008200d4041404188fe0cd45fa8dc717e500d604a8b7f002a000c0068bf1035628845fc814115fe1d3c6b785cd02e603ec1d48157154e00cc02083b317e6371c5fa808d17e611dc20f803507be3bd2020cbe3154e142c2838bb7184a09ac0b04015801a2fc400181ab14422fe43a781411e4e2bfa006c003001a0e1c1d080791441003655383e7068210dc04a8b7f002a01440068d070139003604a8b7f0186288402e83e71a0e036c11f8daf0c3e))) (q (ReplayFast.packedGroup 6 0x5cc01e406182f61d6201ec061007902fe752812e80c333943c58dfb08e2127a027c1031af900f604c80bf02a201841188ce5027a0c4418d818d026e053c138821913b6270c1568197007a013c6198367058900f66fd89d713a60004067803d07ca03b467a8da5069227641ce88d881db08fc3048105081a276407681a6817f17ec2e285dd046233946cf8335017e0314218815f02c204bc285813702eb0c6c09e416188f6040c032415f8032015406a41518b8a02640a88175066a05840af8f1082c308c476985fb0b8a05842ee417584623b4c2fd85c50bba33941ba816193962c240a18ae50636142c09b41518b8a0264672815102c20dd44e58b0902ea050c09d8ae515a2067c23b80ed081505d62fd85c50bba08c458089cb16122c1c5818143068a2b94000831b062e11dc06f81370a1213620b0cf41008a1cfc0f380b115fa00040b0824915e505460a8817380f201dc05d865c82a337ec0a88da5070a3ad406281791602272c5848b07160a2c2c26383d282a300ac0bd89cb1612050c09d8ae502fa2b42099ced30e7e11b207cc0f9129212144a1409983120262094c541027e04da063c1330a8102660b9870b19ca0a0c0ba80c701ee112c04c815112ee04440944151887e199a094c485025201b44a940f78392103a04cc9630132112c4ba843b00da044407c8128818f17ec1778ce5031237fc2e285dd0a8e22b403682831172122414488b108760d0c1d7869f0d4e1ad4063846107a204240a884a7093a36d40a9812f0d42112c07b41898bf638d20c1c6a10be2009a0b9c70b02ea05ca0bccd0308f505d617785fb051105ce28c85fb0b8a17741778ce502e3054438c84fd0b6612f4744812f1e721dc20b5c1411369058e09f81e882c32c1c0008b0302f22c020afc0fb02c63a6a0aecce50421056e1d2874107460e6460041579a5a24520a7c14f1cbe28ea0a7c58f0b39051e0cc80ed027904ce09b8189026604d42cb41378c421d7c10f821915e504ce0c48e5e826312b45c58b4d02622c42094ca5d0e7e2cb2093c111054d04866958914821f168c083c1550ba504060f8840081f3123c24489748087010c08781110f4103de52e8b6702662cb2079c055023213fc74d40eb88ce17b46b840e9806e2aa4065828281cf31cc00540e389e6181a06dc4fb0411034627984a081970d7c37e40c981da081a063c57107d1026e04d87d4818715646eb40b788ce17b465b40a98b6a11d2051c5b9053207c451c409d808a01e476982028133001c4a440978a9a30ba04ac57f110d024e17182d0811b04343fb40078abe001a045c4a909d102161b580839cde1442040c08119ea3692040cda507620cf428a407f89ea145203ec0bf0b1501ae2ba860280c71c4c1b18ed10039017e087810d111d017625982f10146071c05b40518956296a024ca4b043230c2020cedf149500e636c86fa804f079c22f400f8ad615cc4404009804e002400382930072010400781550daa017c02e881300a2012401780531bd60004088884880bb003c0138003000e14dc0aa89870a3e147400a821d00b9017e0138293001200e400786d503ee3342028c027002a14dc0078155000e000c4c3851f0a3a014402eca4314960dfc2c44051801e009c00180070a6e05544c3851d05560e1c0288583183d01262e681e2801f01040138003055600541c38a490092003c55f805118390106013800900720a4c2e6804f0c821be4019c1e303f5003e02480151492009c29b80090072000c155838703be095c1de8abf189e00cc1c486911aa2183c3088c2f18b2343c347826f040a0804007834707be2e0439180408093173400481e30072009c1498537001201240fc83f30df10126013853700720ef46278015142200240fd8d4d00a616246f58b1b18c61e0422c8c5e8073009c00182ab002a0224045807d010e02343718abf1492307462c8b75019609d401c804916aa318c0c880f9026d01466a483888073005401385370072000c04586e3183a09d45248087157e032c0448b75011a3164030800700920104226847118be31842488080809302fc01385370b1100e604686e3017e022c3c985890e11009e0048015070e0774013851907021afc155845d007202240458087011a1b8c55f8a49183a31646298b7501963c3420b86991a4218bc3b98b550592311c0c988048073009c279800903ba1afc00a8b590702168405483c8804f38bc004c2510016001c01c80090a2e17c467788490b6e215c16d89870afe13c4013880912da1cc44164009800e0944005803910ae0b6c4c3857f09e217940138809107e00241a0836106be0d4442485b700921ebc03583d11b6a199442740498016215c25e84a70c820cfc315814910420a6c416403985b609440058015000e042c2c181db042217342704027800e09440058009002a381c02c8bed17d615e41a0836106be16842798987041a009c01c84bd0ee900e6047896d0456094c3ca8857107e017c36986ab07d60fb41e8843d1b6a213a013c5791c0e01645f584f3041a002c277896d04d208ac01388490b6e215c3c78986804f042c3b34015800e0054128800b004e00260458087001200d62bc868880131b8c043808b1c6e00243a84027804e00e41b08cad076a005400381ab01ce0b7c17185cd083600d42f585f3064e33f423e4039802a) (q (ReplayFast.packedGroup 6 0x39c00a894103de21cc03588ae814b05542eb8745020d027604e81550376175a04ec155020e16f42eb87490ad21e72035c09900d5026e2bb8c188133336c373810f0549024e054859f0b4e3452048c83510ce0a1c4054089915e01a441d887303e215cc2984087989e18dc629402788c617d4013408189161cea03ec11113d901d61218249178501c62bf885680bb111c005403b837a25d201ac10900b900be2db85e8804722cc3df809110bd00660ab88c0801b0fe402c85d509620064142803b006a002400682e100420bf47598c45147e1d2c0a18d6f00450036554835700120acc00c84b1099e2f1c08a803500b20a142ea802f00e20dd420f81eb0e3615e47038e4900161ae4131800d007a085416f8281134637d2038c5c900b200641428115056600bc2ea80350aa900ee039807501ba060201acaa90962119c00485c506ea0cd408a800100fa17e4556841f01a203a200cc4b1001202243c583f9022e04540b680350b8a2aa423e833500fa00bc20f85eb003100d61fc816d022a045c04480090076172432682b1054207840f5803480770fe42ea873f010e01c404083f902ce00243c585d5013200ea038ce0101020fe40b3816d0962175400480590896024c3948d2900e102662ea80870ac202041cf403b8b0600ea049c0ef089615ec166408780121e2c04485d50a761554313408180120b7a03ec0591bf101965a88a45009704ec62d403f85be3172011c2fd007d0076012802300c900660f5868880131754004857900b21b1c00e812d017a006200ec0810e8e175429d401980322d7a004c0810e8e1414004801900b2007402585ba803b14142bc84b1003a05a4125404b8baa02043a38d090a750026040874709ee15e402c804b19da37ac1af8aa9010e0022025c5cd01020bac198812d0e8e13dc27a80190ac20e340f280e308521e6403e804a803315e400c808100b21d1c17585050d8e032a02fc05f0231006604085cd00b211945548ceb08d217c42f685dd0e8e0064043c501033502062d8829f010227e4554811908d1020614f82b3017901c619185fe80cb00bc6aa811880c30bac014c12d053e00a42e6809280bf017c1af811c80bf04b414f85cd0a7616ca027c5e9197619cc14b82a9105a07c443140439bb21c1a00ac5cd0702026c2ad8adb08360d441b080db002a32f42d08ddf016a113a01ec96d0022320a015c5c90435005e08e8d051a7212fa000c001002e00ac01e804f1bde212c2fd85c50bba157c2ac803d009e37bc02187b1094a20ec244857719ca030404e89db00e21aec1d0838f165a0204593404f98e6047201ec03d098a17ec2e285dd0abe20ec225848f087e269c027405180c20dd2027cce5107a208c19787b0807b17ec2e285dd007a214442585c51c0203cc3aa403d88aa047408885fb0b8a1774672855f107612244c8803d103220f4714403d8912115421d8343165a2c940cc8f0b19a604bc064813c805717ec2e285dd0abe0bbc2fd828919ca0bbc2fd85c50bba15640b84017902a00060c4870b013217ec67285c50bba0004084815d002e079c28584690442068c05981ff0756056c2128da519ea1ef40d3857f0f22304451683a3180d005e084802b002e03840b2846707fe11a200bc02b021217ec2e285dd19ca021c00b846708d20ffc05c812f0206019200bc08702ba00ac6828541009e339411081a3002e122402f87c4802f04942fd85c50bba08c468280590a8e33940ff85c1002e0c9c1798cfd055e040c33b85b30d8613bc29284ff06da056a00bc05901be05f46578017007a029c12c8050810f00ac682815d0161013e0158d0502ba0424672804f0a82031c0b18c33002e05f2027cce501c202ac05284db002e100c6a0812e80570424118804f06363d0409e804f19ca02bc2e2808704623d0408485fb0b8a17746728d411a9a04bc0158065070a068c2d984fd09fe0c7406980ef084102be0278579015e135c2fd85c50bba339401483791b2a04bc0628d9f147902be11881091e8205d2027c02d02ba042402780af018e1d4c03b40b18212031a057c04f02ba33940848f15015d013e0ae81090bf617142ee8ce5009e021c05781090b8a005c03b854100ca05ac3d9406580ca11a2057c17d025e02e403c812903d1021e0818f39017e3a22027c1090b8a013c3d98aa1026a08ba027c46908fa0b7423d400199ca0844000403d814a029c02c865e800317ec2e285dd013233940a8803d00023a24027847c8003000467285c506ea02c409b8e8901c208c418d808719ca17141ba85fb002e11f479980a508ee04ac2bd823b04b6361c069870515e2277c0a18b328003339411885c506ea02c400080ed062a02bc2bc826916ba3a22057cce5046217141ba80b1000203b418d85fb0bba3504067847d1d2611dc3c584ff09fa056418e8495081e372c05780d30eca1f62076cce50462051418d85c506ea1ce42fd85dd0a023a4c0fb8d41019f04bc09e400199ca17141ba80b10bf6177409b80010a12033c23b85c519ca0dd40768aed1b2a04f2076c5fb19ca016419381af0605033e2e2823108ee0c5c26c400186ea04dc05c8001009e04ba000c1370002142c0a781470432274c4ea89db068a2762058cf411da6011403c807703ce02c405c80e5002e04bc098821315c62bec09c8ace807b171404c8ce500c2) (ReplayFast.packedGroup 6 0x20e20a2c00b045904f60058214826f002c291413180160c22050c00b0141042e005810a825f002c759412b80163812094c00b190504960058ca88243002c3ae410f80161e7a083c00b12010416005892e8207002c459410180161f9a07cc00b114503a6005889681cf002c44940d18016216a067c00b0e65033600588828193002c3a840af801624da055c00b12e102a60058918814f002c4bd40a58016218a049c00b1221020600587ca80ff002c3ff406b8016217a02ec00b131100d630186f519b619e401a403d801600f2021c00b1115008600588c8803315dc1aa807e801f0a1c46b400b801600845e380090155002e040800b0032003c02e85e5019a010c30088c104ba2772021c00b0032003c02e8579008607bc066856b012501762bc804303de033463a88c70ba61b94335809317b20aa44768715022600443e3404384ee0322007c00b00320204021800f09e60172007c0c9118e07bc066800f0125010e2f2801909e6002c04080cd0ad6010c02ec05d0d7e077429b40438b9e24ac4ee4019819a029437280190b6a1bb46ec88c6803303342da80a50dca006474280d08033033404080a50dd6182c36189750016029c3c088ef003200441eb895b03b2257200cc5830f02002c2e7811d05be059458e400b8016020403586e50cd6033406780af0086124c24180570152245400c801505463b6c22b87f30b561fd2057c06b0dca002c067866b0b6a1bb448787bd1a59010e03586e50016033c06685b50e762f1c21586ca8017039c05780e70016010a073c081037502ae03586e50b6a31ec365400b978e01ac372866b0b6a0044055800a819f1804074408183da31cc0408c7b03da029c2da80cf0dca19ac36585a70bca222464889c0819f033403580a50ba6175c56d859f019d02060f6802100d61b9407c8011019a039c0f6802100d61b9407c8011019a16d42158601010203ce3768978814f029c07980f980120082079c0f3004201ac37285b50dda211a079cdd90de6008403586e50c021b02053c6f30b6a008403586e705d1003e00780a681e32e046f640ed895e0d92074c5b513821b2a073c5b5035a1b2a071c1170c3903866548e0510be23143df88b31c1e093a06fc911166222f206ec25f09d900d66958d2d03de00d2044c5e50111036e2e68ead0b65021e02b850f073e021c27a84f31b49034e6bc81fb0ac2078432540d18e0e1b2a067c057090e1c1c3e440c9801603241e2856d08b503260058577019a173c02b8b5f0682032406785e5090e175c0dc86e4819f23bc02b80cd0b9e002c2bb8b5f06821bdc064c8c712f2033463a85d30dca1ad413c4085810a015a063c5c70bbd03061788182817f0d5c1b48622816b152c02b40b1891e015a051c43b00ad02262b58098810b152c2a98986810725d408888c080d30e7402bc057016a0224779855912a5015e02b80bf010602d4456875700d217b4370846480d3015c05a88ad1c6a022202bc0bf016a0224034805719ca247a02bc0690106022405f80b103e634c42ac84f307e21de402b8ec70c8501a6034808510760a1c05180c10d06374a060c5b90fa1028e05a856b12a101a604285b900d220ec1438e75010602242ac84cd0a71021604488c1016a252404180b107e234c41b181ef127215c420089148107031c04180c1011202fc05884a71c760fc4698855909e606cc0424083818202fc04480a30162031c17887190bb6022405883f109e600440418d770a7a075c76240c78182022405f80a310760b5c0588069023a073c0d181b7018e0fc469885591da607bc57782250522164c6d08aea818f030404480bf01460b5c17c806911821d5c3db889b067603c40d988a68183022405f80a310760b5c05a8949115a250c48f80f9037a01f473440a3817e02246728089017e02c405183f11a620c0402b85ed1c7606cc6dc8d7719a614f4692818a81470be405a8949115a250c48f883b01821f7c08880b5115a01a4051886d002224ec2b882bc818302d413e86830dda254205fc0890002030405f8089016234c40f788fd113610042b58920818322bc4a780c10fc6031c46f8295017e02c40448069046634c2063c5710e4200444a040c1818215ac4aa40c18b7201a4365868304fa20ea05fc953016b22bc4aa856b016a237c0348df70d860dc441d40b592aa146404488af0b7220ec382854d0ad61bb436b8599050e339449240b18be217cc2f58df9107625544578907049a21ca044c9570b6a01a406680bf01121b2c17b86e500d623e2044c9570162022405f85390892008403586ef0d16248400887e106b220ea058c9570112255c2da8069017e252c06088dd00d61b94365853900221f8405880b48183231c066806905ee0bd429c8109002237bc3f080b1128902fe06685b500d215ac37682cb0dca16fc03588de816b00244a240b39036254a058c0cd09062ec412340af819a091a021c06b0dca1ad40aa804313ba16945478e84815707bc36586011a561fa2046c08d1181003e00784830e0d02a609088c0814f18044e2874c814b01ac3b5409d8ae6040204cccbb0b520bea035c09d00d6002479e80e703de02944398099115d02960aa84930bad0266083859f0b6a026414c406b813a00240aa806b110a039c2b981ef01262302035c1550bae1234052809d0012041c2cf85b518e6)))) (q (q (ReplayFast.packedGroup 6 0x2584000800b086e17e42ac85770cae12ac00c8c9f01ba3cec51d816b003d00be00081b5125900ae000892d036a002c0008007125a0a1c02f80130ab2399c343860b0f02166a014c001125a0a1c4ba8157016203d2009c00b00023bcc4ba8013039e055c5c68da117550096000800b000e017c4968287023a3b4c03c80451e82079c0618d1d005a1e0458a85030f650006000800a80471da40054021816a017c408401d99e2112a00dc11100fa0362009c03b125900365198161184d002e0048021003a004c040801b001a18a4095800d01ee16e4005804e803b004c00580a11661004e0098111014d004e00680130cfa006e0058b31122a037c09584850131004e02180d1013a02a2006c00b001a029c01085b700ba17942f4867300fe3b6c054400d8016003405380ab0152004c09880a900422cc4084840103de02bc17884a7025600bc3458dfd0d52043c18581b1030a05fc047809f0292248c02e81530af219045f585150a8e0d0401c856307d500364f880a90016006c0068020803702a4009c0d1008601741268020801b179c01a400b8ad60172004c00b00120b7c00585d5001a1d546f7813d08962c5c0098a45002b050462d40138baa26f42ea800b001a1d546f7813d08962c5c5c9813f18b50036639800b003a17540918115001a1b8c17680130109003600585d5002a380409e844b02460454006801d00a6006c0698c5c802b048c005801d0baa0024285850d002a008c045806f04ca0352011c03f0e7e0b7c52280e918b5005600585d5001210dc09e83c705c20bf4097807b02be3112006c00b003a014c25185d5001215e400680591996005439f82df05d6053c2b080b5010e01ec014401d8baa002c17f85d5004a002c004801d1c023c9408c82df01fe0bac0a785610045007600585d5003a006c014c44b027a00aa012c67500161754006800900ba00f4012802905c2112c33a813d0212268c2f280a500d500a600585d5004a0034004811b0d3604f4225801d094600a2015cb5118b604ec09c8a4500e62e4a014c13305be0192012c00b0012195400585d5003a002417e82e1025e1cfc3a54023816a01ea00ec01d001203ec011816f1b2a3b82011c0250046002471c80fb0b9219047874025803a17cc2ea800b0705008e0058009003a17cc71c80fb0baa1904033401d894631dc1b18369002b00246b780fb0f16340c08c80b90029006e004800b05bd00560068736802700242e482eb1d36039a005c00b006e1714004801300a20dd4554866106ae03146818eca8027000400482d901d5002e2e28001001238d42ac84f3005617ac2f785f9016e1d84288801d0025002663b800b001200dc2ac819500020da41ab84ff09a200944cd80db065635c407585ef0039002600580010b9a002477985dd016e17ac2f685ef0d4a3b1c2328d8f003a303c065400b8012002c00d835f1da6008c00d80150eaa015408a87870179008e1b1812506ae0d7c045813d004613cc1ae82390c8607ec09080c9028a033c0f88bc4804704f402e85e5029e158405a8a5f135201b403886cc80372aa4005801b0be215dc2358119025a03f406b849c8037128c00485cd001600cc6778b5e80170da407185d506d20184029820b1e4a00240948109009a01742f2844b027a008c027800a802b00240148f2500c6011c029804d022e073c0a88015003610dc04d82e3028e01b4500401580523c9400480150216160c1718137051a30c200dc151039e0da402e85e50062006c22a812900ee0f7c257857701da0f1479d8409059a053c21180ef140a161403a8057011a0d2c0b4867f13fe26cc4fd861b07ed02365c28ba11536088c04a4075974e01d404a40778896008c5ce8a070bd20584345809280c700a4030c36908d100a6014875500c6187474a80bf00c202f2031c0291bde1d540668009039e05440568063089604f44cc8aeb0046281c072808d02820c92031c0cd00ed00a62e6806301fe390c014806281af035c0784063819a002408c81011da21a6c0698062820300240928109020638041ab810109a1040e02e85e50012049401080a58b722cc42f480a5122a041c3458e78820304845988776819b3cf400a8deb06be00a45654093829a040406640818102044c04941018a8a041207bc17701ee000405040e58206043408040d582960b82045c35f0e6901be649807b0dc60394523816318a2109419a866119821d5406a806f08e203ec045841f0bd62982072cc9300f61b8c25480e902ba290c21283350cc2330406a806f08e2039206acf250eaa1374271837706ba035203dc4a900f6324c5248c5f0eda1374072ca1b093101ee62e807b149203e462f407b98ba01ec0728c5f09ce1e0c0b5847118a5015e1b7805682d70e4402b4169871e015a0b3c39900ad058e1cd805682c30e8c02b415f874e015a0aec39700ad01b6036805682b7154402b41598912015a0abc43f00ad05561c5805681f30ea402b40e9875a015a070c48100ad017e2ab805680ab015402f409b895e026a011c5b90046262a03ac0e100ea2aac1208ab280eb01d41224005800a000a073c1e3054101ae07380e900d60b9c07c40e197862a7c1218bcc8017002c07040df8016037a046c00b0119008e0058022812b002c04a4071801601c2027c00b009d0546005877c829f002c4c341478016) (q (ReplayFast.packedGroup 5 0xd240598004800705ac0aa8167000a309c6498a3280030004047821100ba01cc026858300fe30c4616803d0052002407087808003001c00181ff003a013402e8001012d007600e803d000e011401382610a8e0024011802d004a024403f8157057e15cc4ce8df4804f32ac0028023004d00760038a111d6e00746e08031000a00f4042401d800e3adc508800303fe0124020801d007a0036043800d084a198200ec00700020174039804b0bd617b42c88005076e0ec400e404180060124020852117bd0246027807f133d023e71882111c5e0174340804a803b10946fd801c811b016c23e408b82ae0012043c00501f228ca042c0f902d6290a040c16513b5009e0ab8028802f01b400a8a5c801f17b42f7801680030004007400b804e002a03fc001012101f600088ba80f7331c00540798a5a002a03bc001033901d60008da080e70cac005407180023a5a037c4d3001501ae229800a80d3000477b406780023be2032c0011325018e2ee800a80c317e4005405d8b8e002a02dc5c5001501662e1800a80af00043eb4055800224b2029c001124d014600088a4809f0004146404d8bc6002a025c5e10015011e000893480870004499403f800224c201ec55f001500ee0058ca1017615646cf403980020b6201bcf190dad00d6779800a8067004c3dc403188661622015c55900150016005800500121da462d801582b202c44ba400580622914002802b17250016000800b0062291400a82ab134a00cc0cf80090ed2331c09689931176316c2ae83db1856050455e8b171ca63844106800517a500ce032803180622e4c62d8139027e2d4458b80fb0012047a018c0310046000400589bd1a7234140e78efd1e0a06740d080c70aba0b02018cd390c762c5c5a8813518b500560158015172500ae0a18c5a802b012c5a88d6f002a2c5a003c02b000e2144379881510b215ac15e40078016001c015800b0bf238d442a8031108215c401986f31bf900ce05a80a30c16150c42c4031801600042fc8e3510aa00bc2bb84ab0b06016c52d8009109601640ac8091051a3102017c007001500ae004884a80530024012c00b004a23044ba80290682368c0088577110a0fc44bf80b50056000449885b90f2e15fc4c04029804a00a44ba8127118100a62b98571110a00444b3402591821fe4004801302260094153802f068207bc014402f898600ae2f289808053002c2dc80c3130225fc2f2857f0ad6022405a82a700d21b32012c56b1301007e03686331ccd006603689da80270004005884b000e24b4143805f002600a43b4802b014600bc73386850d0e1964305802500da089c11481fd03de) (ReplayFast.packedGroup 4 0x19bc15285a71bed003e01780010a8e196c0368228800b001c00280010056230a002c56f00a20a1c28c80051c4600242b780510a9a0a1c00788c10a3200140278069135601bc01988c70ad600dc2cc400f8ade00bc0ad800500a20a1c0ab86dd1bb900160048001007a056445f400380120012000c0090002003c08880550b72212c14380350106374c0798682800300d44608001037a0142000c02f0012000c407801d006a016c00a806d0001000e2db800300a100760048165001d000e0038899050e179c3008c8a80030024031801d000600840008a08801f00bc007401d8012016c031800314c5003e007805100b60094011800700da017c00e801f0e7e01f450540258012005403080628047003c0de80351181007e143801d00271cfc009401d850e017c00c8f411625004e0368a3a801f003c01a8007002606f40178009002a007a009c009005e0092007c009006a015401f8485001201540448046801b055c0518052800300ac00080390002003400782b90a6a1d1a007c05900c60184032800f0b0e01641ec841900e20b52007c00105760baa006c00100b2018c0308065011a0b0c72c400580261fc2001cd05001e01da000c06b0002008c01480750115000603c80070002010c03d806b050e30b40018c291bf6003402281870076))) (q (ReplayFast.packedGroup 2 0x15200ac0570007002400b800f005e0054037802f02b2000a00bc009000e00040078579005e01b400b800b00de04740404017800e00140078009005e01b401481bd0036000c0ab80110182004e2258016801f00240038005009e01fc007887f005e04440ac80131621003e002800700fe07c42b9800f000a) (q (ReplayFast.packedGroup 1 0x1c0078001002200bc00180c100de00340094001802a0024002800300aa044c0038001001e15e4017811d002e0064036801b0016019a00bc00902b2) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21424 : (runProg 6 (evenMask 217) (s21424,get4 s21424 0) p21424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h84 h87 h90 h93 h107 h108 h109 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21424 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5061 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z6783 u28 28),Z938,Z938⟩,⟨Z1971,Z7605,Z1971,Z1971⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5294 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z6897 u108 108),Z1182,Z1182⟩,⟨Z2253,Z7848,Z2253,Z2253⟩,Z3613⟩,⟨⟨(R u65 Z424 65),(R Z5519 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1604 u87 87) u127 127),Z7099,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u114 Z2590 114),Z3879⟩,⟨⟨Z702,(R (R (R Z5849 u63 63) u117 117) u127 127),Z702,Z702⟩,⟨(R u107 Z1799 107),(R Z7419 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5100 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R Z6808 u28 28),Z983,Z983⟩,⟨(R u7 Z1997 7),(R Z7663 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382⟩,⟨⟨Z292,(R Z5345 u90 90),Z292,Z292⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6955 u108 108),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 (R u109 Z2377 109) 126),Z3661⟩,⟨⟨(R Z491 u90 90),(R Z5594 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1652,Z7146,Z1652,Z1652⟩,Z2632,Z4114⟩,⟨⟨(R u71 Z739 71),(R Z6535 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z7467,Z1831,Z1831⟩,(R u57 Z2940 57),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z6840 u28 28),Z1077,Z1077⟩,⟨Z2052,(R Z7729 u108 108),Z2052,Z2052⟩,Z3456⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R Z7012 u108 108),Z1374,Z1374⟩,(R u109 (R u107 Z2438 107) 109),Z3756⟩,⟨⟨(R u12 Z561 12),(R (R Z5662 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1712,(R Z7223 u108 108),Z1712,Z1712⟩,Z2662,(R Z4200 u93 93)⟩,⟨⟨Z787,(R Z6727 u108 108),Z787,Z787⟩,⟨Z1860,Z7504,Z1860,Z1860⟩,(R u57 Z3033 57),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5218 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,Z6877,Z1123,Z1123⟩,⟨(R Z2162 u46 46),(R Z7766 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3524⟩,⟨⟨(R u71 Z363 71),Z5454,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7055,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2495,Z3854⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5716 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1754 114),(R Z7274 u108 108),(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R (R Z2717 u84 84) u120 120),Z4332⟩,⟨⟨(R u65 Z845 65),Z6749,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z7568 u28 28),Z1925,Z1925⟩,(R (R Z3120 u108 108) u122 122),(R Z4998 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5071 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z6789 u108 108),Z958,Z958⟩,⟨Z1975,Z7613,Z1975,Z1975⟩,Z3328⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z6903,Z1203,Z1203⟩,(R u12 Z2257 12),Z3618⟩,⟨⟨Z440,(R Z5535 u93 93),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7103 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u114 Z2599 114),(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z7439,Z1819,Z1819⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5110 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z996 u28 28),(R Z6814 u108 108),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2013 71),(R Z7690 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3388⟩,⟨⟨Z296,(R Z5353 u90 90),Z296,Z296⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6972 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 Z2386 126),Z3675⟩,⟨⟨(R Z519 u43 43),Z5610,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1657,Z7158,Z1657,Z1657⟩,Z2644,(R Z4138 u84 84)⟩,⟨⟨(R u71 Z746 71),Z6681,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z7479 u108 108),Z1836,Z1836⟩,(R u57 Z2947 57),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5155 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z6846 u28 28),Z1088,Z1088⟩,⟨Z2074,(R Z7742 u28 28),Z2074,Z2074⟩,Z3489⟩,⟨⟨Z334,(R (R (R Z5417 u63 63) u90 90) u127 127),Z334,Z334⟩,⟨Z1384,Z7036,Z1384,Z1384⟩,Z2461,Z3762⟩,⟨⟨Z599,Z5688,Z599,Z599⟩,⟨(R Z1736 u50 50),Z7241,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u56 Z2671 56),Z4234⟩,⟨⟨Z800,Z6734,Z800,Z800⟩,⟨Z1867,Z7510,Z1867,Z1867⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,Z6885,Z1127,Z1127⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z7800,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3563⟩,⟨⟨(R u71 Z367 71),(R (R Z5463 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u30 30),Z7073,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2503 u108 108),Z3861⟩,⟨⟨Z681,(R Z5743 u117 117),Z681,Z681⟩,⟨(R u114 Z1758 114),(R Z7287 u108 108),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2772,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z6754 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u46 46),(R Z7584 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5083 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z6795,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R Z7629 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3352⟩,⟨⟨Z267,(R Z5320 u90 90),Z267,Z267⟩,⟨(R (R Z1232 u87 87) u120 120),Z6918,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,(R u12 Z2261 12),Z3635⟩,⟨⟨(R u12 Z456 12),(R Z5549 u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1638,(R Z7124 u108 108),Z1638,Z1638⟩,(R (R u114 Z2608 114) u122 122),(R Z4060 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z6155 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z7444 u28 28),Z1823,Z1823⟩,(R u56 Z2888 56),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5122 u84 84),Z35,Z35⟩,⟨Z1046,(R Z6825 u108 108),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z7696 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3433⟩,⟨⟨(R u7 Z316 7),(R Z5368 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R Z6982 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2393 126),Z3691⟩,⟨⟨(R u12 Z547 12),(R (R Z5637 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1666 1),(R Z7168 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2649,(R Z4182 u84 84)⟩,⟨⟨Z758,Z6715,Z758,Z758⟩,⟨Z1845,(R Z7484 u108 108),Z1845,Z1845⟩,(R u121 Z2962 121),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z6858,Z1103,Z1103⟩,⟨(R Z2081 u120 120),(R (R Z7750 u28 28) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3501⟩,⟨⟨(R u7 Z338 7),(R Z5424 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z7040,Z1391,Z1391⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨(R u109 Z629 109),(R Z5698 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u114 Z1741 114),(R Z7252 u28 28),(R u114 Z1741 114),(R u114 Z1741 114)⟩,Z2676,Z4248⟩,⟨⟨(R Z809 u76 76),Z6739,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z7520,Z1871,Z1871⟩,(R Z3092 u64 64),Z4981⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5256,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z6889,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),(R Z7823 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3569⟩,⟨⟨Z386,Z5489,Z386,Z386⟩,⟨(R u126 Z1546 126),Z7081,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2518 57),Z3866⟩,⟨⟨Z689,(R (R Z5752 u63 63) u127 127),Z689,Z689⟩,⟨Z1771,(R Z7322 u28 28),Z1771,Z1771⟩,(R u62 (R u56 Z2786 56) 62),(R Z4404 u93 93)⟩,⟨⟨Z875,Z6759,Z875,Z875⟩,⟨Z1953,(R Z7589 u28 28),Z1953,Z1953⟩,(R u126 Z3207 126),(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5091 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z6804,Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z7639 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3373⟩,⟨⟨Z286,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z286,Z286⟩,⟨(R u57 Z1245 57),Z6935,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3647⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1646,(R (R Z7133 u28 28) u108 108),Z1646,Z1646⟩,Z2613,(R Z4068 u93 93)⟩,⟨⟨(R u7 Z723 7),Z6331,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z7452 u28 28),Z1827,Z1827⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5136 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6833,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2041,Z7715,Z2041,Z2041⟩,Z3443⟩,⟨⟨(R u71 Z320 71),(R Z5377 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z6993 u28 28),Z1369,Z1369⟩,(R (R Z2425 u45 45) u63 63),Z3713⟩,⟨⟨(R u12 Z553 12),Z5656,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1695 65),Z7203,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,(R Z4190 u90 90)⟩,⟨⟨Z773,Z6719,Z773,Z773⟩,⟨Z1851,Z7494,Z1851,Z1851⟩,(R u62 (R u57 Z2972 57) 62),(R Z4942 u90 90)⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z87,Z87⟩,⟨Z1112,Z6867,Z1112,Z1112⟩,⟨Z2151,(R Z7757 u28 28),Z2151,Z2151⟩,Z3510⟩,⟨⟨(R u7 Z343 7),Z5443,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7044,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2484,Z3829⟩,⟨⟨Z653,Z5710,Z653,Z653⟩,⟨Z1749,(R Z7261 u108 108),Z1749,Z1749⟩,(R u114 Z2694 114),(R Z4274 u90 90)⟩,⟨⟨(R u1 Z817 1),Z6743,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1899 109),(R Z7557 u108 108),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3102,Z4991⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5270,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z6893,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z7828 u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,Z7090,Z1585,Z1585⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨Z695,(R (R (R Z5785 u63 63) u117 117) u127 127),Z695,Z695⟩,⟨(R Z1790 u43 43),Z7400,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 (R u114 Z2816 114) 126),Z4424⟩,⟨⟨(R u114 Z909 114),(R Z6775 u108 108),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1962,(R (R Z7593 u28 28) u108 108),Z1962,Z1962⟩,(R u126 Z3302 126),(R (R Z5041 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5062 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,Z6785,Z940,Z940⟩,⟨Z1972,Z7607,Z1972,Z1972⟩,Z3319⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5296,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1195 56),Z6898,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2254,(R Z7849 u108 108),Z2254,Z2254⟩,Z3615⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z7100,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u114 Z2592 114),Z3881⟩,⟨⟨Z703,(R (R Z5852 u63 63) u127 127),Z703,Z703⟩,⟨(R u107 Z1805 107),(R Z7434 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z6810,Z986,Z986⟩,⟨(R u71 Z2007 71),Z7687,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3384⟩,⟨⟨Z293,(R Z5350 u90 90),Z293,Z293⟩,⟨Z1296,Z6957,Z1296,Z1296⟩,(R u126 (R u109 Z2380 109) 126),Z3663⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5596,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1653,Z7147,Z1653,Z1653⟩,Z2635,(R Z4122 u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z6549 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1833,(R Z7470 u108 108),Z1833,Z1833⟩,(R u57 Z2941 57),(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5150 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z6841 u28 28),Z1079,Z1079⟩,⟨Z2061,Z7732,Z2061,Z2061⟩,Z3458⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z7017,Z1375,Z1375⟩,(R u109 (R u107 Z2440 107) 109),Z3757⟩,⟨⟨(R u12 Z564 12),Z5667,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1723,Z7227,Z1723,Z1723⟩,Z2663,Z4214⟩,⟨⟨Z788,Z6731,Z788,Z788⟩,⟨Z1863,Z7505,Z1863,Z1863⟩,(R u121 Z3046 121),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z6879 u108 108),Z1124,Z1124⟩,⟨Z2180,(R Z7768 u28 28),Z2180,Z2180⟩,Z3531⟩,⟨⟨(R u71 Z364 71),Z5457,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7068,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2500,Z3858⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5733,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u114 Z1755 114),Z7275,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2735,Z4344⟩,⟨⟨(R u65 Z847 65),Z6750,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z7578 u28 28),Z1928,Z1928⟩,(R (R Z3121 u108 108) u122 122),(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z6791,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1976,(R Z7614 u108 108),Z1976,Z1976⟩,Z3335⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5312 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z6905,Z1222,Z1222⟩,(R u12 Z2258 12),Z3619⟩,⟨⟨Z446,(R (R Z5538 u93 93) u117 117),Z446,Z446⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7104,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u114 Z2602 114),(R Z4052 u84 84)⟩,⟨⟨(R u7 Z710 7),Z6081,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z7440 u108 108),Z1820,Z1820⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4582⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z6816,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z7692 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3390⟩,⟨⟨Z297,(R Z5356 u90 90),Z297,Z297⟩,⟨Z1341,Z6975,Z1341,Z1341⟩,(R u126 Z2388 126),Z3677⟩,⟨⟨(R u107 Z532 107),Z5615,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1658,(R Z7159 u108 108),Z1658,Z1658⟩,Z2645,(R Z4152 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z6699 u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,Z7481,Z1837,Z1837⟩,(R u57 Z2948 57),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z6847 u28 28),Z1095,Z1095⟩,⟨(R Z2077 u120 120),(R Z7743 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3491⟩,⟨⟨(R u7 Z335 7),(R Z5418 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,Z7037,Z1387,Z1387⟩,Z2463,Z3763⟩,⟨⟨Z620,(R Z5689 u117 117),Z620,Z620⟩,⟨(R Z1737 u50 50),Z7243,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u56 Z2672 56),(R Z4238 u117 117)⟩,⟨⟨(R Z805 u76 76),Z6735,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1868 u108 108),(R Z7512 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z3059 121),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5251,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,Z6886,Z1128,Z1128⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7804 u108 108),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3564⟩,⟨⟨(R u71 Z368 71),Z5466,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),Z7077,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2505 u108 108),Z3862⟩,⟨⟨Z682,(R (R Z5746 u63 63) u127 127),Z682,Z682⟩,⟨Z1760,(R Z7288 u108 108),Z1760,Z1760⟩,(R u62 (R u56 Z2774 56) 62),Z4362⟩,⟨⟨(R u65 Z854 65),Z6755,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),Z7586,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 Z3201 126),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5086 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z6796 u28 28),Z971,Z971⟩,⟨(R u7 Z1986 7),Z7632,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353⟩,⟨⟨Z268,(R Z5325 u90 90),Z268,Z268⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6919,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,(R u12 Z2262 12),Z3642⟩,⟨⟨Z459,(R (R (R Z5550 u63 63) u93 93) u127 127),Z459,Z459⟩,⟨Z1640,Z7126,Z1640,Z1640⟩,(R (R u114 Z2610 114) u122 122),Z4062⟩,⟨⟨(R u7 Z719 7),(R Z6195 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z7448 u28 28),Z1824,Z1824⟩,(R u56 Z2890 56),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5125 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z6829 u28 28),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z7708 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3434⟩,⟨⟨(R u7 Z317 7),(R Z5371 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),Z6985,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2394 126),Z3696⟩,⟨⟨(R u12 Z548 12),(R (R Z5646 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1672 1),(R Z7169 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,(R Z4184 u84 84)⟩,⟨⟨(R u12 Z769 12),Z6716,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1847,Z7488,Z1847,Z1847⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5183 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z6859 u108 108),Z1105,Z1105⟩,⟨(R Z2082 u120 120),(R Z7752 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3503⟩,⟨⟨(R u7 Z340 7),(R Z5429 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,Z7041,Z1392,Z1392⟩,(R (R Z2478 u46 46) u64 64),Z3808⟩,⟨⟨(R u109 Z632 109),(R (R Z5701 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1743,(R (R Z7253 u28 28) u108 108),Z1743,Z1743⟩,(R u56 Z2683 56),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R Z810 u76 76),Z6740,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u45 45),(R Z7526 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R Z3093 u28 28) u64 64),Z4986⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5257 u63 63) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z6890,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2234 107),Z7824,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3570⟩,⟨⟨Z387,(R Z5490 u117 117),Z387,Z387⟩,⟨Z1553,Z7082,Z1553,Z1553⟩,(R u121 (R u114 Z2535 114) 121),Z3868⟩,⟨⟨Z690,Z5769,Z690,Z690⟩,⟨(R Z1787 u43 43),(R (R Z7358 u28 28) u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z885,(R Z6760 u108 108),Z885,Z885⟩,⟨Z1954,(R Z7590 u28 28),Z1954,Z1954⟩,(R u126 Z3208 126),Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5092 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,Z6805,Z977,Z977⟩,⟨(R u7 Z1993 7),Z7641,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375⟩,⟨⟨Z287,(R Z5340 u90 90),Z287,Z287⟩,⟨(R u57 Z1248 57),Z6938,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3649⟩,⟨⟨(R Z488 u76 76),Z5588,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1649,(R Z7135 u28 28),Z1649,Z1649⟩,Z2619,Z4082⟩,⟨⟨(R u7 Z725 7),(R Z6455 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,Z7461,Z1828,Z1828⟩,(R (R u56 Z2903 56) u64 64),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6835 u108 108),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u56 Z2042 56),(R Z7723 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3446⟩,⟨⟨(R u71 Z322 71),(R (R Z5378 u90 90) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z6995 u28 28),Z1370,Z1370⟩,(R (R Z2426 u43 43) u63 63),Z3715⟩,⟨⟨(R u12 Z555 12),Z5658,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1698 65),Z7204,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,(R Z4192 u90 90)⟩,⟨⟨Z774,Z6720,Z774,Z774⟩,⟨Z1854,(R Z7497 u108 108),Z1854,Z1854⟩,Z3018,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5192 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨Z1116,(R Z6870 u108 108),Z1116,Z1116⟩,⟨(R Z2157 u46 46),(R (R Z7759 u28 28) u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3512⟩,⟨⟨(R u7 Z344 7),Z5447,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7046,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2488,Z3830⟩,⟨⟨Z654,Z5712,Z654,Z654⟩,⟨(R u114 Z1750 114),Z7265,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u114 Z2695 114),(R Z4276 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z6744 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1902 109),(R Z7561 u108 108),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3115,Z4992⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5273 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z6894,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z7843 u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5508 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z7091 u108 108),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨Z699,(R (R Z5788 u63 63) u127 127),Z699,Z699⟩,⟨(R Z1791 u43 43),(R Z7407 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2818 126),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6779,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1963,(R Z7594 u28 28),Z1963,Z1963⟩,(R u126 Z3303 126),(R (R Z5050 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5066 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z6786,Z942,Z942⟩,⟨Z1973,(R Z7608 u108 108),Z1973,Z1973⟩,Z3322⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5297 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1197 56),Z6899,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u12 Z2255 12),(R Z7851 u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),(R Z5525 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z7101,Z1606,Z1606⟩,(R u114 Z2596 114),Z3907⟩,⟨⟨Z704,(R (R (R Z5865 u63 63) u117 117) u127 127),Z704,Z704⟩,⟨Z1814,Z7436,Z1814,Z1814⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),Z4562⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5104 u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z6811,Z989,Z989⟩,⟨(R u71 Z2010 71),(R Z7688 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3385⟩,⟨⟨Z294,(R (R (R Z5351 u63 63) u90 90) u127 127),Z294,Z294⟩,⟨(R (R Z1310 u28 28) u30 30),Z6959,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 (R u109 Z2382 109) 126),Z3665⟩,⟨⟨Z493,(R (R Z5597 u63 63) u127 127),Z493,Z493⟩,⟨Z1655,(R Z7148 u108 108),Z1655,Z1655⟩,Z2637,(R Z4124 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6551 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z7472,Z1834,Z1834⟩,(R u57 Z2943 57),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5152 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z6843 u28 28),Z1082,Z1082⟩,⟨Z2067,(R (R Z7737 u28 28) u108 108),Z2067,Z2067⟩,Z3469⟩,⟨⟨(R u71 Z331 71),(R (R Z5413 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z7031 u108 108),Z1376,Z1376⟩,Z2454,Z3759⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5668 u117 117),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨Z1734,(R Z7238 u28 28),Z1734,Z1734⟩,Z2664,Z4216⟩,⟨⟨Z798,Z6732,Z798,Z798⟩,⟨(R Z1865 u108 108),Z7507,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 (R u107 Z3047 107) 121),Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5245,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,Z6883,Z1125,Z1125⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),Z7798,(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,Z3545⟩,⟨⟨(R u71 Z365 71),(R Z5460 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,Z7069,Z1461,Z1461⟩,(R Z2501 u108 108),Z3859⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5736,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,Z7276,Z1756,Z1756⟩,Z2740,Z4350⟩,⟨⟨(R u65 Z849 65),Z6751,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z7581,Z1931,Z1931⟩,(R u62 (R u57 Z3129 57) 62),(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5073 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z6793,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1977,(R Z7623 u108 108),Z1977,Z1977⟩,Z3337⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5316 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6906,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2259,Z3620⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1633,Z7107,Z1633,Z1633⟩,(R u114 Z2605 114),Z4054⟩,⟨⟨(R u7 Z713 7),Z6111,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,Z7442,Z1821,Z1821⟩,(R u56 Z2884 56),Z4666⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5113 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z6817,Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R Z7693 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425⟩,⟨⟨Z298,(R Z5358 u90 90),Z298,Z298⟩,⟨Z1358,(R Z6978 u108 108),Z1358,Z1358⟩,(R u126 Z2390 126),Z3689⟩,⟨⟨(R u107 Z535 107),(R (R Z5616 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1659,(R Z7163 u108 108),Z1659,Z1659⟩,Z2646,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z749 71),Z6713,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z7482,Z1838,Z1838⟩,(R u121 Z2955 121),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5173 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R Z6852 u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2079 u120 120),(R (R Z7744 u28 28) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3498⟩,⟨⟨(R u7 Z336 7),(R Z5419 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,Z7038,Z1388,Z1388⟩,Z2472,Z3789⟩,⟨⟨(R Z621 u45 45),Z5691,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1738 u50 50),(R Z7244 u108 108),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u56 Z2673 56),(R Z4240 u117 117)⟩,⟨⟨(R Z806 u76 76),Z6737,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1869 u108 108),Z7515,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5253,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1132 7),Z6887,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7808 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3566⟩,⟨⟨(R u71 Z369 71),(R Z5469 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1541 126),(R Z7078 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2506 u108 108),Z3863⟩,⟨⟨Z683,(R Z5748 u117 117),Z683,Z683⟩,⟨Z1765,Z7293,Z1765,Z1765⟩,(R u62 Z2780 62),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6756,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u46 46),Z7587,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 Z3202 126),(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,Z6799,Z973,Z973⟩,⟨(R u7 Z1987 7),(R Z7633 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3359⟩,⟨⟨Z269,(R (R (R Z5326 u63 63) u90 90) u127 127),Z269,Z269⟩,⟨(R u57 Z1239 57),Z6932,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u109 Z2323 109),Z3644⟩,⟨⟨Z473,(R (R (R Z5571 u63 63) u93 93) u127 127),Z473,Z473⟩,⟨Z1643,Z7127,Z1643,Z1643⟩,(R (R u114 Z2611 114) u122 122),Z4064⟩,⟨⟨(R u7 Z720 7),Z6245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z7449 u28 28) u108 108),Z1825,Z1825⟩,(R u56 Z2897 56),Z4702⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z6830,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2023 71),Z7713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3437⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1366 u28 28),(R Z6988 u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2401,Z3708⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1689 65),(R Z7192 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u12 Z770 12),Z6717,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1848,Z7490,Z1848,Z1848⟩,(R u62 (R u57 Z2966 57) 62),Z4927⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,Z6864,Z1106,Z1106⟩,⟨Z2136,(R Z7753 u28 28),Z2136,Z2136⟩,Z3505⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,Z7042,Z1393,Z1393⟩,(R (R Z2480 u46 46) u64 64),Z3823⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u114 Z1744 114),(R Z7255 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u56 Z2684 56),(R Z4256 u90 90)⟩,⟨⟨Z811,Z6741,Z811,Z811⟩,⟨Z1894,(R (R Z7527 u28 28) u108 108),Z1894,Z1894⟩,(R (R Z3094 u28 28) u64 64),Z4989⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5264 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z6891 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2235 107),Z7825,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3572⟩,⟨⟨(R u1 Z389 1),(R (R Z5493 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z7083,Z1554,Z1554⟩,(R u121 (R u114 Z2541 114) 121),Z3873⟩,⟨⟨Z691,(R (R Z5773 u63 63) u127 127),Z691,Z691⟩,⟨Z1788,(R Z7360 u28 28),Z1788,Z1788⟩,(R u62 Z2792 62),(R Z4416 u93 93)⟩,⟨⟨(R Z887 u50 50),Z6764,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1957,(R Z7591 u28 28),Z1957,Z1957⟩,(R u126 Z3209 126),(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5097 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z6806,Z980,Z980⟩,⟨(R u7 Z1995 7),(R Z7650 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3378⟩,⟨⟨Z289,(R Z5341 u90 90),Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z6942 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3651⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5591,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1650,(R Z7136 u28 28),Z1650,Z1650⟩,Z2620,Z4084⟩,⟨⟨(R u71 Z733 71),(R Z6493 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1829,Z7463,Z1829,Z1829⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5144 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6837,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u56 Z2044 56),(R Z7727 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3447⟩,⟨⟨(R u71 Z324 71),(R Z5380 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z6996 u28 28),Z1372,Z1372⟩,(R (R (R Z2427 u43 43) u45 45) u63 63),Z3750⟩,⟨⟨(R u12 Z557 12),(R Z5659 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1701 65),(R Z7211 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z4194⟩,⟨⟨(R u12 Z777 12),Z6724,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1856,Z7499,Z1856,Z1856⟩,(R u57 Z3020 57),(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5198 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z6874 u108 108),Z1119,Z1119⟩,⟨(R Z2159 u46 46),(R Z7761 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3519⟩,⟨⟨(R u71 Z361 71),(R Z5450 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7049 u108 108),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2489,Z3831⟩,⟨⟨Z657,(R Z5713 u117 117),Z657,Z657⟩,⟨Z1751,(R Z7268 u108 108),Z1751,Z1751⟩,Z2700,(R Z4308 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6745,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z7566,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3118 u108 108) u122 122),Z4995⟩⟩,⟨⟨⟨Z194,Z5275,Z194,Z194⟩,⟨(R u7 Z1148 7),Z6895,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z7844 u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3594⟩,⟨⟨(R u65 Z418 65),(R Z5509 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z7096,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u114 Z2587 114),Z3877⟩,⟨⟨Z700,Z5845,Z700,Z700⟩,⟨(R u107 Z1793 107),Z7412,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2825,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z917,Z6780,Z917,Z917⟩,⟨Z1966,(R Z7595 u28 28),Z1966,Z1966⟩,(R u126 Z3306 126),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5069 u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,Z6788,Z943,Z943⟩,⟨Z1974,Z7611,Z1974,Z1974⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1200 56),Z6900,(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2256,Z3617⟩,⟨⟨(R Z436 u105 105),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1614,Z7102,Z1614,Z1614⟩,(R u114 Z2598 114),Z3923⟩,⟨⟨Z705,(R (R Z5868 u63 63) u127 127),Z705,Z705⟩,⟨Z1818,Z7437,Z1818,Z1818⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z4564⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5108 u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z995 u28 28),Z6813,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2012 71),(R Z7689 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3386⟩,⟨⟨Z295,(R Z5352 u90 90),Z295,Z295⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6961 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 (R u109 Z2384 109) 126),Z3672⟩,⟨⟨(R u12 Z499 12),Z5601,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1656,(R Z7154 u108 108),Z1656,Z1656⟩,Z2642,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z6675 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z7473,Z1835,Z1835⟩,(R u57 Z2944 57),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5153 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,(R (R Z6844 u28 28) u108 108),Z1083,Z1083⟩,⟨Z2069,(R Z7739 u28 28),Z2069,Z2069⟩,Z3472⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1379,(R Z7033 u108 108),Z1379,Z1379⟩,Z2459,Z3760⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5671 u63 63) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1735 u50 50),Z7240,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2666,Z4228⟩,⟨⟨Z799,Z6733,Z799,Z799⟩,⟨(R Z1866 u108 108),(R Z7508 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z3048 121),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5246 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,Z6884,Z1126,Z1126⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),(R Z7799 u108 108),(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,Z3550⟩,⟨⟨(R u71 Z366 71),Z5462,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),Z7071,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2502 u108 108),Z3860⟩,⟨⟨Z679,(R (R Z5737 u63 63) u127 127),Z679,Z679⟩,⟨(R u114 Z1757 114),(R Z7283 u108 108),(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2741,(R Z4354 u117 117)⟩,⟨⟨(R u65 Z851 65),Z6753,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z7582,Z1937,Z1937⟩,(R u62 (R u57 Z3131 57) 62),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5078 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),Z6794,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R Z7627 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351⟩,⟨⟨Z247,(R Z5317 u90 90),Z247,Z247⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z6913 u108 108),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R u12 Z2260 12),Z3633⟩,⟨⟨(R u12 Z453 12),(R (R Z5547 u93 93) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1637,(R Z7108 u28 28),Z1637,Z1637⟩,(R (R u114 Z2607 114) u122 122),(R Z4058 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z6131 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z7443,Z1822,Z1822⟩,(R u56 Z2885 56),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5120 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z6818,Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z7695 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3427⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1362 u28 28),Z6980,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u126 Z2391 126),Z3690⟩,⟨⟨(R Z540 u76 76),Z5636,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R Z7167 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2647,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u71 Z751 71),Z6714,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1844,(R Z7483 u108 108),Z1844,Z1844⟩,(R u121 Z2957 121),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),Z6856,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2080 u120 120),(R Z7746 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3500⟩,⟨⟨(R u7 Z337 7),(R Z5421 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z7039,Z1389,Z1389⟩,(R (R Z2475 u46 46) u64 64),Z3805⟩,⟨⟨(R Z625 u45 45),(R (R Z5692 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1740,(R Z7248 u28 28),Z1740,Z1740⟩,Z2675,Z4246⟩,⟨⟨(R Z807 u76 76),(R Z6738 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1870 u108 108),(R Z7518 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3071,Z4979⟩⟩,⟨⟨⟨Z164,(R Z5254 u117 117),Z164,Z164⟩,⟨(R u7 Z1135 7),Z6888,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2232 107),(R Z7812 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3568⟩,⟨⟨(R u71 Z370 71),(R (R Z5472 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1542 126),Z7080,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2507,Z3864⟩,⟨⟨Z684,(R (R (R Z5749 u63 63) u117 117) u127 127),Z684,Z684⟩,⟨Z1768,Z7294,Z1768,Z1768⟩,(R u62 Z2781 62),(R Z4380 u93 93)⟩,⟨⟨Z864,Z6757,Z864,Z864⟩,⟨Z1951,(R Z7588 u28 28),Z1951,Z1951⟩,(R u126 Z3203 126),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5088 u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z6802 u108 108),Z974,Z974⟩,⟨(R u7 Z1990 7),Z7636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372⟩,⟨⟨Z270,(R (R Z5338 u90 90) u93 93),Z270,Z270⟩,⟨(R u57 Z1242 57),Z6933,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u109 Z2336 109),Z3645⟩,⟨⟨Z484,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z484,Z484⟩,⟨Z1644,(R Z7132 u28 28),Z1644,Z1644⟩,(R (R u114 Z2612 114) u122 122),(R Z4066 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6255 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z7451 u28 28),Z1826,Z1826⟩,(R (R u56 Z2899 56) u64 64),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5131 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z6832,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2030,(R Z7714 u108 108),Z2030,Z2030⟩,Z3441⟩,⟨⟨(R u71 Z319 71),(R Z5375 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,Z6990,Z1368,Z1368⟩,(R (R Z2423 u43 43) u45 45),Z3710⟩,⟨⟨(R u12 Z551 12),(R (R Z5652 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1692 65),(R Z7198 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2657,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u12 Z771 12),Z6718,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1850,(R Z7491 u28 28),Z1850,Z1850⟩,(R u62 (R u57 Z2971 57) 62),(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5188 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z6865 u108 108),Z1108,Z1108⟩,⟨Z2140,(R Z7754 u28 28),Z2140,Z2140⟩,Z3506⟩,⟨⟨(R u7 Z342 7),(R (R Z5442 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z7043 u28 28),Z1427,Z1427⟩,Z2482,Z3827⟩,⟨⟨Z652,(R (R Z5707 u63 63) u127 127),Z652,Z652⟩,⟨(R u114 Z1746 114),(R Z7256 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u56 Z2685 56),(R Z4268 u90 90)⟩,⟨⟨(R u1 Z814 1),Z6742,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u45 45),(R Z7529 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5266,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z6892,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z7827 u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3577⟩,⟨⟨(R u1 Z392 1),(R (R Z5502 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,Z7084,Z1574,Z1574⟩,(R u121 (R u114 Z2542 114) 121),Z3874⟩,⟨⟨Z692,(R (R Z5782 u63 63) u127 127),Z692,Z692⟩,⟨(R Z1789 u43 43),Z7398,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 (R u114 Z2815 114) 126),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨(R u114 Z897 114),Z6768,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1961,(R Z7592 u28 28),Z1961,Z1961⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5098 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z6807,Z982,Z982⟩,⟨(R u7 Z1996 7),(R Z7651 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3380⟩,⟨⟨Z290,(R Z5342 u90 90),Z290,Z290⟩,⟨(R u121 Z1277 121),Z6952,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3653⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5593,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1651,(R Z7141 u108 108),Z1651,Z1651⟩,Z2623,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z6495 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,(R Z7464 u108 108),Z1830,Z1830⟩,(R u57 Z2938 57),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5146 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z6839 u28 28),Z1076,Z1076⟩,⟨(R u56 Z2047 56),(R Z7728 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3454⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z6999 u28 28),Z1373,Z1373⟩,(R u109 (R u107 Z2428 107) 109),Z3754⟩,⟨⟨(R u12 Z559 12),Z5661,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1704 65),(R Z7217 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2661,Z4196⟩,⟨⟨Z782,Z6725,Z782,Z782⟩,⟨Z1857,Z7500,Z1857,Z1857⟩,(R u57 Z3022 57),(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,Z6876,Z1121,Z1121⟩,⟨(R Z2161 u46 46),(R (R Z7764 u28 28) u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3522⟩,⟨⟨(R u71 Z362 71),(R (R Z5453 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7054,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2490,Z3835⟩,⟨⟨Z663,Z5715,Z663,Z663⟩,⟨(R u114 Z1752 114),Z7273,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u114 Z2706 114),(R Z4316 u93 93)⟩,⟨⟨(R u65 Z843 65),Z6747,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z7567,Z1924,Z1924⟩,(R Z3119 u122 122),Z4997⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5276 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z6896,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7845 u108 108),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3611⟩,⟨⟨(R u65 Z421 65),(R (R Z5517 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z7097 u28 28),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u114 Z2589 114),Z3878⟩,⟨⟨Z701,(R (R Z5846 u63 63) u127 127),Z701,Z701⟩,⟨(R u107 Z1796 107),(R Z7413 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u56 Z2826 56),Z4488⟩,⟨⟨Z926,Z6782,Z926,Z926⟩,⟨Z1968,(R Z7596 u28 28),Z1968,Z1968⟩,(R (R Z3315 u120 120) u127 127),(R (R Z5056 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21424 ok21424)
