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
private def s33656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 972878686393663536) (lf 57349)) (node (lf 6644097059) (lf 9150485875051465343020) (lf 6644097059) (lf 6644097059)) (node (lf 4899528773) (lf 1117018059967381604) (lf 4899528773) (lf 4899528773)) (node (lf 892973) (lf 101165002031112) (lf 892973) (lf 892973))) (node (node (lf 81000833945388945089052676) (lf 1008900883591462956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 7114227764) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1103509461450686476) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 104465953177608) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 918839882200645643) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 15301640278) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558295504352788506) (lf 1103500666699710496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 891813890684928012) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 102265050841116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 8265123239698251857992) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 134703329247300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 8781442900588476366880) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138823) (lf 3473785) (lf 8560262124484747264048) (lf 1138823)) (node (lf 55528894275619) (lf 9150566939844758159404) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147973) (lf 137999044263944) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 909809593067159560) (lf 7449960527) (lf 7449960527))) (node (node (lf 647185) (lf 119852807651339) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 126450951569460) (lf 95119232770189) (lf 95119232770189)) (node (lf 794701) (lf 1130512368053829652) (lf 794701) (lf 794701)) (node (lf 141303956300009) (lf 1071964470836232200) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1252047977422446598) (lf 1035937874518523976) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 16711688377) (lf 15435907174) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 1103500666968145956) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 999890386673778708) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939732) (lf 1008892084881113116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 8486484170782192386124) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 1103509464806129726) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 7305703376888051138596) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 122059079745606) (lf 1409392645)) (node (lf 1368103) (lf 15033172020) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 138001863180296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657385143260479536) (lf 747687700647411720) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1695903) (lf 1138772) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 12885606464) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 138003608682518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381))) (node (node (lf 972878685320429716) (lf 7114227723) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150620029082) (lf 7527172407557188288576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 1130512369261789222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 828753600967917590) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1026915279751774252) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 119853881704532) (lf 55531042054213) (lf 55531042054213)) (node (lf 860263) (lf 1130534361642156102) (lf 860263) (lf 860263)) (node (lf 3490133) (lf 828759099599880230) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 918820090991050763) (lf 7969903274725300846660) (lf 1237127)) (node (lf 7046733833) (lf 981894675969933364) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 1130488178260787212) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 122056931065864) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 868363) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 13690912844) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 138003608715290) (lf 53332287332425) (lf 53332287332425)) (node (lf 25636487230) (lf 7305604284502109274124) (lf 25636487230) (lf 25636487230))) (node (node (lf 120407060603027) (lf 1117015862219309152) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1008911876761583680) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 1103509463463952426) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 828750302701420570) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454623) (lf 7084387488397454164012) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 125351439925334) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093896) (lf 693631310173929480) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490145) (lf 7305793449980110340134) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 7305766433879904206896) (lf 155659)) (node (lf 11476967587) (lf 918828889097732140) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 137999447662624) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 122055722958856) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 1105972) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 125351037157428) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 118759604551688) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 105558888153099) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995960976) (lf 123159932829786) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 1130534359092019232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8560172032700990390284) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682651) (lf 10469670940) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557171377) (lf 1008916274808094792) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798918) (lf 134704671424600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 8560181050895361425440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3219847) (lf 882809992917844030) (lf 1204363)) (node (lf 3557072901) (lf 9150593961442522431532) (lf 3557072901) (lf 3557072901)) (node (lf 118760746303684) (lf 137999715434504) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407076245678) (lf 720660604922314760) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 7113965579) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130531059751780372) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 1044943972181000200) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764245) (lf 112155958018059) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629418) (lf 7527172404258653405242) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 1103512761596231716) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 999895884231999508) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 9150566931048665137180) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 9150593979034708475980) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1103500669115629636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 891813892295540772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 112159246352395) (lf 122060287705176) (lf 4630683653)) (node (lf 1035923583015338118) (lf 16643981364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 138002265882632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 882795691481792520) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 14630469643) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1103472078994309146) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105533) (lf 7010429357724455305228) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 123151745466379) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 8265060184905422045248) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909216) (lf 138003608813606) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 1117015860944044116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 860261) (lf 122060287156312) (lf 860261) (lf 860261)) (node (lf 3490135) (lf 7969786164642314584102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 999917877820325958) (lf 1138699)) (node (lf 58827831877675) (lf 1117002666804314164) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1103473177566429196) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 101166478606344) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 126457528238156) (lf 16040583343) (lf 16040583343)) (node (lf 12691900403601495457864) (lf 1130493677161185312) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303889002688) (lf 828752500785184780) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043492070650799079562) (lf 1117019160754192486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935583390) (lf 8265060189303468556360) (lf 105565935583390) (lf 105565935583390)) (node (lf 107598678058756990325784612) (lf 1103490772168654896) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375413) (lf 999890387076431898) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 864785692227010604) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 1008926170412744794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 792710503452475400) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 8560181054193896308774) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 7305793455477668479024) (lf 548883)) (node (lf 12013854883) (lf 1008900880974118956) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 134699569741832) (lf 5973286981) (lf 5973286981)) (node (lf 7449960551) (lf 720658405899026440) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552835717) (lf 105557411659787) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292772) (lf 1117012562409111604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 1130494775867523092) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 891817184522125320) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 1026926274868150283) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 1103478676735262756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 999917873928011788) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 125354795368476) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 9150620998433449492552) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643239) (lf 138004682702958) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3441021) (lf 1044939579503476798) (lf 1597587)) (node (lf 125905692565667) (lf 1116987273641803820) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 138000118136840) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 738678302235164680) (lf 909421) (lf 909421))) (node (node (lf 1695889) (lf 12886007872) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 123157785346106) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 1130493676490096662) (lf 5839151171) (lf 5839151171)) (node (lf 9187586568371679461560) (lf 122060286918664) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942551) (lf 112157300195339) (lf 14563942551) (lf 14563942551)) (node (lf 105016045559979) (lf 1116994970223034426) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610177917086) (lf 1130500274633703462) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162395) (lf 1044936278552674324) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1035913683316555804) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1117004865827848268) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1103512763743715396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 1071957877390688292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 1071984267011932264) (lf 11074183301)) (node (lf 3288653861) (lf 918839882200645684) (lf 3288653861) (lf 3288653861)) (node (lf 981897982089117834) (lf 16846143496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 765703198936973320) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 15033524320) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 13422461000) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557713788950) (lf 1130500273828397082) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1941725) (lf 7969660049559096819724) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1008911876090396736) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808796176) (lf 11543412780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571875973) (lf 136347495776340) (lf 125907571875973) (lf 125907571875973)) (node (lf 860233) (lf 134705745477736) (lf 860233) (lf 860233)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987)))) (node (node (node (lf 614411) (lf 85769020735499) (lf 8781695132953935151192) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1008918473160097844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1130500272888872972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 101166881308680) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 102260219002891) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 14630469716) (lf 4362477615) (lf 4362477615)) (node (lf 16711950553) (lf 134702523744288) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 7305658327697637818380) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 981894675970031688) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 138003608895536) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506485) (lf 7305793443383040573466) (lf 3506485) (lf 3506485))) (node (node (lf 15101075617) (lf 8486367059599694495788) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 1035947768177016922) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355929156955920744490) (lf 972854491231649800) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359079) (lf 7305703380186586021930) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 7969885249331675054128) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1008900880974135340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 82471224000520) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 792716001010696200) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 9060384820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1117015860944044084) (lf 97318390292645) (lf 97318390292645)) (node (lf 794703) (lf 134702523645972) (lf 794703) (lf 794703)) (node (lf 13872496543863466164312) (lf 909834881834975240) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47830836371475) (lf 981894675969933323) (lf 47830836371475) (lf 47830836371475)) (node (lf 1387172460461703204) (lf 136354475212896) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 999889287162134548) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 837755299711893532) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 1035940071327039564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805324288199) (lf 1130514569895690302) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 8560054952304818077732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3359103) (lf 972885284000301124) (lf 872488965)) (node (lf 1026915284114751620) (lf 13690830900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 16845832200) (lf 58829979607107) (lf 58829979607107)) (node (lf 893033) (lf 882793492458504200) (lf 893033) (lf 893033))) (node (node (lf 1302663) (lf 13422911560) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 136351925076026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1130507970141470742) (lf 48933972254741) (lf 48933972254741)) (node (lf 25502318700) (lf 5534689831825006821388) (lf 25502318700) (lf 25502318700))) (node (node (lf 14564139157) (lf 5772050443) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276699) (lf 1026922976736215098) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212121) (lf 1130507971215212582) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 999917874464882708) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 900814488306352172) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 7114244180) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 138003609075782) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 7969885242734605287460) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 10470121500) (lf 8781695118660283990078) (lf 73735)) (node (lf 7046832167) (lf 105560230330420) (lf 7046832167) (lf 7046832167)) (node (lf 7315497029) (lf 138004682096648) (lf 7315497029) (lf 7315497029)) (node (lf 2056437) (lf 882796790993436680) (lf 2056437) (lf 2056437))) (node (node (lf 270353) (lf 15435874315) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 1130511268944838682) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986864191) (lf 7305586270103599759372) (lf 7986864191) (lf 7986864191))) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 105560230510656) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 7305793441184017317910) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516209168) (lf 125355869110316) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026930679425286276) (lf 1117012562409111638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 1103512766159634536) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 119852807913524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1130512367516958732) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 909823886718533640) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 102261695397895) (lf 14161207443) (lf 14161207443)) (node (lf 532529) (lf 868436) (lf 532529) (lf 532529)) (node (lf 50033349713947) (lf 1130511269347491872) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 85767544537116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 1117002666804412488) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074083391570215076) (lf 1103512762401538096) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 828753601639006240) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 900814489111822380) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1035951066711900256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742797) (lf 720657306387382280) (lf 7315742797) (lf 7315742797)) (node (lf 3359083) (lf 855785096081817648) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 90117) (lf 3539307) (lf 122058140155952) (lf 90117)) (node (lf 3422904355) (lf 918828887621337132) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 1117019159479009382) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 882786895388639240) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 1026915279751708679) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 136347495596084) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 107764488110088) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 105562176651328) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995961004) (lf 15435874390) (lf 105564995961004) (lf 105564995961004)) (node (lf 1558295504352788506) (lf 134705073881120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 909828289194442764) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 105563585773596) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 981894677043822664) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 8560145022098342395936) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 3506553) (lf 8781623053369664536624) (lf 1204359)) (node (lf 3557138469) (lf 8412724198492798189612) (lf 3557138469) (lf 3557138469)) (node (lf 128107668906183) (lf 134700912082952) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927759) (lf 972859988789870600) (lf 7449927759) (lf 7449927759))) (node (node (lf 647199) (lf 123154362794036) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 136347495776308) (lf 130303739125925) (lf 130303739125925)) (node (lf 794697) (lf 1130514567077117972) (lf 794697) (lf 794697)) (node (lf 136905775456473) (lf 909835981346619400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777031044682629126) (lf 1035937874786959432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16644571321) (lf 136354877866086) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 134705073913892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 8560036929110215540756) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939724) (lf 1026906483659030556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 981896876067078220) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 1130534361105285182) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 7969786163542802956324) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 1044943977549987910) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 15301640244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 134703462531080) (lf 120410416455883) (lf 120410416455883)) (node (lf 974965) (lf 792723697592205320) (lf 974965) (lf 974965))) (node (node (lf 1695919) (lf 1106006) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 1103509462121775126) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105589) (lf 6272559594774731063308) (lf 2105589) (lf 2105589))) (node (node (lf 118759605059732) (lf 136348502523988) (lf 118759605059732) (lf 118759605059732)) (node (lf 9224227824150619963546) (lf 900825484228100160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764448) (lf 1103492970520854566) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1035922479140732972) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1117012562409111636) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032807) (lf 138003609108554) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 7010555472807673069606) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 85770967351324) (lf 8560262135479863541828) (lf 1368199)) (node (lf 7046832137) (lf 1008916274136809524) (lf 7046832137) (lf 7046832137)) (node (lf 130305886871749) (lf 1130491476795719692) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 1044926379994693640) (lf 2023651) (lf 2023651))) (node (node (lf 96767761850508) (lf 1138794) (lf 96767761850508) (lf 96767761850508)) (node (lf 16040452267) (lf 119860458373196) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1103509462390210586) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 125351439925259) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1026926275271098432) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 7305631313796454940698) (lf 3391789) (lf 3391789))) (node (node (lf 10805813393) (lf 837764095804915756) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 1117018059967332438) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 720652908340805640) (lf 136355080077512) (lf 136355080077512)) (node (lf 3514795) (lf 7969876236634862157862) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 7969849220534656024624) (lf 286731)) (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 4899528713) (lf 137999716098084) (lf 4899528713) (lf 4899528713)) (node (lf 15906676909) (lf 1044916484389896200) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 425995) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 136347495612468) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130491477332590612) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 14899675144) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 981890277923356683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105564995944592) (lf 125358956118106) (lf 105564995944592) (lf 105564995944592)) (node (lf 120410684874907) (lf 1103473179177041956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7969885229540465754124) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 10469687324) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 9150593976835685220424) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798886) (lf 16443490488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 8781695102167609573408) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3375485) (lf 891817192172601406) (lf 1335435)) (node (lf 6778429477) (lf 1026915280154820652) (lf 6778429477) (lf 6778429477)) (node (lf 127556839325892) (lf 134701314785288) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040706222) (lf 891797393312530440) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187975) (lf 136348502523956) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 12482936890) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1130534358286712852) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 1071965570347876360) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416376981) (lf 981896874993221643) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629402) (lf 8486421110491804434490) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373598) (lf 1130534359360454692) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227927) (lf 8560081965106489327636) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 138003609059396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293515) (lf 972878685588357156) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 9060401163) (lf 1071975470918910040) (lf 10000375941)) (node (lf 126455045701766) (lf 900822184887795764) (lf 126455045701766) (lf 126455045701766)) (node (lf 927853687049044106) (lf 134704670638088) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 891802890870751240) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 12885770304) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 1130493676758532122) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 7231790286609372577804) (lf 2007277) (lf 2007277))) (node (node (lf 32437539397651) (lf 125353386082390) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107357) (lf 8412634137495366893632) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214430691488) (lf 1103509463195516966) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277089) (lf 999895884366217238) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 105564659515436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 125351439925332) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032805) (lf 138003609223256) (lf 8121032805) (lf 8121032805)) (node (lf 3277145) (lf 8560081975002093977638) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106507) (lf 1008892087498440732) (lf 8560262136579375169606) (lf 106507)) (node (lf 90067113590792198824411146) (lf 112155823800372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1130494775330652172) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 882798990016725000) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 864793387331960843) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 13691076684) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 1130494776672829472) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539944263818) (lf 136348502524010) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 8486421118188385828936) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304034852) (lf 1130512369932877872) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 828755800259641370) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 8043645201829859950636) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821732469624815622) (lf 9150593986731289870426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535475786) (lf 101164465094664) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424613) (lf 999917875672842278) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7969876242132420296752) (lf 548899)) (node (lf 15235080355) (lf 1026915279752036396) (lf 15235080355) (lf 15235080355)) (node (lf 7047028805) (lf 137998104625160) (lf 7047028805) (lf 7047028805)) (node (lf 909419) (lf 738672804676943880) (lf 909419) (lf 909419))) (node (node (lf 112711552966797) (lf 109960223064116) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532859376786292748) (lf 1026943867054456884) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071978770998051014) (lf 1130496974890811412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 972881979022753800) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 105560230330379) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 1130500274499485732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 999881590580625428) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 1117002666804592712) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726957799) (lf 1103489673596534846) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 8560036937906308562980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3473789) (lf 1071961177267748926) (lf 1597603)) (node (lf 125905692565637) (lf 12482723892) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 134701985955848) (lf 50032947060803) (lf 50032947060803)) (node (lf 909417) (lf 747685501624123400) (lf 909417) (lf 909417))) (node (node (lf 1302667) (lf 12885426187) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 125356808634426) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 9445854496202495295672) (lf 1044953867785797640) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139159) (lf 1117004865827602443) (lf 14564139159) (lf 14564139159)) (node (lf 105016045559963) (lf 8486484160886587736122) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 101166210785318) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7305793440084505690132) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1116978477548781596) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 119852807929940) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1130534361507938372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 999903581887250468) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 85765396856843) (lf 7969885257028256448574) (lf 13221666949)) (node (lf 2617548809) (lf 1008911876090232884) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 134705744510984) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 792724797103849480) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 13422477384) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 134702523695130) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 999880490532110348) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787617948) (lf 1035933474257272896) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181492323) (lf 1103478677137915946) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 122058139942934) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 11543429164) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 1008926169741606998) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 138004280361064) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473755) (lf 909828290939273254) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1155211) (lf 1116978478555529244) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 112157300195380) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464460) (lf 134702523580428) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 855780690384781320) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 102260353220619) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 15033172052) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 138001058627616) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 828755799320117260) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 774704903452196892) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1008916274136907848) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229124) (lf 1044931878425788464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 7969885237237047148570) (lf 3522869) (lf 3522869))) (node (node (lf 8265006124671624773776) (lf 864785693569187884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 1117012562409242714) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 122055186022408) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 8560081977201117233194) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 8560181059691454447664) (lf 1204357)) (node (lf 1351717) (lf 1026915279752052780) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 134700240912392) (lf 5973286921) (lf 5973286921)) (node (lf 909359) (lf 101165136265224) (lf 909359) (lf 909359))) (node (node (lf 7527046286980976582794) (lf 5637570571) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511147) (lf 1035953265466703924) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510190665) (lf 138001058529300) (lf 6510190665) (lf 6510190665)) (node (lf 1693419988264583272) (lf 972885277557686280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1252017190627065862) (lf 1008916276754251848) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1387172460461703188) (lf 126459138850916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853149) (lf 1130512369127571492) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 6494001592850987663380) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595480224) (lf 112157300260940) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805324288167) (lf 1103500668712976446) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 828759099465662500) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 122058945527876) (lf 1409359877)) (node (lf 125355399856260) (lf 688180) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 134702925594632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315726385) (lf 891800691847462920) (lf 7315726385) (lf 7315726385))) (node (node (lf 1433735) (lf 13690830855) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 109964048269376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623812) (lf 1103490770423824406) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105595) (lf 5682263784414951669772) (lf 2105595) (lf 2105595))) (node (node (lf 14564139169) (lf 119852807913483) (lf 14564139169) (lf 14564139169)) (node (lf 105015911211163) (lf 9150611983537613340730) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490649) (lf 1103489671985922086) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391773) (lf 6125057705276382412822) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 918828887084269612) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 136347495612500) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 1103509465343000646) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 999917875538624548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 837755296490422283) (lf 7453376426261984362564) (lf 188423)) (node (lf 7046750217) (lf 918844280247222324) (lf 7046750217) (lf 7046750217)) (node (lf 5167947789) (lf 1103463281961631756) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 891803990382395400) (lf 2007267) (lf 2007267))) (node (node (lf 401425) (lf 15436177510) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 13422641224) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 1103490770692259866) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636552814) (lf 6272586616372495335436) (lf 25636552814) (lf 25636552814))) (node (node (lf 102815008792731) (lf 123154362876000) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 8486484164185122619456) (lf 4228341807) (lf 4228341807)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179))) (node (node (lf 10805829789) (lf 126455380754476) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878448541828) (lf 1026943867054456918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 1130534363923857512) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375457) (lf 1071957877524906022) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 11543863340) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 123151745450036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 647243) (lf 1130514566540247052) (lf 647243) (lf 647243)) (node (lf 958565) (lf 972874282441244680) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 102261695397899) (lf 12013756563) (lf 12013756563)) (node (lf 401425) (lf 16643981396) (lf 401425) (lf 401425)) (node (lf 190221619183690) (lf 1103490771094913056) (lf 190221619183690) (lf 190221619183690)) (node (lf 3482023) (lf 7305703363693911605260) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 85767678754844) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 1008916274136924232) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041038983332) (lf 1130534360165761072) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 7305658338692754096160) (lf 3473723) (lf 3473723))) (node (node (lf 6644080675) (lf 8043681230626878980140) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177416278150) (lf 1117015860944126048) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742765) (lf 738671705165299720) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 882806693846089776) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1044936280431722544) (lf 155653)) (node (lf 6644129827) (lf 8265060173910305767468) (lf 6644129827) (lf 6644129827)) (node (lf 40136939708425) (lf 137998105485324) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 891794094777597960) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136196747268) (lf 1026915279751708683) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 119852807929908) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 108863999754248) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 105558753935371) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318457409680) (lf 868438) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350171) (lf 138003608764448) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 972878683977744396) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 109961632350236) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744825) (lf 9150566955237920948296) (lf 141300197744825) (lf 141300197744825)) (node (lf 65428391780423) (lf 138001998348358) (lf 65428391780423) (lf 65428391780423)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3539321) (lf 1071978768916922416) (lf 1335431)) (node (lf 3020201989) (lf 8486511174787770613804) (lf 3020201989) (lf 3020201989)) (node (lf 128107668906181) (lf 137999446966280) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040902862) (lf 122055857192968) (lf 16040902862) (lf 16040902862))) (node (node (lf 647215) (lf 125351036878859) (lf 647215) (lf 647215)) (node (lf 103915460059277) (lf 105565599039546) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510157841) (lf 138003608666132) (lf 6510157841) (lf 6510157841)) (node (lf 141303956185305) (lf 972886377069330440) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10671546515) (lf 109958276907019) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 16643981418) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 138003608797220) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 999892585697067028) (lf 3326229) (lf 3326229))) (node (node (lf 8117414155484147122316) (lf 85769021210652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644342851) (lf 9150566957436944203852) (lf 6644342851) (lf 6644342851)) (node (lf 131407143297191) (lf 1103490773510832196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 8560081973902582349860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 1071965575314260038) (lf 4630618117)) (node (lf 127005338427555) (lf 15435874356) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 138001997414408) (lf 120410282221763) (lf 120410282221763)) (node (lf 958563) (lf 101166075904008) (lf 958563) (lf 958563))) (node (node (lf 7600842271574581133446) (lf 1138774) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587207) (lf 1130534358420930582) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105581) (lf 6493920523659648335884) (lf 2105581) (lf 2105581))) (node (node (lf 118759605141654) (lf 119852807929867) (lf 118759605141654) (lf 118759605141654)) (node (lf 9224218816401005428890) (lf 900825485704495168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397716005191840) (lf 1130514568285077542) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 7305676347593705472022) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 94565113954348) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1026943867054456916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032805) (lf 1103509465611436106) (lf 8121032805) (lf 8121032805)) (node (lf 3359063) (lf 7231916401692590342182) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 85770967367708) (lf 8781623064364780814404) (lf 1630343)) (node (lf 1333122667527847972) (lf 1035937872303685684) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 112713566560397) (lf 1103472078054785036) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1071947978161569800) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 123158993305676) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1130534358689366042) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 999883789067042828) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 1117018061242564708) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 1035933474525855808) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280644) (lf 1130507971886301232) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 828753601236353050) (lf 3457325) (lf 3457325))) (node (node (lf 12953329821) (lf 7527136367765052981292) (lf 12953329821) (lf 12953329821)) (node (lf 56630687883331) (lf 126450951569494) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 738667307118723080) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309923) (lf 7969885243834116915238) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 999903582692556848) (lf 548875)) (node (lf 15235063971) (lf 94563772039212) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 137999850315814) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 1071938082556772360) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 1138740) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416781) (lf 1008926169741606964) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 1103472078591655956) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 127555697704968) (lf 974951) (lf 974951))) (node (node (lf 10182981046450943836164) (lf 1008911878707740736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 8560181039900245147660) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 119857237147676) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557105825) (lf 9150611991234194735176) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777123) (lf 16846143672) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 6494001601647080685604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3391869) (lf 972881985465417790) (lf 1597579)) (node (lf 6778298373) (lf 9150611975841031946284) (lf 6778298373) (lf 6778298373)) (node (lf 127557845983430) (lf 137999849668616) (lf 127557845983430) (lf 127557845983430)) (node (lf 131407076245678) (lf 909811792090447880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 12482723851) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 12482953274) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1130488178931875862) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 972888576092618760) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563860629) (lf 1008918475777507404) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814563866) (lf 918836585679126586) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 1130496976098770982) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 891813891221798932) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1008892085552283676) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 1103509465208782916) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 122058140057636) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 127558248497256) (lf 11074117765)) (node (lf 126455515504774) (lf 1035930175722176564) (lf 126455515504774) (lf 126455515504774)) (node (lf 981897982156300426) (lf 138003205521416) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 972867685371379720) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (node (lf 65426780905495) (lf 1130494776270176282) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007261) (lf 7305577262904345001996) (lf 2007261) (lf 2007261))) (node (node (lf 50029725442067) (lf 7114244107) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 8486421113790339317824) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1130531060959739942) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 8781442895090918227990) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 109962706092076) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 1117018059967332436) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032777) (lf 1103509466550960216) (lf 8121032777) (lf 8121032777)) (node (lf 3359067) (lf 855785095410728998) (lf 3359067) (lf 3359067)))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 1044957172629045318) (lf 221195)) (node (lf 90068884478223274941366282) (lf 112155958018100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 1130496974353940492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056371) (lf 891806189405683720) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 900822184887795723) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 136353133035596) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 1130496975696117792) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 8560027917512914272268) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 774704901304713244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935485086) (lf 9150503904843137646664) (lf 105565935485086) (lf 105565935485086)) (node (lf 128108474425541) (lf 1103492971191943216) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424565) (lf 7305703371390492999706) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 8265006130714777223212) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 1026940568922259546) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164705535475754) (lf 882782497342062600) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3457381) (lf 8560262118987189125158) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 94565114216492) (lf 12013887651) (lf 12013887651)) (node (lf 4899512329) (lf 134700106678280) (lf 4899512329) (lf 4899512329)) (node (lf 7449960527) (lf 747680004065902600) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 109955995041803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 1035951066443415604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510207049) (lf 1103478675661520916) (lf 6510207049) (lf 6510207049)) (node (lf 16645021926) (lf 1044939574134423560) (lf 16645021926) (lf 16645021926))) (node (node (lf 85771907383428) (lf 109960223162440) (lf 85771907383428) (lf 85771907383428)) (node (lf 102266595197074) (lf 126458870415456) (lf 102266595197074) (lf 102266595197074)) (node (lf 9224371956382669815962) (lf 134702523777060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 828747003763834900) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 10469851164) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 1008918473160163404) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 1130511271360757822) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 891820490707484740) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 12885426228) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 138000520839176) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449944113) (lf 792721498568917000) (lf 7449944113) (lf 7449944113))) (node (node (lf 1433739) (lf 12886040640) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 126456320278586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 1071975465952673800) (lf 2056411) (lf 2056411))) (node (node (lf 12416458901) (lf 1117004867103031372) (lf 12416458901) (lf 12416458901)) (node (lf 103916399583387) (lf 981886980462428218) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288929) (lf 134702523793446) (lf 6510288929) (lf 6510288929)) (node (lf 3244315) (lf 999907978860085268) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 11543150636) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 123151745466452) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 1130514570432561222) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 8560145024297365651492) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 8560262132181328658494) (lf 13221798021)) (node (lf 7046750245) (lf 1026926274868150324) (lf 7046750245) (lf 7046750245)) (node (lf 5167996997) (lf 138004279394312) (lf 5167996997) (lf 5167996997)) (node (lf 13651122103079349665842) (lf 101166210138120) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139273) (lf 15301959780) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 123158724870216) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 138001058578458) (lf 53332287348821) (lf 53332287348821)) (node (lf 1810621) (lf 8559955859918876213260) (lf 1810621) (lf 1810621))) (node (node (lf 85232590831888008332066826) (lf 119853881704459) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 105560230494272) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 1130500274902138922) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 1044936278686892054) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225564) (lf 119858310889516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026932878649893058) (lf 1026940568519524438) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659657) (lf 130856782831726) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490139) (lf 972878685722574886) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1269899) (lf 94561490010123) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 1117004865827602484) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 1130507969470382092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 882802288551657480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 15301640276) (lf 401453) (lf 401453)) (node (lf 136354476007624) (lf 1130507970812559392) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 999892585160196108) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 1026930672914825288) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 1103509463866605616) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 6493992592248802672672) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 1026943867457142880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893035) (lf 1044912086343319560) (lf 893035) (lf 893035)) (node (lf 3424615) (lf 1044936280029069354) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 8781541988576371720240) (lf 1335429)) (node (lf 3557072931) (lf 94565114232876) (lf 3557072931) (lf 3557072931)) (node (lf 7047028745) (lf 137998775795720) (lf 7047028745) (lf 7047028745)) (node (lf 7449960551) (lf 882787994900283400) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980775231620) (lf 9060401204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 125351439925300) (lf 97318390292621) (lf 97318390292621)) (node (lf 630857) (lf 1130507970007253012) (lf 630857) (lf 630857)) (node (lf 1693419988264583256) (lf 122058944577544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777031044682629126) (lf 1008916274136809483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363716796102272647188) (lf 15301689444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 1103492970386636836) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223))) (node (node (lf 6936696433977169445004) (lf 1026906483659014172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602263833815416992) (lf 1117004865827668044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608413863) (lf 138003609010238) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 7010555471708161441828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 1044942878038360132) (lf 2483101701)) (node (lf 1026915284114751620) (lf 704564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 138001460477960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 892977) (lf 122056528363528) (lf 892977) (lf 892977))) (node (node (lf 1695879) (lf 13690830859) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623764) (lf 1130512368188047382) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429))) (node (node (lf 101165808402580) (lf 123154362794068) (lf 101165808402580) (lf 101165808402580)) (node (lf 102816351084699) (lf 1035930175990972474) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025179297) (lf 1130511269750145062) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 6493992586751244533782) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 94563771777068) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1008926169741606996) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032807) (lf 1130531063107223622) (lf 8121032807) (lf 8121032807)) (node (lf 3424597) (lf 828755801064947750) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 900805696441352220) (lf 7969885260326791331908) (lf 319495)) (node (lf 3288637449) (lf 109956800512052) (lf 3288637449) (lf 3288637449)) (node (lf 7315496973) (lf 1130484879725854732) (lf 7315496973) (lf 7315496973)) (node (lf 2007251) (lf 909818389160312840) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 868359) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 1130512368456482842) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640652350) (lf 828747003226963980) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120407194837147) (lf 123152416636939) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 981890278997311552) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 8560181045397803286550) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 11543593004) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878649892996) (lf 123152416637014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108541542600) (lf 666609712007053320) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408225) (lf 999903582021468198) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42334217805837) (lf 837764092583575563) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 125351037141044) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 647239) (lf 1103500665357533196) (lf 647239) (lf 647239)) (node (lf 958549) (lf 122057602236424) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 102263910383674) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 14630469718) (lf 106114751783085) (lf 106114751783085)) (node (lf 190221619183642) (lf 1130512368859136032) (lf 190221619183642) (lf 190221619183642)) (node (lf 3514795) (lf 8560081960708442816524) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 981870486713958428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421881) (lf 109958277021768) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 134702926594110) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 828759099197227040) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 8265042159511796252716) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1035953265735155812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893029) (lf 747678904554258440) (lf 893029) (lf 893029)) (node (lf 3441003) (lf 891813893100847152) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 1071957878195994672) (lf 548869)) (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 137999045009434) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 972858889278226440) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 94565113888779) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 123151745466420) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 111063023042568) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 105562176667712) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 16643981398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 1103509462792863776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7305793435686459179020) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638235) (lf 112160655638556) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 8486511190180933402696) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 138002266783818) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 8560172043696106668064) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3187075) (lf 8781695110963702595632) (lf 1597575)) (node (lf 6778363941) (lf 1008900881645305900) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874296258756) (lf 134701180551176) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040902830) (lf 1044917583901540360) (lf 16040902830) (lf 16040902830))) (node (node (lf 81605370723245044590002182) (lf 9060565044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 109963645616186) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644405983100600336) (lf 1103509461987557396) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303956185273) (lf 122059078811656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86871553228934) (lf 112155823800331) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 864793390150582330) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 1103509463061299236) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162391) (lf 828759098391920660) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615890572) (lf 981870487788011548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 1008918473831350348) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1130512371275055172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 855785095276511268) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 1105931) (lf 1044946176573243466) (lf 2483200005)) (node (lf 95668720124038) (lf 868404) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410416439491) (lf 134703730999304) (lf 120410416439491) (lf 120410416439491)) (node (lf 958547) (lf 855774093314916360) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (node (lf 65426915254343) (lf 1130491477735243802) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105565) (lf 828743704692031500) (lf 2105565) (lf 2105565))) (node (node (lf 118759605141652) (lf 123154362794070) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953559227) (lf 918839882737614912) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 1103500667102363686) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211553) (lf 828759098526138390) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 1116987273641361452) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 123152416637012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258185) (lf 1130534361910591562) (lf 7047258185) (lf 7047258185)) (node (lf 3424599) (lf 7305703377987562766374) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 85767678558219) (lf 1044957172494827588) (lf 9740205138888510980100)) (node (lf 1400875) (lf 109958276907060) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1130493675819008012) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 792726996127137800) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 125358016593996) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1103472079396962336) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 7305631306099873546252) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 126453166194790) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583406) (lf 918844280784126024) (lf 105565935583406) (lf 105565935583406)) (node (lf 107598678076773038304280612) (lf 1103489672657010736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7305658335394219212826) (lf 3522861) (lf 3522861))) (node (node (lf 15100813469) (lf 864785692092792876) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 136347495776342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 747674506507681800) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 999907980068044838) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 8560145030894435418160) (lf 286739)) (node (lf 11476983971) (lf 981879282807242796) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 16846143605) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 693636807732150280) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 102258474123275) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403915789) (lf 1026940568519524404) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1103473178103300116) (lf 16040714439) (lf 16040714439)) (node (lf 974935) (lf 130854232637448) (lf 974935) (lf 974935))) (node (node (lf 10182981059645083369476) (lf 1008911876090232843) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 14630600794) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 999910177346502668) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 123155772080156) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 1035937872572366920) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643271) (lf 134705745166440) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 828753601907441700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3416479) (lf 122058542874686) (lf 1335443)) (node (lf 55528894341157) (lf 1035922479409578028) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557845983428) (lf 134701583253512) (lf 127557845983428) (lf 127557845983428)) (node (lf 131407076245678) (lf 972862187813158920) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 12483387450) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 119859250413626) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1130491477466808342) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 122059347279880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458903) (lf 1008918473160097803) (lf 12416458903) (lf 12416458903)) (node (lf 1414162721943142426) (lf 1116994970223018042) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 1103478676869480486) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293463) (lf 122058139926548) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1035940071595622476) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 1130531062973005892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 1044936279626416164) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 136348502523915) (lf 130856783380590) (lf 13221601413)) (node (lf 1035923583015338118) (lf 900825483422728244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 16443490312) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 1044925280483049480) (lf 811091) (lf 811091))) (node (node (lf 139277) (lf 15033171979) (lf 139277) (lf 139277)) (node (lf 7449468971) (lf 112163608428616) (lf 7449468971) (lf 7449468971)) (node (lf 12618104419557713788998) (lf 1130496975293464602) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 136348502523990) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 918839884214009920) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1103512761730449446) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 112161729380396) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 126450951569492) (lf 125907840344261) (lf 125907840344261)) (node (lf 991337) (lf 1103512765085892696) (lf 991337) (lf 991337)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 352267) (lf 1026906483658555403) (lf 1044957173837004888) (lf 352267)) (node (lf 90068884532267570048622602) (lf 981896874993221684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 1103478675124649996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 972870983906312200) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 918836583665713163) (lf 10403094675) (lf 10403094675)) (node (lf 401455) (lf 704596) (lf 401455) (lf 401455)) (node (lf 15101272265) (lf 1130500274231050272) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539877081226) (lf 94568469331996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 109956934828104) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132901) (lf 1130514568956166192) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473717) (lf 891813891624452122) (lf 3473717) (lf 3473717))) (node (node (lf 15100813457) (lf 8412580083304722071596) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986883) (lf 9150612001129799385178) (lf 113812943986883) (lf 113812943986883)) (node (lf 13355938164705535279146) (lf 891789696731021320) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539301) (lf 828759099868315690) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 7453376415266868084784) (lf 1106053)) (node (lf 15235113123) (lf 1116987273641623596) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 137998641561608) (lf 48933166948361) (lf 48933166948361)) (node (lf 909415) (lf 765694402843820040) (lf 909415) (lf 909415))) (node (node (lf 7526974222789667537028) (lf 112155286732811) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068532859376786243596) (lf 123152416636980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 647241) (lf 1130500273425743892) (lf 647241) (lf 647241)) (node (lf 2039929) (lf 891820483057057800) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 109960223178824) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 15033253984) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 1130507971080994852) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 837755298235498524) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545776) (lf 1026932871938080844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777063) (lf 1130512370872401982) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 999892586770808868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3539325) (lf 909834889216999492) (lf 1089541)) (node (lf 125355869642914) (lf 13422362676) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 16443179016) (lf 58829979639883) (lf 58829979639883)) (node (lf 909361) (lf 101165807435784) (lf 909361) (lf 909361))) (node (node (lf 1695883) (lf 13422878792) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 12483117114) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860928987282) (lf 1130500273559961622) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056379) (lf 127558247841800) (lf 2056379) (lf 2056379))) (node (node (lf 14563942549) (lf 9060401236) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 9150593969139103825978) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556769312) (lf 138001058676774) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277083) (lf 8560181044298291658772) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 864785690750517292) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 125351037157460) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 1103500669249847366) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 8560172045895129923620) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 10469212171) (lf 1044957172092174398) (lf 1105927)) (node (lf 3288653833) (lf 1035933474257109044) (lf 3288653833) (lf 3288653833)) (node (lf 5167996941) (lf 134706147213320) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 855775192826560520) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 1130507970409906202) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445858999802391134396) (lf 8781316788803793485836) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85232590957989897477251082) (lf 1026943869403299936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 981890277923536960) (lf 35738356244527) (lf 35738356244527)) (node (lf 106993846205060452603936802) (lf 138001058709546) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3309863) (lf 1071957876451164182) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 123156845821996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 918844288368394372) (lf 119853881704534) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 138004683014254) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 122058140074022) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1400971) (lf 11543830572) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 5772050484) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472097415308) (lf 1103490769752735756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 891809487940616200) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1026922976333217803) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 15435874388) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 1103489671583268896) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8560054939110678544396) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 774704904928591900) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 109958277005384) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003056068993060733092) (lf 1130531061630828592) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 7305649331493499338784) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 7527172396562072010796) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 9150612004428334268512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 675621309442588680) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 7969876238833885413418) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 999917876343930928) (lf 1597573)) (node (lf 29140078338083) (lf 981879283881033772) (lf 29140078338083) (lf 29140078338083)) (node (lf 119310502125765) (lf 134700509380616) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833871) (lf 891795194289242120) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 5771788299) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 1117018059967332404) (lf 130304007577771) (lf 130304007577771)) (node (lf 5167980561) (lf 1103490770289606676) (lf 5167980561) (lf 5167980561)) (node (lf 1693419988130267224) (lf 1044942872669356040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1252047976952643590) (lf 1026930675263766600) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1387172460461588500) (lf 136354743648356) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101304989) (lf 1130514568150859812) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 1035913683047972892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 112157300277324) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1044939575007182910) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 7231916400593078714404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 972886383511928902) (lf 4630585349)) (node (lf 125355869642884) (lf 14630469684) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 134703328296968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 860209) (lf 1044923081459761160) (lf 860209) (lf 860209))) (node (node (lf 1433759) (lf 1106004) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 12885590080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974708232082422267924) (lf 1130514567211335702) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413))) (node (node (lf 118757994446996) (lf 9060565076) (lf 118757994446996) (lf 118757994446996)) (node (lf 9224227824150620029098) (lf 1116994970223198266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490593) (lf 1103490771497566246) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473693) (lf 6494001593950499291158) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 1008900880973856812) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1035947767908483156) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274569) (lf 1103512763877933126) (lf 7047274569) (lf 7047274569)) (node (lf 3473749) (lf 999892586905026598) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 900805692213133323) (lf 8560181070686570725444) (lf 581639)) (node (lf 7046832165) (lf 109956934729780) (lf 7046832165) (lf 7046832165)) (node (lf 12249124496039062568972) (lf 1130485979237498892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 972868784883023880) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1106026) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 13690896460) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 1130514567479771162) (lf 66526426882121) (lf 66526426882121)) (node (lf 25636552766) (lf 7010456379322219577356) (lf 25636552766) (lf 25636552766))) (node (node (lf 102814874558611) (lf 1117015861950873696) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 8486511185782886891584) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 138003608846378) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 999917874599100438) (lf 3309867) (lf 3309867))) (node (node (lf 12953329823) (lf 136350985551916) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 1117015860944044118) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 675616911396012040) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440993) (lf 8560145025396877279270) (lf 3440993) (lf 3440993)))) (node (node (node (lf 80999653353768227677749252) (lf 94567060373548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 126450682986548) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 909391) (lf 138003608600588) (lf 909391) (lf 909391)) (node (lf 958517) (lf 1044931877552914440) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 900825483422728203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 15033172054) (lf 106114751766673) (lf 106114751766673)) (node (lf 190221619118106) (lf 1130514567882424352) (lf 190221619118106) (lf 190221619118106)) (node (lf 3383707) (lf 882806691430170636) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 1026906483658752028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421873) (lf 1117002666804428872) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 138001461477438) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 8560081971703559094304) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 900814490588217388) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 893005) (lf 792714901499052040) (lf 893005) (lf 893005)) (node (lf 3457387) (lf 909828291610361904) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p33656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36628eec3710d6e477455b51e18d6e477e59391dd86b22b2a8edc68f0dbd47661878318a3af36642418da2a3ab01d435b827f04fa00bc05f9114a26706dc8ac510f837e44ca41cc83b1072443a390c72110521c0a8e9cccf0bce337a8e8c4910c55473e0e0836ea39b097468651cb85d218aa8e4c0ef227d47168e291aca25b02b4059912ca20319fc88051c78d6e0c841b351c585d21adc8e1c36f05d2030431551c18c263642880c30f220146868d08cad035632ba8dfc1a919da06ac0d68ccf226632d28b8d1710c47017438c8755014e188c12151bd8182030c1b751bb8d6a35748708d5aa37307f42c38242a36f205c3a951b5823632d28d9c0d3019a304a8d8c7490e0b205c38251af8d6a31248708c44a35b18dc6c851ab8bce35128d4c6b5090612146a290e11a81048e02d80a722ea048a8d3c6b50a6235228d2c0db014d440618c910106551dd641d8774a347035c0698c24a34306b40d88cc6a33f35142c38db4a33b20a438650938caa1ae4849880ea3371bfc36f51998cf21bfc8875197a0fa1f9a8cac04d01291d463a8919390521d6a8c8c48d22fd463e0d58175014e02048c6c713104e1c2a8c5c6b70c262cf28c4c483090a36d237bc7a3014e1bdc38e51878e2e029a8c2c0a707d21c5c8c1c8170f3d460602e805f1a8145fe35a8530a2fb00bc1405167a2b233ba8b2c6b5090612148aacd6f21c235aa899c0752265450e8708db8847f36448b2823f22f91bbe35b81bb06dd08fe8aa823f05ca018c35b86b522860dbc12380b3018206a40e4803303ea081c22891671ae2016c6af8dc30dde0a141438c66a2cb0b94031912322c945f636086bb0d6e45ac0dd839d06cd45ee8ba80a6a2f345cc0535177902e1caa8bac72b102e1c5a8b9c71922e3434c08d516f8bce32fa8b6c06d00de333a116c8270e4d0896112822d04522702898d1310e0145968b282e522d3018c123516585ca01cc8b28d910d6a00cc8b580c1035207240dd84511abe07d48b4805b1a4a45b46b84737900a1cda8b6c25d050a3124377c2cf00de120c2f3826d0eb61bbc38a80a701ae34128b5c2e5228145a617286b706de459e0e481c51981459635b820f0501458e35b838106cd458616d9140a2bf0dc41b3515d85ca0dba8adc1b1023545660c291488e9f209c3a7515790521cca8aac6c10d7a1adc15d82bf00ee0b848a9c2090501454624485308f37209c3cd514f90521c528a6c1bb0d6e0b6c1c3836aa2971d140e951498d6e1ad48a3c07502d544be897817500e632128a2c36f05b60e728a1c6b703760e0c1b551418d6e0dba89fc1c1222944f639688050ea944ee39388270e0142f64148720847f1adc03b823e8eaf01e485e46f58dea1d5a89cc83d0ff720bc3fd51378eae029c37a871aa2671adc35a9132847f0b8413e4237846e007411f513580ea44ca894c5311bad36468948d90a26703d40b75131904e1c4a897c17102e605d46558c85225b012c04a512b9b8243846e351298d6e02e405d836e9b23364417282db1aa235ec12b8c589b231adc1b38c591b220e046bd825704ba3544893d1231a55449603182e52247081c123512184ae35ea405c6410df71bec405511fa0fe1a6288ec06507520fe288dc01f006608d288cc68d222f1b7437fc8390dfe20ae41586b8a22b1adc35a911380ea05ba888c48d0a614206343908086d312342a0436786d202fc1b35101a2021dd2109c211042619d20f4c34f0a4207a237ec6fd1045443e34386dea21b206c885c82f0ed51be640e86f90f160dd2884c67d095612f2883c69107c6133a882c0c30a5d440e10680348fbf14dc33e84ab0fbe1ef425e510190761da2861c31b0edb1ae4861876ca1ff19e434e50fd8e7a1ef640f87bca1f71ee43e6c83b0f99204e32a87d1103e204a87cc4cf0f721f1641d87c4a1ef1adc1a08343062209ea87ac73d21e7207c3b641e983d202240d150f1869e1b5a877c2e104f143b616f827aa1d7207440f87dea1d319f426b84ab0975439e00d803107ad4396105820921b9438e1a090dd00ee0824170827a8a570ec429550e180f2121c1d88450a1bf435c2048ea48d671b8c35943458d6e0d241a250dd8d6e0d1286dc0ad016214a286cc34d0dad435e20c84071d51435603283f48003001c002800108fa101c26483e7023a1e84869c8050e5943460328487219f0fdc2c7c58f0b3219d2866c1c7024d432e05b80bd006943262fe90c78cf615ac862c6b90fd6430e40f8830841b082c1068674a183019424383f4a17f01e462890bd8912114285dc49101893cd628e84729e273ce478984c91e6942e60de8528a16f1b9435950b58d261ac2859c031022942c628e8476a15f02ac05c81f2a15b13b435950ab8d021aca854c309214f02fc0f950a58bc6177434986af0d7619d2851c0e1071e0c22850c2dd0c5914ae03c84870891149e29580c10a4d427e35c8375105a20bc3c4509d8a420d4436b509b8a421b5a84cc4350bf2425e27d90958d721f34849c83b10554246171827ca11f17e421a85eea11b19e434d856710361fa641787e8a117181c844c291210f1ae43b2880d1065421628e86d6a10710d428050818d361b7483fc81920fb20ec41c507b85ce091a83cc6790d3a193418c424f841e0b7c1275077895e13ea83ac2f70c020a4234cc6790d3141ce24e84a31751) (ReplayFast.packedGroup 6 0x187c0d480590e22095c30a8cd71aca03ac90591f70e4e05c40ba8827191231d438080670d3a00f468b46158e220bb430f80c1017e18540b5862b0c26339230ac1a901a20b4412981cd018202fc02c86c10d6a1aec03680eb241647dc396872b100a205c3aa87190f020e6c053835f0c560c9c0a78d0f0c2a2c3a388c1cd022e187c0e582ed035202fc02c8ccd1a7203ac905871123ee1cac635817102e6205c6488781225a34ac69682cd064e0d7a8b2c0c1017e18aa695d2250542473469847118c3e333403682ed01a206a405f80b30d6e05d40e88d0d0e960c9c4028d2d0e2209f4141803900fd3436075806d180e054a644c3ff018202e420584151b2e32246ca4c078d6a1ccc414874711bb0d740e942ed86e2034430f81a9015a02fc02c88dd0eaa3334036920b0e4e1cb441388050e161c6460380a705da343401e825d1a6234dc1809229050634ac63542ed8c3e3334036837101a202b405f82ed1a621a741808c6b050600e46954c079a92072469c8373235234c23aac61f015a02fc12b8755061233423aac1a904ae034402c806d24161cb440287190eaa47cc1298c069a7b15f43174d2b82ea01fa687cd63242634aa603c1a9018202fc68981fd0596029c12191650afa18bc6bd48dd86e2073430f86c10d7e068c69e8c0700da1b0435f81cd0c3e068c02c81a9180e482c12982570e56205c39a80eb02e202fc0a988dd1a2635c413381c9242d237605f922511ba349468781c92462345a603c61f017e095c1298c0719a134f636086bf039a187c0d1817101a206a406080b300b21ad4666806d01d6482c393872d0e56209c40288170e021c6439a815302aa49346a290e1089a11946a08d3d081600fc033524d80da06a46a481c91a7247741ab8437014d492e16682c31ac948ee06080bf0902120c6dc8dd71ba71694317461f8386187c6a492411a4a48546af814902d6030405f80b901661ad413082471ba600cc91d84512493375c923c5e71b85491616a8d62a48748546879241817e02e48915127817e02e48934dbd8b4a48ec68d82611b7948fe20283e8a47b15f4124523b818202fc2cb862e8c3f070c8878cc10c3e070c91cc2571ae148de35a86b706b22aba919ccff21c233f230fc0bf015a0c240db825323f6070c1b8861f1a4a070c9098d5e99d333b49098ce8a3f702b405f80d1019233a48fd8c628c3f05240b581b7038606a406080bf00b2187c402872d0e9634140d480b300b21ad435b811b03a20394919523585060c02919c17102d9187e16581fd00de1c643aa80a7048615f430f862f1bad48c607581b100de0c9c0a9920b22a745dc39a514f802a029c8a786ec8ebf1f643af4d138d6e344c6aa807722a548b69168ce4a4270824909522f88a2347a916c3271ac51e5e40b8796a457082415d47a38f0a1e8a914c2c101be489469682cd1a72489e1c08308a44b01cc35b829d04f946a623c91a91aa2488e16e862aa4434634053521f809a0a8490ec2090469486e38a80a6a43300ec02c80d102e6019c390810aa42f35541938d64a42b01dc11452138d6e01dc14c827ea4230c9c0a9520f80b2032403f8067241b1c14387520b81d6046a904c32704d5481e25784fca3eb018c8fa51f3817e47ca902c06f04d547be33c91eea407445407781a6a4030bcc1bd51ff80ea1b0435f86b50d6e006c028804d02da05bc0db81a6a3fb0d641ba42298d6e08a28fcc83d0eef20bc3bb51f780b203440d681d1023645dc3a451f3815a0c228f6c0df23f54656070830899130ea41fa4c079996237606f82a906011dae16c83088d3b01cc06f82a923290d6e0f8854a8453083c16f828082d71b0434e81cd0d7e301c0b581a119121dac4ca416b86b6070c88a80e500ea1ad435b816b02e247cc8fb8c070d3a08a446e91dd035e046c39388270e8a07541aec5330a4d0d6e8f991f7180e1a74114910f039a3294607835c84530d6c88781cd045247e435d86c123ba47841aa81cd23da0e6a114c6b5161e238446e910f00ea1aec36091dd23c20d541cd86bf0d6e32c4523821d0452088c4ee91fd02d644540d380930062039414e8aeb089e32d465f826d08661d7c00a87d90de547f688791f8a3f70aa4182513185b2091a6e5c69b18131ae440d882f10591a76604869c99ab102c645c0a72262019a604c8e3180e47cc8ee91e10d6a1adc0f281df132a05ac644876b948e041c57c469d980e331c6048c8b221e32bc1aec0e70d8247cc8ee91e10d760d541cc91f706ba0d6c47088dd180e046c190813f0e5a291c59284d3100a0c3c343869d0eba206c417876b0eee0c64197821d044609b2603d1f30d6a1adc603807501de05b488a818303861b048ee91e10d760d541cc832102722be45928b0509b2372a603d1f323ba47841aa86c10d76301c1cb81350735301e8f991dd23c2308408088df19aa0c8460391f7148e2c94187831b0ee61e4441291ef04c2096c66591f5199947e60e18cc0a3ef1adc55b46fd8dfa1f028fac2d9224543ae8758536a3e71adc8f98ab6907320e440c51f3948e0c3c195877f0f2221148f8d1db160947be343869aa3db01d435a86b702de05ac36086bf005e006c07782350552069a8f5c83d0f9f20bc3e751e985f20dd240ec81f10391c6e38d80a6a3cf1f243f188428f7720bc3dd51e58cfe0c3c18d51e388a2)) (q (ReplayFast.packedGroup 6 0x32946dc4cf393c20bb430f81cb22c6052c06080bf1ba63612663c2ed0296336490a8d5f0c3e45b40d480590d6a07146ce8327059a029c663871510521ccc3ad916502a6003c1388db91bae33be870924699b31ad46dc923b2351331e0b882ed242a052c6af81c51b3a0b34193861f22da06a402c86b5014e1c54414875b22ca36e46eb8ca59a0a43840b981751b86329463f85e7225a0a0c1374caf8d6a44aa0a5c61f05da48548b681a900b2459423e814b19ca333c66c82cf014d052e67c916505da485435a86b7198e052c6578b3519e607246ac8da319de179c6cc4cf38d6a331c0a586b7195e2cd468b91650c3e47040e54caf998e052c68b8cf9035232bc67981c92452343465c4cf3998e345c23e91650c3e0bb490a916d03520164679915f014d33ce6578cc719e532be663814d195d331e67c8cc68297052c68b8cf908fa459430f82ed242a45b40d480591b2a029c8af81c9246735641678da2a2bf0bb490a861f039648cc6c84d9599f206a435a8713104e1d1467988dd245133ce38988270e8a345c4f0861f03521adc0e5916319e635de8af81d09a2f33e408b81c51aed33be30f82ed242a45b423e81a900b233e48b28da31ab20b3c05380c1017e02e405986b508a233bc1d58d94829733e40a58caf198f07346634caf995e072468b5233859e357a68bccaf0c2a2782657c17119f211f48b289e10c3e0bb490a916d035201646ac8da319ea0b3c0b98175014e327463a87150d3a44b44148d1705061bb43ad8caea46345b4918815901d63302918c3271abd336623e916505da187c06080bf017202cc35a91dd08a233bc1d58cd899db33b40b98c92a45f102c0334cb1996a317c658912d19d707e4675522780b2047267cc61f05da48548b6847d035201648b28d25014e1c5c40b872b224e459467c91dd0c3e0bb490a916d08fa06a402c8d25014e1c54414875b064e48bc1358283244d48be17680bf017207d4123522793c247ee05680bf0609478e2be824ca3c3007412451dd85da485430f91ad82d6474c67251898bce11026d5c61f05da485466781a900b236aa893c2ed242a187c66781a900b2357c6d5c1c7241632d2692c2cd248933e606080b30d6a1144019918899df1c5c40b879f073e00cc02c8405247a0fa2663d2291b3a06ec6824cad8e0a1ed24f0c9e1195a35940e48d70996f08141018607212510e616683270022004c0ac843904e132b630f89e119a20bb490a8d55064e06a436086bd195a33bc6b881c7196e34340b8817302ea325c6389241056e44b2656c1bd1ae1278606080bf0c562784176823f1b5633e41769215047e1e0c4f0861f22da06a402c86c10d761adc8938623014e349438b8cc719da0e6c40b8327164e1e7c2f38cac8c47120c3114d25837a0bb4920825d1a49449e176825d224d33e64f08cf91a1206f46eb4cf980b2187c17689e1047e48543c18dab22da06a48ee91e10bce188c0538717102e1e7c656c623018202cc02c86b50c3a32b40de8cff21c2114467e839f07560fa42028cf8995b030405980590d6a370c87084511b720e7c1d58cac8c471ad48d68622a3c333b40de8d5ea35b12140de8ce8a35343846e14daba4523672657c2ed242a356430f916d018202cc02c86b5007a07e400a826d073e179c8f149e185f20bb406080bf0c5608fc35d86c1039a0e6c17a92150c3e1af435b8caf1b5633946b189e1056e081c8c4c2ed228702fc05c82469b570bb406080bf017202cc35a825d048e490c8f08033040e179c9174caf85da09746574d7fa31237042408dc69aef36740e38cb89a271c4c05349e186e60c9c4f04cafa482345a3c1d24b058e3562176c0c1017e18ac176435f9aee16546b542ed85da07141af86ef8dde0b4c16a8d388ddf35441688da286bf0d7c6eb86ef05da07141af861f0d6a35246ce8ce10f06357c1938caf09061214674d1431b8532be3c18d5f03fa187c670806d0352030405980590d6a029c38a87171052205c3ad879f04e2179c6e190e108a236e41cf83ab0b0e32b691f8daa8f0702fc05986b705021e0610482531a491d561298d128e5b333412b8cd08e23484c1298cca8ddf0bb40dc835f01a23412176c2ed19820d7e176861f0d6e07240e38cb9195a32cc12b8253196e32c49098cb5064e4594662835f0c3a2ada1afc2ed038e32cc12b8cb722ca187c65681c91972094c6589213196a0c9c1af806d05a206f465780d1035201643778cc50d6a19a433086b704e22cf43ad85b31052438438a8cbf0906029a377c1c705da45943098cc486bf02fc05986b703ea07f41408cb485db0bb4388875506be1bba311c6b509061214919435f8c3e1cb4129825705a206a406080bf00b201b46bf8cef23f633a40fe832706be1e043c18817100a1d4c31182431a7a34226bfc257037a46a46c6838f1ae11bbe38882ed0dde33d412b8d7f1aca0e3c8d646ef817e0bb438886ef015a02fc12b8cf3244e33ba914c1bd039233d28d6c0ad017e0c246b24811905e204432a475586e21c441768755235302b405f8257061235c2695c1fd064e33ae141826a8eab06f405680bf04ae0c24677472d99c206f466347278d6a2b0a388c2ed19d606f46a442ed85da1c4439391631a6d1c9e1768711018202fc698862b23591c4638881c924711c460e48615a2c63632176c2ed01a2) (ReplayFast.packedGroup 6 0x3574696916f235344446ad516f8b0e33ba890c1cb1b7a44828afd1911afd44866b18077045235448908d0f9ac601dc1148d5104a6343a896c47d08f636d2895c2c705a234c26dec6b501361c7624885308c2b03ac09141cb8e3a072c6de8615224f035403681b3064e375c89386371ae1449e35a90e1224e375c6dc8485059e01640538713104e1c0438b88170f3e44ac031871510521d6c16c912d225f478c67c512d859e004c3098270a257375c6dc848500b235242c38cc707d136f60e58d5f00f208a46a48dbd2471449e35a90e1081636e26dec07905ae1e020e5c0d5039536ae2c38b3c99e70b5c91241cb8e3a370c0e586159b3a33cc6a48615047d33ce91c809b0d6e0b6c679836a83971c746eb848300da01640d982d5014e1c5441487330eb61e9c6d592150396357a6d5c71d1bae120c03681b300b20b54053871510521d6c6a48dab1abe179c19381fd04e136ae6a4871d1bae120c03681b300b20b54053923900ee1c5441486ed0e26209c385806d00b21adc16b922504fa0a0463f828303ea00e4219cd0500fe10cc0a6c14d002936166cb836b070236124f0c9e108a1368e69c8d9584ae35926c6c6130c2e462c0a789b09aef36446d14d17a2423542686c6371aa90936031824c9a0b00e40414cfd81620c22675c6371add1c766758cfd0e3933ae6758cfd85ba0b9c6b882571a9133ae675862a99df11ec02c83a719dd33e602c8cef88160fa2675cdc319d633bc6ce4cf387023632677c09b228133ae2478db908160e9c05b847b01aa01b402c81b30f02357c16680a70e2e205c3cf83e919b315f431347818d6e08a43c04c7181a603246384cb79aaa32c612b8d2c994b095c6b54ca19ade327612b8d4499130dbc6cc4c87800a019a603c05903ea004c0fe83e9247a35124f0c02701892376174836e8f030a043c08d488e3b122c31546218d6e01dc171828100661ad424584508c3f0b8c31542ed8d6e357403b822905c60a046a282090297094c68f409b81aa0bb430f80c1017e1ad40a5809b19ba43846e991dc8137052c30f82ed242a45b40d480c1017e016404d8621037206ec0de8ceb19b2029c38a88290e661d6c3d388dd1ba61ad446e90e11abe1c7465b80eb02b20c9c6ce471d998a1c746d148dd997a356c6cb871d81d60c9c0ac46218136052c30f82ed242a45b40d480c1017e016435a86b711ba07240e38ceb22ca1c7460390e113c2321c39988290e2a029c65891d7064e2cd468686211a11321e0aa815701d60c9c65c49e1817e0304176814b190d1c768b288dd0392026c0a586b50d6e327438e89e121c2475c1938b350c4232924f0c47f1b811c7664e9165017e0304176814b11ba072467581c70136278430f921522da06a405680590d6a029c3898715104e20a438087330eb61e9c38e8ca121c232dc0758159064e36646449189198f001c0334cb7997232fc21c91889943365c1938ca0993b459405f80c105da052c46e8c87839233ac90a8c87198d2376176921511ba459405f80c1029633ac6c882cf13c2303e8b18d5691bb459417689e10296336404d861f242a45b40d48059014e23748b18d91193a303c35a90e10c3e0bb490a916d03520164053871510521e9c38988270e02026c65b91891b0d32de06080b900b20e7c00383f507fe019a64ec14b1b09303e17692151aad237638a88290f4e1d6c399916d03521ad446e815702aa00446af83271b2e368c87091891b3123760d480ad01661ad40b88d5f0e3a23746cb8cf521c205cc0ba8d99193a31d42f3804b087e114c04b48dd8d6a1adc1938ca119de2cd238ecd091b4644bc193828302b2003c13546238e3a029a04dc14b0c3e0bb490a916d0352030405f80590d6a026c0dd81bd1b3a33ac6af8cd9014e1c5441487330eb61e9c8b28db921c2375c6e181cb864e179c27c843904de09c421e8c0f0db232da04dc14b05da06a406080bf0d6a072c0e481c7013633ac46e8cf3180e43846e991d7064e32c46868622996333142418cbe980f071c0e4814b0c3e0bb490a916d035233f46038cb099e748546ad8dd3190d33ae67582cd059e365c6e98da299d748546ac8d5b1ba6349246ec09b0396071c0e4814b0c3e0bb490a916d0352030405f80590d6a029c38a88290e661d6c65890e11ba633ac46e8153001e03ac138916f198923760e5809b19d61c4c4138745039206a435a832711ba33d2675c717102e1cac6d54cb1997a356c6cb80eb2421026e04d91651961188e3118d089963052c23f8ca588f632ba643d1bb0906358a04dc1cb03920bb490a8ca50136317e69292328137072c652814f02e2052c4f0861f05da48548b681a9015a02cc02c86b5014e1c5438b8829102e1ccc3ad87a70e56331c65090e118be34249148cff0872179c21e826f08a601f4141809b18c5317e0a78171038e278430f82ed242a45b40d4805902e605d49058c8718be1a746584ca182e233f40b98175194231e434e912d19d6346a663c61f05da48548b681a900b2029c38b88170e56449a652c1710296278417680c1017e18bc6e98cfd02ea31e434e8dbc8397052c30f82ed242a45b40d480590d6e357c66c8cc7039633cc6c882cf014e1c4c4138745194a35dc6824ca58c3e0bb490a916d029633640d480591abe331c0e58cf31b220b3c053871510521d6c35a8171029e))) (q (q (ReplayFast.packedGroup 6 0x36e46a4878107fe1c5c40b8753017a0e7c00983f90afa090a21cc71510521d6c39981b300da32bc68784391a351e0635a90e10e2a20a43d38d0d1a3611e406180b7029a01b43c04d1b8e2a20a43d38733036611e405880b7029a01b46578d0f08760c9c229845508ae055c6d98c8502e2013c04b47818f02370c8c48d5e9a1b1c4c4138701192133d60d98479018602dc03686b70916123c6da8d4105a2029c3898715104e20a438587330eb61e9c676843b000e10e463ccd5b19e609f463c8283010533b616880b1016e01b4229845508ae369c63c8cf3009e356c6958098998f06cc03684391ab6094c9098d1a85db053435a86690cc20f7c17692230b66331c69c8c891aed331e17692230dde11f403680590366331c0534c6ba312115c6968cf318d5331e23e92230e2e205c3cf871510521e9c38988270e021ad46eb8cc700f211441cf861719f1331e205847d07be05340368c9119f2467c30884409923016466342ed85da3672644c5870c262fc2176c40b08fa01b402c81b319121bbc05387130e2a1c5c4138829102e1c04399879f19da0bb40948067000e00ec67c8cab0b0e3242176c0bd029a026c1764ced80da06cc02c80a70e2a20a439980c3016e05340a487812461318e02c8c62991306cc23e806d00b2322405382d11a91322624580c308fa1c5438b8829102e1ccc3cf81cb19b233e2176c1270366030c05b806d0d6e00bc07280ed050205640aa832719d9072e0d9814d00da00441d38159064e0bb20a6c0d503961ad404d814d0a61318e033800707cd303e35b81ab06de33d259ec0df19d5161635a815180f211420a6c585039612342488d77029a0544137c6371ad5054604d80c30d6e16140e5848d1b0a05362c281cb092235dc137814d047e18dc6b2414d8396124413785851aee05341678489091a11e403680590cd219842d98ca10866029c0a88617231510ce38b88170f3e303c677426f8b0a072c244826f1b32458c6c3426f886616140e584911aee053416780b1018601b435b85e704de185c59e426f8afa33bc3ce830510520a0c3ad826e8867072c24480c30b0a026c35b8c8908f201b42c281cb092235dc0a682cf00b205440538717102e1e7c30b8cee829b072c2488585029a10cc90a823f1ab110ce0e58491029a16146bb8489091a11e433486610b66343421981512316303e2c386371a6110ce2198b2b85920b4c698414d8b0a053490a8c0f1ab105362c281cb092235dc244848d08f201b402c86690cc216cc6ab8c0d165605346798d591a5a4534169916f237e1bda0a6c58518ea05348a681ab18c52cae35f86bd00f6115c23986b7165a18745954d578b0a072c23c80c300da026c35b8151029e42c46e9814d19e635641b583811aad05362c281cb092235dc244847918da053463550b18b0a072c2488d77091211e46ae8d45029b0b4c0a64dd38072115c040870d10521ecc1ae458581aa161268fc5e7156d33ae03182d90189080e399875b0f4e080a2c2c6b50396026c8a8858498cf10542534c0b80f21ad422883ab004e113435e82d9018a037c85845858396026c35a858508f214c2603c2e71ba530161b98b268b0b319c16681b3039601b404d80590d6a029c38a88290e661d6c3d38585180a080c8e64c058b0a072c04d86b50db214c247ec2d90c550d7e12b825b06bd1b6624684911b8116160e5809b0d6a14c463382cd00da06cc02c80a70e2a20a4399875b0f4e347c101858500c61c5c40b879f064e030c2058c0704d60a0c67584f981620816061830484070c9c16681b300da1adc27c84390bce10f413888fd04de114c303800f03f2081410182830db2054c0b8807d21263014605804d0139161668f860f07be319c166806d03660164053871510521e9c3ad8733064e19a433085b30b0a30368cf918a8b0b183c33083df0cd216cc19382cd036601b435b84f90872179c21e8271167a09bc30381fd040a080c2c28c0d2125347e0e591211a3e371c8ebc49123530b9c3154d1f8396026c35a8d1f23ad44868d49121194146a60e591a905b2475c8e88dc6a3af018c63382cd00da06cc02c80a70e2e205c3cf871510521d6c38988270f620c9c0e5809b0d6a1adc677835d0afa114c21a845723c223f41378531050602c42488099190946a60e591211b8e457e2489222a243319c166806d03660164053871510521d6c38988270f620c9c0e5809b0d6a0d7421a82710a6207f42488d5086bb1ad4205835d094d319e0e58c670d6a026c8a84c678396026c6de915f22420b540d981cb00da026c02c86b5014e1c5c40b879f18ce48546ae91a9194b48546528d0ca2ff026c8bf4ca585b2018c8f18cee98cf448416a81b3039647040a68c67194947368888db4994b072c652809b0d6a44446a04ca581361ad48888ca498cf0b540d98433994201b404d86b5086634c46338d1f818614c2633c0770d6e0a0410491cc886701640538717102e1e7c8b7414d80ee01b402c80a70396026c35b82d7242633cc13e8281050607d40a691911b6a1c5441486ed0e26209c385806d00b2346c63c803d086505360368059014e1c5441486ed0e26209c3858c67007a094c6a28c6b074e0532633c71510521bb438988270e1601b402c8d1f18ce0e9c01c814d829a01fa8e0c2d500da06cc02c80a70e2e205c3cf809b0d6a) (ReplayFast.packedGroup 6 0x1adc3cf816f005e0a0446e82cd05a234b246ec0d505ba09ba3cfc013092210cc23c80d505ba3334168826e8eab335c03a914902de008c0778755092236723c0c075229205bc01180ef0eab1d54062475b82de00bc898475581be03840d347338f361c0221cc01301361ad435b8cd71ab201d421c47278026026c35a86b719ba10e46ad46f78026026c35a86b719be357421cd17d02dd10ce0da8cc1221e3382137ccd904d7016403886f719dd004e06a8012845348dc393414da3563542009c01308fa11fc23d87811b7a32ba0a5c6b522a9004e21c814d1b2218dc0a58013087205346c8826f013646446b8414d829a18dc21c826b242a317c0368059029a2cac0d980a70e2a20a43ad8733029208a2135c14d087210ca114cd63245a09aa0a6c0130872053447e822922fe35c2114c01300ee08a4698826701861d5221cc09b0d6e23740a58439235212442478db88873052c21c809b0d6a2ccc3cf814b08722ccc0098c0b039634e2605c06d00b2052c21c82c7014e1c54414875b0e66302c193826a9817052c21c8b330c560b8c6584b33891e1e9e12b8d408873004c6b5848f180e34c40e5c35f0c49052e009814d0d6a19a433083df0396052c11f8d910b6618dc6448d308297052c04d86b50f3e072c3d39215029a004c21c47a78026072c0a5809b0d6a14c46b884338c6e31e20e5c14b2396052c8d4809b0d6a1e7c205801300da01640e5924b014e1c5441487330eb610cc135832704ae34e2219c06d00b2004c92580a70e2a20a43998713104e1c04133814d242e321a0e5c0130866072c89582c51a71072e219814b00da01640538cb10c420b8c69e81ca8867004c6b28d550c420b8c3d3414b802605342199215029608fc47e8b3303662caa599c14d002610cc90a814b047e10e647e8c5f00da0164053871510521ccc3ad843904d60c9c595c6371aed09ae0a6806d02b2003c17a826a91fb1ad435b9217194a35ea21ccd550c6e358a0a5c0c301361adc2488c0f0186026c35b836f0916030c009806d00b210e42458433242a030c009806d00b235646aa82c7029510ce00988fd086606cc6bb863718163592219c0c301361adc1b7801311fa2cac635826700da016405383df0cc219a42d9814d1666095c6a48d391aa21224193843318192cce1ef86610cd216cc35a86b71a62485c6bd858716652cae3778b2b1b2131ae00980c311fa31d46354c7984ae354263ac6371a2d31ae3aa8d3091fb030c04d86b7092223f4607c36f198d23f6061809b0d6e0dbc47e4c0b8136030c8a048fd8916030c0098da30f4f004c03680592256052a21cd24b029731ac05340138136004c0a584790d6a11f423f847b0f0232bc2968c07181636d20a5c01305b2026c35a8439029606cc607914d0f3f14c4663414b8296004c04d82d92281052e21c801301361e7c8d4814b1b3a46446cb414ba42a053404d86b50a621ad435b8db91abe375c870814a8f3f10e40099215029a01b404d80590d6a23f462f80a70e2a20a43d38c751ab235dc6ce879f0a5a302c6cc4c758e2a20a43d38013242a026c35a8531029a01b46eb8d5f224e1e7c6e148fd91fa004a21cc01305b2026c35b836f08711e7e1d3918888731e7c21c81b3198e12346cb44398f3e10e46cb848d1b3910e6009921518f2317c0368059014e1e7c0a686b50d6e10e463a8327194b184c59a4c759abe12346ad479f8026026c3cf81b3036233a465c479f8026485463c8c5f029a01b402c80a70e2a20a43d3879f1b3a35dc2448d99074e31d23cfc013242a31e462f806d00b2029c38b88170f3e1c54414873305b2018c0a68ca5064e0564008912e994b48546af84890e2e205c3cf92151a1e32946ae4ce980c644c4017812698f312442478cc718f236e2663c1b31b3931e6245849100264854036805918f2029c6ce8c7f859a357a63cc01305b231ae66c81cb8e2e205c3cf871510521ccc6778cf903963662009c013089b026c8b0414b864e491c59a40138026052c23c917e8297052c69c801301361ad4298814d00da123424884891b2e35dc6cc8587074e33bc63a879d087f20a43d3414b829611e423e847f08f6488c657414b8026026c35a814b0a610d7603b82d701890bb603c844c829706cc009814d00da0164246849109121bbc05387130e2a209c41487b10f4e052c6a08d451aa20e9c635835c829701b40d98059014e1c5441487a70eb61c4c413870b0912123406180b7029a1adc0a5840b0db236d4676843f0876179c0038c78829701b40d98059014e1c5441487a70eb61ccc248848d091205340a58db519da331c21d414b80da06cc02c80a70e2a20a43998713104e1c040a68d1b00da06cc02c80a70e2e205c3cf8d0f2382161c9098cef0295004e1768781002636723c0c6b508f633a2009c01305da488c3778db90d6a438403681b300b2029c38a88290f4e053467a8d0d0f0231fc6eb4d0d87fe01941cf83f499eb1c5441487330e26209c38081b3029a01b402c8d0d19ea346e1938c87990e056267ac6b521c21e0638a88290f4e053403687808027004c6ce4c75a31210ec6ac845719e631d2009c47905da053403680590d6a06cc67a86ef014e1c5441487a71b72438421c80130f0231fe8c48dc28f03370c6af843b19e6115c63f401385da01640a68cf508f201b40d986ef014e)) (q (ReplayFast.packedGroup 6 0x9f41418cf324264604896801308a2312236cc02f004a049a228c013185a30a460982d10086115c067844da442020a219c44d19ae457c219444da2be331a21cc32700261adc68f8c58829709bc0a591ad002619a433086b7185a30f46248c59064e179c62891910b6636ac622414b8296488a1fac01301b23092137c0131861072e16e83088297124404dcc510027052c009809b22d5004e009807901361ad435b826f02de00c422880c307e9004e0a5809b0d6e4574009816b0396052c1fa82e105d21bdc6c88cb70bce32721fac6b701360dbc0a5426f8db2072e226814a829b0b6c1b7414b8026026c35a86b70296335c03a816f00621e04009814b19ae1ad435b8075013605bc011802f02d6053469c92151ab2179c83d8d76829b10e46ca814b8872004c04d86b50396053490a878306be09bc21883f5195e18dc0a543f58d6a01e404d86b707ea05bc605803101de114423c84891ae218dc02c8d6311fa32aa1fac01319ca18dc668435f891646a2137d1510865053621c86b503964384218814d0f4e052a0a6c439039609bc35a807901361adc36c816f00620534228426f8026026c24585850062445439641cb802605ac0e5826f242a1c9c88788dd039609bc90a87270d6a1adc03a809b02de03bc018802f0872302c692835f00b21d546da8ca31aba00ec03783f5014e11e42988dc287eb018c02c8713104e1c041fa4755839609bc90a87270d6a1adc03a809b02de03bc018802f0872302c009816b0dee34941af805900e21d540538479090644a23aac01302d6485403180590e26209c38087550bce356c649803b07eb019c1ff824701860fd23aac713104e1c0403180591956370401d806704c60ffc6ed859d07f109be1af84390026026c35a86d9221e09bc0da8433222232f21afc1cb0872004c0b5835f242a1c9c8878c0b0dee237439386b50d6e01d404d816f01de34941ef8d7f00b21e7c3aa8d5d194623f6037803b19a91d56692805900e2029c38988270e8a1c04009816b0d6a1adc03a809b02de03bc8a481710eaa374c2f38b3306e607423cfc013165605aa37bcd6f1aaa179c6bd435f839610e436c826f029a3032137c43903961bbc36c86b50d6e01d404d816f01ca00bc8878c0b04de14c40e586ef08721b6403a910f18161ad435b809b02de00bc072826f234e10e491c426f8d6e030c14086f6839709bc8d4843904de1e7c0e5807501361ad435b816f004600c41af8d311a820ff42ca82631a990d7e21c826f0f3e072c03a809b0d6a1adc0b780230062095c21c8d6b06be0ff20e5c013039633323cfc26f235209bc3cf8c0d0872302c31582e311fa3282606c01301361ad429884329817026c06880d322ce31c247ec3a7090201c4895809b00b2029c38a88290dda32dc8d386b50d6e01d404d816f01de039402c81fd002a00ec12b8c968f3f09bc8d484390db3004c396426f8872026c35a86b7016e02f4061848f0db205bc017826f1ad6095c1238d4084df10e435b80c3016e1ad404d86d902de00bc140878301de004c2488433017a09bc124857d11f91e0e92587831aa91d5606a8059192600ec917426f8872328423c84392256004c248843301aa030c13746d98026124421980d5091e11e40618cd119be3374163826e8873004c0b5809b0d6a1adc3aa86d919ae35dc03a816f006210e42f387819b3211442448d9c88731b6421c82d71ab11b6636c809b0d6a14c436c801301361ad43c0807908a200c488a8ce08f031d5436c801302d6026c3cf878105ae2cae9248d5e8f031b0435f86b50d6e1e02393c01323591c4603781228db302f405b87550026026c35a86b70e221b642198727242a34943ad8b2a8e4f004c38886d908661d543778c0a8db3030c05b801302d6026c36c919109121c9c2f38db49817035423c80c3016e026c02c86b50d6e2cac887816f005e039414086f7086243848dd8cbd00de45e237bc479002605ac02c86f700de029c38b88170e56302c2f3811b197d302e02c8c0a8def11e406180b700b21bdc03880a722ea46d2595c0d508f2030c05b801302d6016435a86b719ba339487091d319be484c679827d00e2332c6308283014e00f422b918d010523f620580d508f2030c05b805904d61bdc651806f0076322a388c7550e22053405e86b50d6e02dc04d875a829b1adc06180b70d6a026c0b7802f05020394887801302d62cac244814d11bb06d46628cbf0bce32d20a6cd2501aa11e4009816b00b223f446e806f014e1c5c40b872b029a01642c38c0b8236331247ec0d508f2030c05b805904d6371c6a286f711fa32fa595d10f0d6e030c05b86b5013605bc017828101ca03545954b339a1245646424b2b802610cc69280591bae357c6a48cc111fb01bc0fe917091bb358c2c38d2c8e23004c0b58ce50e22485446e4711802633940b58ccd0e2223768e9848919c11c4600987108f3f004c67047558026026c36086bf0d6a1adc16e875505ba18ac3cf8013092210cc2478479016e035416e809b00b21ad435b872719ba01bc166910f02de029c65e80e522e51e7e248848b1b861e7c90a8013092210cc23c80bd016e035416e809b0d6a1adc46e816f005e09242be8c7f04d523763cf921500261244219847901aa0b7466782cd04dd1e7e248848b1b86004c248843308f202dc16e809b0d6a) (q (ReplayFast.packedGroup 6 0x1ad485f47f98d0242b2033c05900cd15a633d856882a701b40a9408380d6020a042c06b010909b6037826c82ab01b40aa415980da05621f5c05f07d50fa602f83e880ff01ac03f443d80e210f21f3c05f07cd0fb602f83ec82af01b40ab424380ba090a08ec05b0239047e02d811e8243016c090411b80b6046a21dc071087502060358080863b19fc18e431b8cfe0c6a18fc67f063d12fe33e84be898719f426144c18cfa130225ec67d09790c6633f831884e301bc138444180e2110234dc6790d351a7e33c869e897719f425d456b8cf615aa2b2c67b0ac9159e33d85668feb207c3fa47c7903e1f1a3f5c81f0fd51f8e41788148ec720bc3b1473b905e1cea391c8170e451e964138d128dd7209c3754791904e1e923c7c7910f1d1dfe3c8877e8ee71e443b947678f221d9a3a1c7910e851f863f187e08fab1f8c3ea47c98fc61f223e0c7e30f811ebe3f187ae8e831f8c3a047f7901a1ffa3f8c80d0fed1eb640687ac8fdb20343f646f390761bca3ecc83b0ff11ede41d87f08f0b1e143db47998f0a1e622abc7d90aad1f2e40287ca8e9720143a546ed90521bb23cac8290f291ae641b86b8905b20d435c4815905a1ae2407c8330d711f9641886b88cab205432a46f3901e19522abc7e50aad005637980148de31bc400a46ed8dda0052375c6eb002930b6075805b22b51c660d587189853018c8984c258cfe4762610c07721d9307603b90ee8d671a043594c178d0242d2609c681216d112603c8448813b01cc04e409980e602622bac6830ae9112e03c844a889f01e4227424b80c6092a124c06304910a0603b828084f301dc13c427b80ee09ea13fc07704fd0d0635b83408d571a04355450f8d6a143a288c6b50a21144e35a85128a1b1ad428643f780ca0fda093c061024d025e0398096812b01cc04a45738d0615ca2bdc6830af515de34185768af31a0c2bc46ad8d021ab2358c6810d611abe34086ae86871adc1a1433f8d6e0cfa0b4c07502d1059e03a816682db01d40b645158d6a14521fcc06507f10fee03283fa981f004c8d74c0787624302127c063049d30160098c4c8f07004c6224765802631023adc01318591cc60098c248e57004c60e471d8026315238cc06d01d205cc0a947178ede067e4068764833b067c36a819c8e2b183415b47138c1a11b21fec06507f91c3629e8229837a14ba0b5c22902d510de0539163181908a635a8d8d0c2e2fc20b7c8270e61052e89b8242814f05bc0a58013014e312461e8071036e45240c1817122b2443c0098c35183a46cc6098c17058e016c0da8041045201fc38688290e2a1c72114c01305060a1c8ea8c30814f004c61e8013189205bc11492150f06029c0a5424780c600bc12340a7a21e004c61a91a3183a30940da8373180a004c8878c1d00b601c435a914902e207443a588050e32029c23c853118a108a60098c3d002631240a586bb0d8205bc1cd8229029205ac21b80712256443c603807500261ad435b8c352346307461281b506e6029c3898717104e205c3a2872b0dee305c077816d02e2074237bc0e7023505be37b8063029601d435a86b702de06dc3ad416f8dee052c0b78d990292018c90a8d5902d644c42f3802f1aee445406091a896570af447ec0df061105be0a5814902d61bdc90a814b00263124618816f0bce31623a9c03107b505be0098c25035e01c416c921500c601d435a86b711fa1e7c595857d0c5e0924060802f02dd1bde0a58753002630f40db9159029205ac37b8c0d802630e237bc38f0452004c35f86bd189210d423986f68ea711443a9814a8def1bdc55e4c0b84564232603c05b00ba32ca3a9c14902d601d400986b7185a312461282d1035e1d4c62c85e718620b5c140802f222a30160e18c508ea701c402e80130d6e0b741fa847b014e1c5c40b8753180a090c0fa81fd050230c2602c2dd19b1080e0319122829710cc101814b180a2372593c207164d301600991d718a12c9e17391688407080c0a580e105b22c9c1844b3580660f6a593c013071e30e23cfc2d90b2e189a101c013187a1aec36082030736052c90a86b70f3e35bc67f8d5d06e60c9c5938dc323ae184c6e3479f8d761b04101839b0f3e052a599c207047523e605680b10a611e7e90a8013186a026c8eb879e8407004c61e801318922ccc0a5921522da06cc90a8c5f00261ad435b8c591862120c2f38327166a23e410188290e2a0fd40534b338136052c16c91d09657004c61883f5188a3154166847b00be0e9c204918491fb123c60346ef80ee42420a5c14b0dde237237bc3590ded237613e87a78c6e1e023cfc0130d6e31646188c250bce0c9c60246efa2ca1bba3c0c01318691d56298809a8e5b1c64053471d88f64692377c6b50e3a026a0a5c14b0867004c610414b802630f40098c490e5a1bbc0a586c10d7e026c0de8433242633cc0d1806d00261ad46168c59184a30a4609805d0906010c0ba80cb132a463c21a898c886710cc396d16502951c9e277854a8def1ad435b8ab7155e10d45544451802630f221cc613164110ce0098439186109f60098c588297004c6108013187a01b421986b7029601dc16b827d050633cc90981b3002631240098c59090630b402e84508867052c37b849119c2052c37b848f092210cc6ce46f785ae18aa219c06d0866052c03b82d70d6e) (ReplayFast.packedGroup 6 0x48e491e91d710b2234446092431196145c28988c509521994337868b09b248cc41587e30f9241f440d84cf0db61a641ef857f0c1e16d42d488daa48723048eb8679029e4906256921790561f3427e4f6b80ee01d490b8f6aa47f07c40a0523da41e234232ac6550f8212ea91dc52108e548e6460887b09c619e48eb92378fc6206c6da52338cf2475c4165231864223a4471922f8bea48b63439212a4531fb43b7520f869e01cc03a920ea44f04040d250cfa19e1ae2912c68911b5488e3b68c24a443206c8858c24a43315442b3521784d2238a909c679181248462e7869aa41f147c0f681a2a41b17242b3520b897a0c6c904c7730f85478e00c802b046916362c68674a3c3352415e480b9016203a8eec80f0fda15928ecc7f70bd93d8615d80b501520c2278ac019005608ea2abcd950bd900562ab80149dbb01cc03a8f611dba05e478a51d78bf6238a8e9c30f2185205e01c8067241a205a8e8c1e50731473e05a80a90609473637d880e9b7336e43f251c1a17612ea8dfc6490c9e133a8ddc67f22161f8c147831ea23317ec30e9118a373085410b8674a36b01bc161871a9a2f0ea468b51b383820cec0b351af8d1a1b728d6c0e1235706ec06251a981c2469e0de80c4a34b105481c51a3891e0fea8cfc2d706093fde7fb82d7202546461bb87890f16442c40e9078a31f17f4894518d895a13f28c5d16d018a01d486e518985ee427a8bfc6410df62082399c73307cd45f68f584fca2f700e48bac457010145ce2d2824882a706c40758152a2e312b484c516f8fc220b264ec049193945b603b82e10189459e20b84b922ce019a8b5c0e701d63aea8b3c7210219458e07d9112a2c30ea4027846b0132182c1ed515381ce05dc0d8815322a604728aec5710475456e02a8034813b15e4304860b013945660df80f5024d434624390d0824306b48bd8120a2ab070419d8db2a2a317b48a6c35504ce0cfa8a5c7d510861f4c3fb86130bd6452632486da8617037c04c4303861602bc1815137a1e61e2a898c5210126069a897c5cf0b922a7a896c6170b821902895c4f10d6535c61aa8d70a253153c2b347e78956135425e47b78f6e1f9a890c4ab2241449e8ed91238a6e1f84421512189aa476c25e87bd107d444637286d6a1df184c36e50ed8bfa20aa871c7f72031437e170836ca1af19f440750d187620fda867c74302fd0f7633f880e87ab0f5400f83dca19b013c23290c187560f5a85fc6ab0cc615d285dc7c1105942de25587bb097540662fa9018a16b0d6419650b380d601bc6ce50b18bfe1f92856c163034917be2fd882b0fb217ba854c80f0fee17c2848c66f0aea15cc02a83ad07ad41ee3bc90f323c9370626c8dc10979406630985ee9bb70d541a04dd78a36374e0b1850e9b8f157401a4dc38c661b6a6e0c7c11047208c87f4dbd8fa236e63de84bc9b6b1a1c87f4db385c20daa6d5c55d0ab600d26d3c4e309760eec23b4da380d601bc17a829283d70d2436b41dd83d607740624d9d85ee0a4a6ccc10702fd365e26c8d7a9b2b1fdc407432f90560c3c3ba832e9b1b302434c4d87861e0cba6c2c20904f535ae038806f1ad535fe24886289af7302487f4d7780da01ac0e7817c9adf35bc3e84d71839a0e626b7c81d21fd35ae2a885f09acb12b42804d6385c20cec8e74d5b80e603740624d59803608d20f4c52103d20d3c06280730345355e28c85129aab0ea420f90d499970744665807e9aa3013c04b4d4d80a208ea6a4c6830475351628f81a69a8300fc20283e90e671ccc0334d3d9a7a406420b90109a7b101420690129a73145c28e81690036025a2a4c60d08e9150e2a486c70a8534c616d83049a5b01fc66581d29a5706d408d4d2581de06dc0c181669a3f033c022845b0105168e05683048b3f13dc29443b5806203c407983fd0767167c2d18674872b0ed41d98674871b31441eb437f872a0e3436b430786fe0c1a68dc4ad09f533e60708cf89a2f10841fb4d1380c207140624d0f8ae2178a630c05118c220521c4c3890dad343601c841508b6019c684d20d0101341616e830499ff0e1c16d919499f30e1c1844cf588fe1e92679c1c906c933b61c08ce985b60c22670c363018933060e48cc099b314d42534cd787420f9a66ac0ed024d33460e98081199746743a34cc789223282662c48d07f9330617490ba997f12341fd4cbd891a4352194c30f065132e622d8080996f00cc11d4cb588424352659c59507f932c62b88c74995f44f412146f1a1a61bc2159c2b305621b5a655c775105532961d490d499471e948a54ca185d218b264ec4b90219325e8728234992707242944c8b87520ff2644c0250469321e2be83fc990b083411e4c7f87420fa215cc48f01890ad615c86d3056931e62fe87e298eb0ea421083d898e31ec42534c6b809a037415881950129319e2b883d898c300bc08a4c5f87520f6262cc6b90f1e0dda62ac51d03e531461d783ad0ce9313602682b308d60262624c2e906d9311637f86da988312b41de84ba987b007c859444d80d6113261cc065219d09ae240826a986b0ec48684c3180de482241dc0d518cd20de02f91b8906b03a490c483380d6483a418c5b521bd20be35b90e29053038485446f7835a1bda413c1ad244d207e23e8cf8902f01ac682481580a208d2406c41b21ad201603090cc8fff))))) (q (q (q (ReplayFast.packedGroup 6 0x101c703414b80c637f40308df707fe015c0d68e03129611f406c8c671bf607dc9378e0d0b0e0b4c423814aa4df02f405d862aa4d715642ba51bfa4fe398a883c5e30bc215642bc4fe7817602ac2f1860b06093f1e2b88d4c8b63442c18f45ad8b62198c2d64c67804e005c6334f638ae249aa773c03901021c3c8bb811a9dc33b847b181771dcd3b860bc81731dc13dae34386da9e7b0ab4180412185a20482799c60d012611da71fc3ff09d213d2713c3a7087537ae0d886149bc302e401181692136444a48dd10b0631245648a8de302ee38a248ac17902e63782424c22f0c0a15aa2b2c06b00e221246f584651d0d13a6274856512361aa448a80bb015601940318e271fa20c249374e2787fe02ec0558063004e005c20584011caa3a0c1ec8571061249e24abd06d1d09252e0328e0b08123812490c06500c2389c2048e1e923f019471f84091c75246e48a928b1f8d245e0e6813c922b246c274456586421b9427485650d5a1a4c9458fc7122a245c943491b89e622da48bc0631fce3f5a48ac4f31241217601f8067078e1e543814565929615923e2c4ab220d1596013801709d2217427983d9020216d42698915123624f44ab83c10bfa251c25584bf0f7e1ee43f687c50aca46fc2058e82922b13cc08084a3122a247c33e85fd1ed6245a42ec4e909e6217401380171e66380c1ec85d3094601944a3895907c63cb2799c85d09d2134c030891b122a04f448b81cd0fbd2176274885d09e60194013801712960f6483688b690bb13a427980611e66245409e81e510b93cce01380171e663cf47414f3380ca10047424e0380ca380c20584151e65380e0328e050802380a836c40b082a40d27f3c58320993f1e0328fc720da10747534fc78816102475b4f538c161b5a79ec94b07b113a694584e89e7712ac25d44e989d2018c00b80251d623fac129825b1f7641bc4a5823a89d3019403084e906424a2c7a944e980ca005c01284e9085a176411d888911a64a3c11580ab01760c2403280611e7913a627480bb0156019400b80251e7608ec45b84070836392c12883091ced3cfe17c837a9e7701944a5880d116d252e948890789462332274c06500c613a47e3890725163f9a483c065251a10b42ec89071146135444e4907802e009411d80ab01760c240318061120e3cfc7c684c91295241e031806104ba241c2648f3a9a830e846a04fc780c64a2c73044e98d2e02ec055806500c6018400b8025252a10b42ec823b06123e442748e151ca6132448344e99f2211f4949806300c203547e38f3b099213a43e58c629f8f018c030825d007a3cfc03384c90e0e1f2c2744f9180ca018c72d8f9104ba3f1a94ac9152527019403184070836396a946d28d1236135c4a3528d89aa138448b494b8456252a79ecfa1251a3cf2948c5d9116d4a3e17c88b0a0831e541e24e2580ca01847588e2509923a9a483c2f9120d3d4e8208f53251b1324461528b817a02e4297513d848644f408e52898c5616c242ec85d020e224a943c06520814a1630b86daa5070dd4940c78f108949fe1288e7ea2630d44898527d8a420f5a93dc0bb01560c22795c51b0dad37fe7958dff04b63c6a93cce4504a239c293bc25704a63e6a93ac06500c649ce2ac85aea4e3019474282531f5149be0328e8524db095c7fe526b802e009411d51e18d9e4782631c7070f42102c631526986920d02933c51b034d49961d0840307cd498e3cb87a8a4c3123c1fb525f88ca49761d584488427084c8b4525b812a026484dc34b213549660d880eb0239495e06e818501290ee61dc8674a4ab142429552538596090a928c05307b5493e07c812685f701c42f381fd05ea09b48c982fb243507760ee9242a49b1fdc3e9524b80c207c409f52498d6e0d1c36b50d98dce4362923c651063949162a88564a417192c326920aa487147c2a3523d8b8a48f43f685670c92194434d910d063948f63b78821063a193434d5233837645b2912c5f512d2193c325914b8bd6430689c86da9feb3644174862692d317d48a584fa92471b4c36881a30342012c04c48cb8ab2232a471c5750ae60154860488d8c22154c2f543d186a2183404982ba87970f2c1e880348ea7006c3a948599246236c47188d510b2463c115888c90b3248c7fa88e311aa17f446d89690dca1fa44038859069a48c405a80b306de488e1cb82eb0c81238e42c88db12d20d3403980770c16238c15d888d0bea0bac33f880aa08f19fc9114ff5924622bc42c834d00e601dc7fa85db0c160af410d9046a3af3ef47e985e71fb5411e47492250d36206c8858c2511193fd64919231016e02d403c807723ae3fd4823862912ce179c82851d7924602d491880b70c5225a482848098fd620224b4c61111c5248e2e791d70b6a48c42e885c112d2248c2798c12a3af475c34985cf11d1475e2e792310b6a3b74474516f8cfe2342779c6931dbb1b9435648d18fca43cc18c485990b222ba465c5d50ae523161458ef2918302d443dc02b22d1145605b80b300f201d4332852f0a292166918887b1196234446088c523ae19f441687c100e601d426a84ab2176073425e8101033a21640b98edca17745bc29b4f6ba1761f9a465d23311d248c4465920f10b2053c7b5887a91971b94918807900ea232c28b85130cca48e627886aea46701e403a867910f6) (ReplayFast.packedGroup 6 0x1b3c0328783055a054c7d04615817602ac79e44959e6e019478f8f90855b005c6444153817602ac1c48300810b01940a58e8502a6021475282ad1c761254299806500c2387c0d680e7023a45dc3a48c430f0602e4055801701b2074c706817102f205cc6f78e2b012e025469c860d25421b5a24ac06500c2387c0a58e8502a60ab471d81ad01ce04748bb874901b2128c0e9817102f237bc06c806500c2387c0d680e7023a434c0318e5b0156015c00b809505061254736829d0946125c73b884d058a1cb224ac0d900ca018470f81ad01ce04748bb87490e52464c0318e5b0172008c03782cb03fa048c9028495064a074c0b381731c550cce0bc8332871702ac00b82a101290cce0658080855b0194042813b1d49021603283ff017202ac0138017126e138425c84e51d2e0f5c39182ad010a14740f9832112bd0ab603084d3020204fa042c94b00ca310c3c180850dae0e4c85786e3129d021603280611c3e039c0318e5b017a02ec05c802307160ccc08e87290e5e464c37a80851c56059c0c38325066a3a4473682d103fa09c4121861d0afa18bc755408580ca018470f80e7023a1ca48ce8027002e0f5c22980631cb602ac03680851bde433404a8ea3054a0ab423d8e771cce036c30a40858082454c0bb8085064a0a0c1a9472387fe24dc013801700ca12e474b83d709c2018470f80e70a421c8c63580651bde040471d81a701963832635c1e725191c8e1ff8027002e0f5c290894b00c6019472d80611c3e310c3c190cd01263a8c038847b072239dc16280db024606b40d88e3b24ae38aa0a9c14b00ca018470f80e71d0a310c3c1810107fe02e405580270046005c94d929f1d4a135c2088ea71d2e3924952854b25461b4c0a98e911a561ca485e872318d638ac93781670a120d2492d92a79e6a0f5a635c06500c2387c07380631cb634ac39490bd0e46464c16880ab002e4a9c6f78c6b012a0a9472582831cda07dc61852a7808205dc086472380ca018470f80e702e2065408680411bdd054e1c58065017602e40c38e2b06ca1b4c03280611c3e039c62187830156005c192834924b637bc020817702a604343918734830f02e40118186866701940308e1f0172008c0da81b11d2238ac0c3c1870666059a951ce4900ca310c3c192a2a54b018429f813ea547252c36b529f80ca4a6c742813b25464a7c29c8ea6a547019494d92a18a763a9a94fc14b00ca3a1494d85331c7603647068c430f0602ac00b86d7253e05c40bc8def012e183404a529f8296019406c80611c3e06b494d853300ae074c3a491770ded383603280611c3e06b407380bb017238340e987490e8e45dc8ab8d2b1d220df41b2832506661c647154e0d80ca05e46f780b901560194011801702e205cc706809499a305e4668529d802e00941598234a537019494d8e3f1d494a6e26d84df253313a44af4e3980ca38e42008e3aa52f019494b8e9708263aa294bc40908023a7a6f6c4011bd94a562008e749ccf0b14733529380c2100470e4e678596399a041c28b01054a462ac8572a50f018c06c8e32a4ff3b0412b8ec4a4f33f9c1c8d27b07130e441c452718c2e162237ec6fd0d3d49be05c802322260d2c0b44fc78ee60c7a7a4cf491d0a105c81a4f49881a100c7414f178d1643fa726c2571e9138de12b90009bf339ec12c8eb29b4b019471b840b1c9912fe2058407097d159620a8da4897f01944188eb282971594205814a85371814117831f245215aa0a5c14b097e0a6c2b28df9083601941ff903f082a3c5c82e4fb984ae3f8279bc2eb04ae3e4278fc2531f4137e620580651bf2393620d903e9bf31b8c37383228acb0a6c25f814b07fe019401288311c6e37e47528df71d52104474b8fc71c963c5c373927b0ac937e671b806510620ffc05d8063004a101c72f8eb308023a6c7248fc71c9a3c7c2a590a31bf13c7e0318e5f0dce49ec6fc4f179c9204d42a54e49804e005c28e83d69c6f019474284071d1138367158e058692059a6fcc2511cf515961288e76860f009c00b868307b10a6e6fc814b053604e4745429b829612fc6fc8e050812128c1ff80bb0156018c29e85390a76100409c8c0d1caa30dc7418e3712961b5c2b282cb05a20b147348e811ce20a6c183456588023a0c1ff8027002e0f5c229856500c639547468c671c8a03640308e1b035a11f405d80ab00ae1e943a281d706e209441848e708adf11f402b8e0d1cd601bc16587a50e16178c05e80ab004e005c304860b0ade02642258e491bda3a6414484570105383605d802504f6182c2f14e07817602ac1824e059bf2052c03281391d0937e60a58065027241b41ff806500c6102c6fc494b804e005c1ec860907ad12fe71f894b094613a44af893d09ca381425f84011d3512fe25184e912be24f42728e0500c2388c4a58065077620c434f881b0f7612fc26589469c0b102c4a5c4a309d2257c032894b127a139471f8e039d4a105482e4dfb86a222024a5c4a3029613a44af8065004a24f42728dfb129637da6fdc3ff00ca018c09c8e851bf33f4420e904318ce49c24a5cea50de63f1c129894a9bef019403192931fc9252e20d8fb88de7106c20e906a8297052c0328e05083a3cdc70180631e3e0ffc63382531e2d0806013801707ad052e205814a83ff08040ff86f2829738040a58df90276)) (q (ReplayFast.packedGroup 6 0x1254183812108c615bc038806d1d5e38b429d87230dad15be06c81ad01ce015c1f084bf85f2075a231c14b010a208c0a98201089a03640d6847d092a0ffc18380e700ae118c038917888c70e4473c4121810a052c073818709a60804226847d0812062427883ff0242132c266894b1c920c1c1dd82d1058a0b4c0428409092a118c4a184bf0bea25aa25fc641100e1eec87444638d32206c41088250f761bec3c786410c020dd425d887f21b2240a090c0d9035a14cc02b884b129e04748bb812102461d2416281d70df21a7a226c20107fe009c00b83d707fe080401380bd0b0a0c1c411846108c60e44100846507fe054c0428063089a01ac6f38de9081237d463382511bc91136100846508c2114c0c38153104604ec042814b020202e401184bf1c6a378c23e891f01b611340d88e3d1c52142493781a702d1113602080631c660b1402b844d05163d8c71844bf84021194229818702a6208c09d814b01ce021405c806300ae008c0d684bf1bce37a406c84a3058a0f840e98df302e2245429fc50902d112fe0d6814b0082032c2518cd0894b1b3c36486d30156005c1a4925a892f08d42bc4495817602e48a080a6840302140a98201092a4a541628187104604ec71c80d7252e1aa40d6814b01ce0ffc02b84971bda129420084a303ae0f8403780031cd615bc90f9106894b054c24a808505f24a5224fd2050ebe46d224bc08502a6080424a9295058a061c411813b1c72035c0d6814b01ce015c035817907c2128c0e943e18e921d148bb87a507c2047224ac153030e208c09d808502960ffc71c9297035a1aa47f38e0724f6441c1418371055237b402081790196332a100c063080239620c4ce3f030f02142058085080e052c0808061027e208c042814b07fe100423e8e9b094a062410081b5030e3a4a100c0e700ae45e403580711be23ab42328200831302ec06d849e830f0ffc04284011d36062472481b11c5e061c29f41899046021425f84011d36052c073847d092a125c42380b9015607cc42684a5039a312c0318e5f180a0ffc02b91790362128c2748e2f121a257c0c49279114639ec1289190894b018c72f80bb058a127e8518e7a892f312c60284a5093e033c06d892d1be239ec24b846b0721211e05c80ab092a07cc4268c4b00c6397c602805705a206d44239179094a127c06d892d1cf6125c1c8484d80d601b46f881851c5d12560318e5f00ae0e3c1c18e7b1d260b1406d81b50929211e1ff894a8a7f252c6258c050dae14fc7584823909a054c6d28e8b0a7a241a30ac027002e11a41eb415388160216032808502a641b4042806502a6185420e90428c2b01940a9808500c63f4400b802504a645747d44495908e45e20a9c823010a054c30a88631ec61252431c61500ca018c20e8fe904ae406a411c08502a618540328063027634f441182571fc9208e0328063082e3ee230ac38f24f5125e05c80ab0a4231521c5c1950dad054e042815300ca018c7bd83ff04a6096c7bb8f8918ce10547c242ad8bfa1ae20a9c153010a0ffc0328063082a107424a82ad04ae3f846338fe8855b01948088c672035054e42683ff029602140a98415083a0ab420d838b00ca1e0c0308027002e32ec7ac8f5b1eba1aa493e92788717039c93d837123ed0ab60a9814b0202018409f86151101054e0a5817902e20214032878307fe02ac0318061002e105420d841d02a632ec7a88f431db23d647ad8f5d012e11a435492791c99054e01181710172052c0428415083a0ab40b4817902a601943c183ff0156018c00b84971bee34fc7e88ef11fc23fa43548565012e025493c846b10460e2c24a482380ca018c3c185651a7e1aa493c8d0f056d125e0a580b902e2008c0428415083a0ab40b4841b02f201943c183ff092e3c047838f0d18ee3c2c354856524f231aa2b2c027002e14641eb44978172008c0b48085029604040558061002e025c04a860d092e04f428c80650f060ffc2b283070721159603287830aca0e4224bc4970156005c04b841500ca119412b9010892f218c0328865092e208a432c07104ae405a431c06500460b1416882cb201246cc7f84823835a039c068805722f10ab60b9817100ca1e0c0558063002e336c7708f671ede3dc404b846908d60e4412b8f6c82a702140a580650f060ffc05580170da61b2436786d502a6151c41182ad02e205cc20a88631dc202541588f6f07221252156c08502a61b54364854b0c2a0d3c1a880bb01560ab2431c6d300ca009c00b926f0e4614249538f0690471b5436481530a8e152c3698085029604041ff80b9004e008c00b807b02f218541a5819d2226142479a841507ae05e4068806500c23d6482d80e7035a115c773461589a613c4431886510e612ac34584cf0f92208a0a9c84d02a6052c08080650c2a06747708881894621aa30ac6d50d9e1b24369808500ca1e0c94e8495071218520a9c08500ca018c39181531de22204635c2571df5220603180651de21b5436786d30f0602ec05583890602094c1538eea909b052c08080610279054e0a581790e46054c042803b094606b406880bb015634b44358283069e0ab618082ad0929054e0a5806500c23d4476c84a302a51c8e05c80ab0046005c0c78e050129054e36980bb00ca0184012817910d60d2c1a8827911023d1414382890daa) (q (ReplayFast.packedGroup 6 0x41dc5dc4b6f89ba139c5b74ccb8976100426745659996135c543452d8a5a1592605c4ad1aca43ec25d45cb8b96302a6f2c4ab1bc937de8d28e889beb007c11d4df38cae1b5a6e0c4ab1b81202640481449be31a048884839907243fa6f7c2090af137b626a8359039e449a6f4c5b30b56175c86a4de789da15026f2c1071b831a2c6e04de380aa11da6f0c4e109aa2df26efc3d3046615e26e9c81d23dd369608384ab13493656879831a9ad719e433e8a829a7b185c8d74d39836e0312696c3d308ed34363f1881b23dd340e2c1839099cb13545f34cdf86b2440266ec4e109c62e4a66dd0190bea365266ac4e309aa253a668c2d70611333e2619209063d333633d8c549997138426a8a5e997303bc08a4b7f89c2138c26a8b7e991306dc0f94c77841208ea635c5351a0531562fb8c5498cf12f4631c653063531562a890a8986319f408390ce984317f46004c0998121a7a60cc4e309aa2a2a5c8c4e109c629a24bfc5fd0bea2a724bac6cb23c125ae3469270929b0354631494b8bfa48f24a3c0d103a50ed624783b484d7035413547618bfa1d82041c043010524f63099224925b033c65c492585b646b2281c4af0a0524860678d0c923f0b346184837859e20da419c0391065245633c90809153146c454490d8422092a226c05508990dbe23d836e832b070c0ca4907838614fa199c041066521362908f328fff16dc8c746f780b61bda009c0130ffd1fe637187f88c4301b435a807119be438466e806f199e4854666862119ca19a4330884c82db1ad435b816d0062451c06081510382029a3aac0b90d6a02f43aa486b90d6241c04c427f85da112c01983b71ba609fa483c01d003e09ec061844a9207193c28048a982c61442443c1630a1e19cc86e487380da01bc6c3486b815e02c413d8033089521362c385b311b11ff62468d5482fb05f42f747ad82fe041c4a0417d909a01b43d687fd0cfe1b4436285f300d612844ae88730a9607340f688710d721d0c0be47ad909a1ff433f85f300e201ac443886b101e1eb422f83c31281221e454884d0cfe17cc4439087216522a64268912910301c44a6907712a921fe117829490e721343fe849d09de2492435c60b12c521960f69242909b01c4037884d2031218e2e986ab0b5616a4172848d1aaa080c2bb484d8be619fc6ca47fd8cfe17cc038806f0ffa18244988d9520310a4e84382928ffb1ff433f85f312c63654423c07100de40623fec5f3109a211c30687fd126121362f9806f00d608bc14a87670cfe1ae2423c5f3110e1ff66b585510ffa1fac3b0c22b241917be43188a50be601c403585ef112e21343d688468bdf1d8431b867b00e201bc30688750bde22a2426c8410ec218dc42648638ec2182c17a8874909b227c425c68f0db5211e425845e8ec322a430988470ec221d2425c3c311351d862f9807100d601bc14987610fb24062423c5f30c1622944548d6b0b921fec40386408b7716ec1138605225120c616c824c904700bc00d823a9043081c125480da276019a404ccd5028d1c8e0fe92528df3014408a46f38bea17fc2fe8baa8c4f180450a462581c2150a30ac6170c262e3a2b7c5cf0b822e42296c52d106115ae86e8299105d1596296880d1d6514b620586f2894b17442e78b8c892b17f42b5846390121902226c2990ae208e61048238887719d462883e18ac200d21c8c687223e1b6a1b7c3a308aa10ea19ac36f06da0d1c86e43078b2a4982152c20f1841065624485090a59054e0a9896d045625d20a9c223044e25fa0a5c1c506d9048631280c30c4d0216042893d09ba24da042c4e309b2251a023c047024202142058061080e388a023c0610242208c0428047081604ec7084047810a102c090808507fe009c00b804707ae0f82023c14b024201840ca8ddf02f207340238153020222040fbc521034d065609080611832306c0a984d30e56208c04283ff07c21854204892109461aa493c895f1c321a7c40d863d0fc5011e0908085008e0eec2029292808f208c0a9813b00c20484042840b1c223874090806100c638544118085029611f449084a301b23d8c709804703ee0a9470c82c5060e377c39181951c1e0d440b9886a860f128c0a58179051637ec44042a58daa1b3c36980610e560e420cac2a50156018402b80170e46026404a8e0f08ca06540748e211c220e9c0d5914e854b02ec030802500de01ac0368e171bbe383c152833504f1054e0908153104602141f0892107fe392418380610e56252c6338e13089a0e4470c444d80c2018c1288e1487c3102c949437d830a025a1b5c4ad0975080636d907f21fd061e2fe856a8243061c0a5882307fe009c00b813b02a60804183844d092a048403d836b0da21b1c724856507ae3784290891511010dae2268201024201ec1ff8189804e005c1eb894b08e50486042814b1046061c0a98201089a102424a83ff060e04ec0318121250e39746f38e63094601c430a86a9031249e4729418987fe1854031813b1c660c1c05e80bb017239840c482c71cae14bc29d894b0dae12941be836a831306b407380bb0172018c02b83e103ae0dc41b9836d1cad0486411818702a60804226849507fe0c1c09d81891c92252c090891f18ce0e4471882511c6904861ff8201004e005c0c3818907ae052c0428153089a252c72484730a66) (ReplayFast.packedGroup 6 0x476a1b1cf5b0cfe28545e5822f08c2146c443836304fd11862188dfb17810d8e290893f142a0d2c0b188870886143c5dc82670ce60d041aa91db1ece20f48b6876306c641d45aa407d88c201f41dd867f086226cc50485bd144e26b479e8ba69367118403e83bb079e2d145be89b31bc219fc3f287bd07763db46d284c28b9b139c2e68c08968b19fc5e38a27135a1804786446180fa0eac4d28609079e3ddc2308b4516fb180425189fe968b1a0c304901708ca0f3c33f843113662d143728cdd1c3a38cc60485cd17052d161e78431168a2df470a4b4589462d125bec465077619fc21882f716fa04043f2882b0f7a1f342618d1b09c22e0a5bec34b03ee073433f8b598fc628be3c4837a9367128c5bb446180fa0eac4d2867f08c12696227851b04fe221a230ca270c022f1c1a583bb0862182423084651eee2fa425687e510561ef43e68e3b098101f658b807d0b7b1284575407d962e01f45c786b70a3218242de8627134a18045188f5112ee041c4f981cf143a1f7e26a87de934b189c27186011e6a25da2decb8f00fa2c5c28c86090b7a28bc33f86b70fca1ef44d283471be226cc0838be6934b2c5c5c7807d0a3216f4517867f105a1d04415907d0fca1ef43048b7d1c2e36f43f389a516b2073c0c0807b08ed36f608389b19c2226c25bec9b3020e3d8a517c6090cfe2f4470b882b179e41f4708407d971e28bc176844f141202c42458031003e025408a807d16fa41fa03ecbc7144e26b45d3810700fa3b4a517c4310c12451c3138dbd0c02287c5188d1b1c2e1f547308a2e9b7b189c3008977020e36f28a3c609228e10c42de867f238246b470e51c1a35a2f428dac355213d37ee41587cd1bf546ce10d8559234b16d42bb4b8f971e384e28d888704fe18247bb4b8f971e384c1768a09091641fe87084310cfe20ac83e907f1c3a383c8d2507f97a2383c8404e13a28e0d2c34186b70c12148436b907f0c4e384c37286011461384e3748e170862180450f8e13145d41fe21891b30dca2f4483f8bf2a36710c437491ad9c2e469633f882b20fa1f348408d1b1c222fc2840ce11179d2e3e8a38b8f16fb438433f8a0916f92e3e2de86270c02420450f45bd8cfe182468692370b7a2e3c2718e29179d2df65be9236a28f19fc2188be9144e18048a3443b8d6e00d4188843aa3230a2c18f518f845e45de2e2908d8d0e42325c7c5b50b9a16f42b98559171d451e8a38bdca2a70eac2274a098bfe18045045147895e425a7adc6010bfa28aa5becf5b16f945063458eea929704044a5508da3de423440d8651123544ee025809496fb13742738b7ca27343cc9235127a1ba0d04170827a9b2b19e46ca4d8d8cf2363288fc14922230d541a150eba1d643fa6caceeb0fca19346ca488d8c3a223489c91ae9bdf37bc13d510d8cfe1f8a880d07717753d761758f5ca1f712bc5dd50cf911a44e48084be58d121a2c5f24bd989562f62862c67d0fc542ce0c882bca15f43149224e158cfa385450f509b8cfa38545d150958cfa38545f64def8aba37ba840c4311add3f9e3b98fe6a0ff19f46b78e1c8c07180c1e18f6ca0b713841e084baa02f1adc84d50118c3a1a3436d4ff1895a3db27f4d0f31fcf193418c4dbd943e36f45134fe582920d0a7f0c0dd01293f1e32b865b0b51281e3f290f3140d3ee62728e209f2317dc2fd89c09b8f15ec2ba83d31b8d3e267248bc49f0b48a418f4f7b8d0e3baa665c7c90f821a3c2558cca9eef0d2c28c844302c6221c287866f0ce620bc1a0857905c2119413d81a31ece00949194f718ce220ba7b7c78f24012dee26c84e516f53db633e91c09ecf02240f181a29ec719f45fd87e50f7a2f9e3f38be69ebb07341bd4a958c3a2a527adc6870cfe1f8c40d8eeb23de134c2da8426910f146c1a5888687730edc1dc4f599f8e1ae27a8c3471be13d1626c84e317b5281e117831e937717dc503486b8bf617e44dd427f90d601e413f834b02c6068c06180c121ee07941b64f439e8618143018a089e8728ac3038baa940f17ec2fc8a069e7b01f441687af08bd3cde2718f35820e388245bc047116d3cce2718e21a416388278fc4d9150d3c36083876d905a1db418d87c11e0f194c2604f0189ea3f5277dc21b06313bc60838c6398c61302775c67f1af538fe71f8bf69dcf0ec4243844a9dc315442fb8ed9a18a159a0f5c6b703d53abe34985b29d4f1a3c8cd4ea581820db2751c613072139e601881509cef0d346f84e6d8cf219ec54f4e6785ae0a02731c02f00620a0406181509c5b02fc0608e2c9cc3210c7084d878292361a71ac3cf1099009e0138e349c9b1a0437186d69c9313745db4e3f89aa2f8a71ec1db018938ee6b28e39820205240d24e35817a05426d3c52110361eec6d34e33895a148468d87d10f7a369a718c67f23a538be8f2910d23dd240e48186450c8e17c49268500920720ac85487cd1205085e10b82090ae938b6140803302a138ae53c893d150135be34384e31ade346a6e9cdd3107d2e2627184e5171138a61e788ca9c470eec2b94e21a1fe319e40d910b0f76319a70ece1517e536f668d84ad09c636f2707c5d30ab2383a70cc54f0b6e17f48ee4e178ba64a4270ad0951a35384e68d91eb1c231a34942458b8ffe1904128858a9c1f1a4c2d44e0d8c2e2d92703c617179d3816879831e9bf7)))) (q (q (ReplayFast.packedGroup 6 0x87e7308be706220c4c1e54109804e0424588867f043e12b44e789eb21322bb24f5cce517f5273e10f867f141620b43ea89cf228e2bb24e7cff11762115470e421f8cfe282c41687d517a22e7421a91008213009c0848a09043e2bc42718eeb0d162bf22f0c9eb170a2d6a2e6c2091e79087e5de867f17122f4a084c0270b9a2e045c984e3095a19fc1ff834b141220b43f28ff10f821f54879881d077612f408081030212087c4e7814916de2e6c186869f0bc20c624e7c4e3095a420c87f869f20f246cc5f248bb8ab215da10fc3bb09c60d2c2b189cf043e05245b790790bc21a7a10fc8bb117a138c6b283a3078e1e4c375821f20f12e6e1a5909497272c5c572867f22e12e263458d96970b446430e855322a12e0656f8a0315f210d433f834b09f52da69038bb88b9b1734013916d1481173601385cc8bc3086c8d245cd869617342f08b6914162e045c2849b17492e0633f882d0faa2bb45c084e121c92e068a38b9296d328242718f7a8bc30d2c2e68a050cfe2da45d485e117d642645fd4b698cfe20ac3ec907d105a1f545cd84e517122da449f8b80973719fc41687c115ca2b546208b088b9b19fc5798a0317362dc42e68bc29737280c33f8b9b17a23c345ce4b9b8cfe35ea501ca030c0e17e450a4a03973617ec5015147886a346a84acb6f105e449c2bc801d0da23dda435c86b212a2712872c3bd1fe1426e5358a791c572a0421a8e2a9eef06840d280dd01313dc600e803307ad39865b7882f0ae935ee91b84e716ce2dc47868b76974f1ae43b983190c9a35ea502cba70bf217ec5024ba7974e181c5134def8aba156c83a4d2d86962dbc30485730aea0f348729074979329ec5c8c4a314b9189e2fa862696ff1484304808f1a592dee90e823506220cfa03ec19500f92dbe338855d224d1a561a5834106861a54188909a9153148430486830d6e19d473083132196054423980731fca02e4374c0bb06d917865f584ad1791085e10b8a69228e2a6210bc2171722139c52e421794c6139453d40278696009c0b1821908761484304852f016e02f4221848d09220e146ab83cd079e0f4c332866f0ce612d401a90dd054a085c2d985e0887702cc5074385888611b210cc6091eee22a20f4c07300f211ca0c4c0610285009e6f783cf09ea26b437491e10432009c1c281e8804f0f4c1e783cd0a4218241a5869507260cfc1a18fe50316009c0c441e983ca07a4030814483d3079421d8075016602d405b81e888770f4c1e6860906960e4c7f2843b21b91ba62938def079e124c27a83d3079a26b4290860906961a0c35b85710dd23eec824838507121a54904901f04a23faa34ac0750042423a249cb7b16fe2dbc8e0443ba2b2051210cc6091bde0f341e9834b0a423dc410c839323c226b421d8385067e19c418882350ae910ee290834b24190e4e10b909a84330d2c2908f7123c2149c6f783d3079e0f344d6856d0ae248541c983850342069c904815b0112433421d86670d2a164c2cc833f0926086484d443b8ada10ec2f052159bde0d2c29091e1241b0f3c27a920c8877485483a8023096e10ea90ac02f096e3982904c063054a46b67f2833e8433009410c8277018910ee3418e610876432c0318065017618ac2d94b7ba4122dec8d6520d83ca06848ac8140a137426c83a5209976a2f2426f8b72a3ef43542d651e18dd226b28e9c0750056449a8d6cb8b09ae2f7a71bcfd51c6e3a226f7cdef0c12125c2908a070d2a46bc290860908ee46b4039808f1cc241d28e0cbbb09b62de28d7c02708d946b61a5866f0ce612dc2bc815f105d37be3048def092f00cc00f855b092d37be4d686e909ea1484304846d0c12148423b808f00e626b41a5802702a241d47f280c3018200bc6f78127067e43741c2818b028545b625084a314b5451e26d8a8aa223154c30885eca18f128c53050c3891214ba4b4c43512d1426e05d827a981319e460450958c0e29ca847c341068601dc7f2507f80ea01dc1a1507586963f9401a815f224d3f96188831300693dc603a807303493d9e0f1813e9ec719fc8614f3d85ae09ea79ac3ab08953c3621a84fa9cc31a0c35b83110aba19d271dc435127938ce34786130db538a63098f6a9c2b154c30e9151235d37ee2fa8601143d282e6fd85f90bf6282a6fdca310c0e2ec26f0c64b06aa17b427e82671fc9376e2e986b0941317d45044dbd8c0227726d2c1490681337694186dc927f184c21a908f127e17ac13383550c9e0d0c0a4908297cf15cc7b8857a971f45fc8f74b7d8b5e16ac5a2c48f21a9283e05f81c921ed01f603e84311c262d1449e8a0e968b01f42fd834b0cfe10c427d8af0940f182471449ad8d06182480b44fb90561f3440787f709fe13ec0a4864f0c9617c48cd82672221269626e839092d312bc4b4493f8c2617ac32486dc80fb01f41b18af9127e3d6c33f87e50f7a265408387e7160924fe7ad867f144e26b45fa8107140d0c7633f87e5101e43cc0cf831d052a01ec9134887820207340d0436380fa0d8c44389a5076e375c03e8f5b086224fc84a83c32135221e2908b1700fa0d8c1a58b4502c6221c221850f0ce60d048938355004a3d9c91981a1020244845824b45886201f47ad83630cfe20ac3e68d1b161d26ce2798c16927f01f47ad84311c2a10c484a822f0b92431a230c6731bb6) (ReplayFast.packedGroup 6 0x256225dc07d17220864304852103d2238c1dd807d218e12b42b284e109761ee43e6918d09d205241e945658cfa01f444989b914ce0f4c2fd81492481086610c807d1471086603e834b08a621ac2b28a9714f60864546456588a621ac2b286079c56114c435849b0432299a2b2ca7914c219f4270882d19962a1224bc07d06961b944d6886b0726298c5388a7b151a0ef42b28a9706d61efc3dc87f720fa1f3449f439394720e4c24d8e3b14cd0e4e24d8a60843310d433e84fa80fb0d2c01382190c3a1b944d6807d02c60e4c41786e88727199c313407d892e009c10c861d00fa22a441786e5135a181c0a48a090725181e33f860714062f0441587cd16d1181e33f88c72482181c4ff918d077a13843e887bd06d5231e33f8b83141213844168ccb17ad22a624b867f069617e4415907d0f9a1f64454893f15e122a68a388879c662bf224bc0270432187403e86e5135a125c575482f89e60c8460944978dca26b41a5882f092e052456f8a090cfe20ac83e8613110e38445d0488786962dbc33f882b20fa221c34286da905f1a4c313c3211db9125e5048ae30cfe20b43ea87e3107a125a30ec027043201f437289ad0bb212842518ace872719fc35c877306962dbc374830d1ec60c64080821b0aea15dc3688f77009e069210fc7e3100e128410f84a313ed087e17b8641094618445b54219804e0d2c10c83930a36058c4f5843b09d20f4c18986730cce144c03c821f0d8a2d6c356813b0d550e4e10c807d004e189c1c985590d2622a430e4695877a3db230ec61d09422b8a30ec67f141220b43ea834b0d2a13ec0a48435110e2b7a1c9c62707261872374cb6f224e20bc00e803307ae15da30ec67f141220ac3ec87e3107a0d2c3748b0d0d1a18742a986dd0bda0d541338343029223321e5c3cb0ae51ba627d843520222ba224bc4fb231a10d48088b988727189c10c807d069618245bf89ed00ea056c46383cf092e15cc1c986711bde1ba419f48c796fe27b40a485f500ea238c4fd83cd15e227cc4638fe493e719fc41587d9105a1f541a589f3170a2c324fdc67f0fc620b441e87d5231a404457b48e396fe148430491af1bde15ca466c67f105a1f543f1883d0d2a4044586469589f6463421a8ade8c4f086403e80270c4e22a4504867f105a1f54349855915f21a540a48b0f110f19fc3f287bd0d721dcc1a584ad119a1b1436886ab09a612f444390ba919b39842ba830d1df522a6013869324ea15641a586090a422dfc1e985750ae607a40ad83cd20ea2dec1038c490b55189e33f86271412238a313c60916fe27b40a4862700ea27ec45446278c4e37ec8c691eb119927b6304834b13d927ee1e7857313cf13a46f748a98fc620b4403883d0faa42048c68bf116ba2e0c50f85bf0bc11a5657c918d161d0bce18986732186144a10cc0270432174c2ec85b500fa19fc50487e3100e12842518b410bc227da10cc34b0c1214840f482f302c608645b7843b25162dfc64b8579079a3f94189d0dd21be0d02179c2f316fe009c4d686a70d421a94304834b16de325c2bc83cd0d2a0c4c33988a886270d2c86e82e106da052c0dd814485e701f45bf80270a42176430481e90626174c2da834b02920bcc3388311046a15e41e684e91fc90bce2fa867f13ce20b43ea82f313e7463425189fa85e719fc17945e185ee1904251861485e720ac3ec882d0faa1f8c403918d0bc2184c17949e78cfe1f8c40389f313ce184c17c864093e720ac3ec87e3100e2e1430982f316a50c4e01383131412174c33f88e28627009c18185d30bb201f433f89ad0d4a1a9c1898a050c0227cc4ff84e105f24002502c5d311c71f8c41e88cd9c222c82189c12106062d5450a8bcf05ee185c803407d8696009c03e88cd0dca26b458b8a050cfe0c4a466c8cd140a01f433f834b162e0c4e3f1882b107a1f6430986db0dc219241aa8312843f2dbc10f88e2944b281401385b50ba6184c3f18807107a40445af8a2505e70bcc32048cd804e19fc03e88cd0bea1f8c41e84e920220f4c2e98b1493db2f9c1e983cd017202ec1b68694919b289c4ad8b6105ee0f4c30085b50ba61f8c5fc88070c2e19021e9c5210c120d2c5f383d303d234b214bc2f505f227b203ec0270292058c03e86e5135a281414b88cd02922e22466c67f105a1f545a842978cfe0a5a03ec163029219fc03e8a05105a1f544668b5117132c2433f924096a32ef45ca9083095e2ed2466c67f140a0a5e41687d5178e46345f4407d82c601f45a88b090c2619fc2fa882d0faa1ae43b387e3100e2dfc0a480751aca10c45628521119a275c6f782f7052d2566309852106962e1417b82970ab225646f74b5182c6052433f8be9144e12b43009216852f180430486410b6a11cc2ba807b04360a5a03ec67f14222f1c5a8807d0c4e0bdc30991cd0a421824320846d079e17445b94b5b869610ec4918aed816214ba505c6131889009e0138a0b16b612845764b81907a1b825adca0b16312a8e244844a94eb0ef48744a0b8212009c4f58a0b06aa28248cc4a0b8696058c21d834300ee441487b49eb82c6146c709851091c7238c848851286270d0c13385ec8213009c0848d6b10d60c4c5488a7917122a12189c10906262a0c0138a751ad612b484c8aa28627009c0848d6b0626273e2508a38862729ec4358b89150d)) (q (ReplayFast.packedGroup 6 0x192c2fb88878cf648da431c31d0696058c43183408b971a1c2a885ca90c7009c1b1886290d7137460c8a7690c70d548cc464b89ba138c5d9443b89ba138c506431d8212009c58f831d0212277a18ec31d061a04243f5867b05e6218a18ec109063a2c9408487eb0cf60d2c41587cd0876099c3258b10887719ec41587d90875218e0848a48863b0d2c0b190dd04ce0d041aa851b0fd619ec52487e3063a20f432686de8fd718142fb8a308a2317142884767845e2e9a288c6050cf61f8c4158ee1100e1f6432082850a211bfe0fe849f8586127a294cfe90fc904262948109004e2c4a294c109162e04244eb810915fe17dc34786ff045e14a237fc2270bee212429446e18d1e12bc8be86de83ef023c0fb44b380f22782254c7eb0ffd042608486e50d02009c1a584b309521b8433f876717da2f8443186fe8ecf0d2c013810909661b8430e86810dca1d9c33f8a0a8ecf17cc80b89ba8dc3187437289c1153a17ec19081e5073229f41aa867d233512a625484b38212009c3b386e50d021b8425988638be6405c7a144b38dc219ec372834b0fc620f425991f08dff1f8c41e91f106aa20ac3e686e5240e1bfc0a4807721ee0b5c19083968dc319ec2fb87e3107a0d2c37088868ecf058c1a584610ce60d041aa81090d021b9428d92490be619ec3f1883d23b62c141a581630cf61a04372851b249217cc41587d921ba099c21d44b386aa12ca313c149034112a601381090c3a1b941a581630a36118425486650ce60d041aa832103ca1abc0d084d309e6040436f883d0f7612f42518b748bdb448c36f45298c26172436d9197243112ce19091d084ff45242f6410984fe009c259852902122c2c57386270cfe38ec54e462786963c3458e4529804e12cc084827f0a521d9c313464b867e43741aa81492336192c27e476786961d9c37089dc8ecf19ec1a582f70dc21f8c415883d0f9a2bac523822f2116099c58286ffa40e447c8ed4627804e09fc25981090dfd14a6084834b0cf614a437086268967009c1b184b28dc319ec3f1882b107a1f343ec85510c261b846f086da8dd30be42e4864089671d9c13f84b30292218c013886b17c21ba4544486b8d1e481c3ea8843105a1b6c33f86131539218e0138bed17aa2a3c309868f0cfe31123b3c4b3029209fc33d86ff0fc620ac41e87cd240e463427e864b0db6184c5dc46ff8cf61f8c41e8afd0d1e1b6c3098b0e8a531bfc5ab8e3316b912ce0138363004e12cc2948b1d0dd319fc505861d8d1e2c02294ca89153a1a3c30986db107a14a43f144b3804e1ba413f85270c3a19ec1a5852109660d541a08343061a099c40787f7063a10ec4ee44b384fe149c33d80270ece12cc7538b048ecf466c27dc68f13a512ce30e834b0a4219ec259822f0ece0c4411e8fb3066e3e5c43184fb0fc6179c5c048638cf63a9c57e4767845e0d2c290831303b6068408087668c3b0d2c431835506820d0c188827b05ae0b8c51a8a470c3a26d2431c8490cf6466a424c68f14790c76117831c8fdf19ec3f147678cf63d6230ec61305ee4092288c5510bd910ee2a882938c2617b213fc29302c60d2c230867321ba09fc21d831284ff146c0b1827f0a21118628d81630696375c289843b21850a4e013829306c717d47ad429388c20d2c0b1861d0ce60d041aa82930cfe009c1b18ea714350d8e149861d0696058c339831302c60d2c30e867321ba099c8e9867f0a36283c288843106c642a4328822306391ba62fb8f5a88c30d2c0b1861d0ce611841894295845e212414a87670fdd11860b1834b0c3a19cc86e826723a60a4c33f851b141e14442188c5506c50a4e0138293153a29f47c8867d0fc620f4013816306962a24230861c8967044c04781a48527009c1a5851b12fe19ec0b1861d0cca19bc33984b323a643741a0831304ce0a9417083550182076c507862b0342068c2888de9020201ec21886e9146a0a4c89089bc85270bdc14946e99502223453f461d82c60d2c6ab8dd7088610ec29745298cfa29f224bc80f0aa24762095c12b025e06821e9c4890a510ae603282b885e708bc468410993763d0a03ec57300aa08d2013c4970212058c03e802711320bcc1e985d91791125e03e8a410cfa04240b1807d092e009c45389c50c02187450283d28c4f12845a744978212058c03e80270c3a26b437284e907a616d435385d30d4a1764090849709c2184c825461d82120bce1a581630a3627ac21d82f313d6009c28d86b7069637c40b1843b0a5e02c40f289228c0f156443144bb892214a210cc679246d0426084807d148d042603e84bb151a086408484bb00fa128453744bb843212ec084c3cf16fe1824084834b0bb22f9c2b9807513cd17867b786b8897701f484d867d095a426451c439389120bb210cc2190211087e17a8640843301f410c86e5135a0e4c538849d14c5086610c85d30b6a01f410f89ad0d4a12ec54b8a5314f626fc2fa8a950cfa159617b880a89772e441818121097627145338a591542138417b8617204512ee25184978cfa26e452785fb239a178210fc2190ba616d403e834b043e2a5c53d867d1449087e50490c70c0e29445358a730cfa087a10cc07d092e08642908b7f0c1207a447183cd09762a5c5298a7b137e228c54685f50cfa0f4c7f2882b0fc61ae40a487cd0fb2201c3b38d650862) (q (ReplayFast.packedGroup 6 0x2e8624383b107f92e6e69e82f925052e5616e8cfd21412e4e2038cd897230eac5514b3585ce093211ec055166a08f25c7c05504792e263628e16970b12ac26c86fd097911262448448970718048c74b698c2e44a45b487e917030d54403922296d334f48cb87fe96bb19e468649158c2624541cd82eb171d2d5e02a8a1c950320f46e144978cf6125a4a1c061211e03d401a438b8b0e160482141b7836e059a0cbc19707151eae3af87aa926f167468b484f807603a40b980d102aa2a04033483987fa00cc12547db88fa132493246f189020e9c1f344e981d206ac0aa44038076459a0ffc3a1080612e41e240b996d21e2202bc47d0c0d011e023805716ad021606886f70076203202bc4d30402184c46f4047926e02f405c852f00ca018c03080570cf21a1c0428db5103241f402391db20d23fac7af8f1305a2132c5ae80e7036a046c0ff8cae808f015c0428937017a02e4297804700ca018c03090691fd63d7c79c820110722d7424283ed01ce06d43d090d30239021604280578fea015c37884d509d2250a378c4e9129d015e49b80bd017214bc46187f500ca018c030805709d238948348feb1ebe3c4c6e4884f0076039c09f81cd1286132c34785370fba1f6c3dd907d03fe3cec8ed83a10de234aa49bc0bd017214bc0318023002e009408a8171126e3894274895f1fd6011c12b8253203e3eec11a8283055220cc78849378202227449b87f509d23354710894e96f74a042864b75a066161c8154b6f86960d025b4c77716bd2d860a7920696bf0c3c1954b5d8b0e340a5adc0d103a246c40334b5789d223925aac4e321d5256e72a85871d09210685b881a8feb256c94c458b8a9e17f441e883f10821fa43fa86fb0b152d4e2e782f50c022e3a4add22f12b52d461d0885c92bf02144a184d512bd2d3e28e8de68a93024c2a4431d8a3a0c72431c51b10c521963738864819b18346ef4083819a020a44cc51b113129ce3058a72940b19fc736494d8d6e2812303c05b22f111c6349860688df11c4368846e904f105401f80668e67253420590d3104e00440028732945f01b46f5428d969e0a348dd8a2e969f1f8c3f2878921e646441bd4acd85fe0bf40624ab9820e4792550c05307ad2a7687a91e4952f0b748d44a95839e14da547c2bf057a0bf41404a8d80e601e423a4a85a1a211b2525c35914952a068ab870294ff0d3c0f68d44837736cc0dd81c10345113e22780a694e71574118857494e33f341298e8094df030417680a694d700d40af908e862706ec189429184d20a42533d1c50f0128e61878a3894c701d403b90dc94b31b240d348c59fde23147ca4a1d80f22872529c1c9068129461ac89c894730d641954a318f024714053489982c22262514c6d72406068a48ac355122924b602a8572808b0114496407d8ce2082c03e4a278382444a512c02f1ab1287e3aa81a3034e01d450280ef2392014c0538a1d875600d250bc0e70239283e1708280941b179c1364a05806600bc35a9113227e0304501c585014d143e24683f68a1b0d641bb44b58a3612d40b0850d1546144a286c51b0a1a143c2258161219504260848bd9178523464688acc94030d6455349ff86b22ada4fdc03b00cd248e4918e4524ee3e3a4fbc223184927ce4fe84e313f127b65008a2909c2285a4efc1c70289248e4ef892293d7403c74a82571fbd279e173824885f70b4c17d42018d0e08024f0c3590dbe47e419649df84ba094472a49c582ba076c0d049bb9d1a401412b8fd892b3024c91d432f8cfe0cba49fc3591559248e7e092771ce1238e18a8c5091a30d6455c48cd8a3e3932463c0f101e619d2454c4f30d55172e34385ca83c7078c71e489391263f0412d8e708a9314842a4450d8a361432453d22123dd228e1ac8d3c913312d428745b18b62201a449c25904c63952446c2f9101521ae6e98f6a86c30d84670486382c6144a3b3d0010c6e412a325c0af015a0db2259c48b096517a616d836c85e70f0c179455f8a3e157a2f2c68f111a1b6a2e5c68f160d13b634984ec8abf079c18e44ed8dc613b4288c5d70d55118634784af22fa1b6a18ec6e309da152a179c3c116d909fe0f3854a821312b487d4027863a0bcc013827f02122fdc7a28bc4863b0bcc013827f17ea288c2fd810917ee2a4c8a08bda84ff009c1798b1d004e0d8c17980270abe19cc230831d0a222c2c1868af5160212ac343867921fe35bc40d88190ff6204483e85e90bca09fa2afc02705e6157c2fd89d88abf0bcc0138863063a19e41a58b0b0c962c02288cf451c910bce179851111462a5a288c5cb14820bce179831d0ece138c57c42f38abe0c742fb8511061a0bcc21d889285e717dc33d82f28abf0c742fb867b021221ac91b43e18abe0f82325c4af105a3a9c3ea83551b4a13f2288c5110c962264451ca27045e18148bb831c913314442e5c31d0bee172a288c64b152e192c4df85110c96042454c488da3ce1342325c34b063a192c446876709ba228c50e86870cf6181444c48a3863a1d9c446864b069610ec34385f70cf62266117919b0fca20b41aa90f30faa0d0418c8149110f194c27e4767910e223418e80270ece28741b191408ecf19ec3028766912745044e945118c261442446c31d111a0424435488d910e291a41cc6871071221e2fb88870639192e18e8863161e) (ReplayFast.packedGroup 6 0x46dc007824280170024005913c85f7120c17d4cc79bba165c1308ed4849338746ee82531d8202bc6638ecd1c3e0922663c0e11d7a37740d6806f00b2031c2058be71da61c0438287a51be20b3c7648cc71dad387e01980b107f9387623d847d1c273b3c5d08ecc9c170a641814dff835e0b1c3d24df180de0b348c34cf998a2456a2cfc59f06dd09161228211041e081c15a8349067e33e4107802f1d7a0a0c761832503ea11f406c8dff1dae0b3c6f84dff841e081c15a8ebf0f3e3b541308ddc9bfb0e047634df180be01bc9029193243606b40938eb89bdf0e3c7634deb8c6e3b5a1dbc489076d37a676191551d75378612b8ddc9bbf14248704dd384ba3afa2c9d07b16bd16362c9858c860f10841834dc78802102c74d4dc3958e0d645594db395920d6455a4a5194a2272a6bdc45b08aa3b3a599c683166535be07386069a5b064c5ef4cb79922207a63ac05507b5205e064881697bf012c08a4bc5809e1a0c5e24bdd80a604525e2c3ab1b652eee0828a5f8d02297c5dd84d509ba2a0a5ddca5f0d022eec5e24a5f8d061a0452f8bc509b208ac5fb4a5f8d061a0426a84dd14bd2eee26c8a98971f1a041918d8e94c7013c6bd425584aa3ebc7ec82531d190956531825b04aa3912531cf8f04c239524ddc4f10d55259644989ba80fb01f411b496186b22ac2059cdff0166382c12b8f22816702cc12c8dfc926b34b44b08bdd126a34b44b08bdd1c852586696825f04c20954729493584b23902474c4f10a4d236e1ec8033171d235600e803307b10c060838f071ec500b60838f628043173c18080b7005a0ff401088db060223a44b088d5140e128449a48e992ca008618080b7005a00841fe48d5816e00b486a40b384b6098c78d40218d2602dc05a80b3004202a42da8bbb10f616ac2ac85c911a9236e18080b7005a23a486a84ed07f923061a38a62915f183484e4859a2d216aa317c02d07f90db63009188860318bc4748021016602dc05480b510f6216400c802b06da22bc6b7830117bd22be05a80b3004202dc054887b0b6a22bc63a85150b82370c46d48af84b6008405980b7015202d443d8859016a02cc1b6807700ea3efc7ee88af1ed121662da88c124623bcc42c48c1804202cc05b80a9016a16d443d801900ee00ac03a8cb7066a199c76e838111822f7e11a8bdd84b6098c1308f8c918301cc00c807700560ad4460823a92cf18240f448c180e601dc3058bdc8c5f23a44608dc711b602d405b862f005609244b38bde9b8f02dc05a862b1c1d259e2c1896697bb0d2415d451580f201d433285150a2e144a460c8c117ba374c4b3c0b5016e18b44b348af864e22ba4b3c0b50056092403c8e5d00ee371c732857f12cd374e2c188da9b8f39442f38e649b8702dc05a92889b6b05d40e948c192ca16d434980b7016a23049444cb780ee01d465b4d6f80ee01d41a48342996f0d1c1a149658b92259263ac0b7016614c2620c30905692f7605a802b22d2396c00c8bdc97bf3aac2c08e5a97bb095411d8e4a977702dc05a862a976b18246e34b538c262d4a54fd0d108e50c56019803106292a4e304857295171a0c6ef4a878d06359c63a8d6892f7314c2058dba820b0414340897b150e29da4bdcd6f12f612e4341868115162f8c11586830d0243245f14a8b820a138c5da497b8d061a044bd8bba9347142485c412b99d616aa08fc0e7023d0416095810503ce35bc57784b91bc2268a52fc22b179925ee5db8dc31b69041609581f109a6040434081050646050a082c12b03ce35bc34186810cee04bc53b8a89151625ec25c84e5020a297c61b8bdd1b0611f406a80670e021e6c5ef83ec950f306454349c7953e089c4e349bf9526089c4df412b89a61b34361854b0255141e02a8cb707b104ae08084d3027e31040958dd30a0e1a0460c4c41a2b231026f3c22b0446288a6f0c22b219104ae6e9810709a6040409f81470d9a1b3c8ac812b1315377e15482368633194418c4dd39ade370c53b8683176e1a046da8bba9b931a0c34085e29b871a0c5db822b14ed2f163418bc5045629ea6dac5fd211935ae3028d6a9b6711941ed4bff98a6108461f4bdf8bfa153c8ee4bdd9b1e10846c04bb58d061a0433b8bb517be2f6c25c85fd17fe2f726d2c0d5104d268e34189a31511365e2fb90ae9af71a0c62f49a3820e268a6b7c6830d02173c2e48be293431b3436181ef0a9507fe02481fe8a0f2684543810717690ede1db850702a135ae117908c9ab309d41a24d458c1615d254bc491152d294e0e18a529a5b34b48df8e4e9a5b34b412b82531f4934b67c9825d1f95340e02c805b00be387a672c47d08fe4072670c6d10da6068a66cc0330056009400e834b2359335628b851f02d132be1d1843d24c60f1a64bca030756029a62acf3b095643e2624c491239515ee304857a98831b3c36681a08c4706bc06c862298270b8c1404bff8b8a42ba5f5c5cf17d52fee1118227153d2fe65fc8a43044627625fcc22b044e26d25f5c5c90b822ffa43dc87b01892f9e01e806697cb00e403f420d841a35325ecc0eb02a92f5e1a781a284f346e413c4bd58912142492e4bd389ee05a25e8c5910ce92f260b68432978f0b443d24bbd874e12041f44bb98072019a471c0330062238a021c175008602025d9c6e30a952ea62ac85d30ae90b7e10782df22d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x345c765803f0142377420a8614814337741ff8e5b08fe393c40680a08c5f15f40fa82fd0e223b340328ed3091a18bc06247118dea3b042be858702423b5a37ac57d10610ae616e82b88b43377412d82611c763b022c6c3871d790cc67628ebf04930b5c12443078592461a123ce3d1d9d059e0b38eba82b311f42008c7e824720c42468ec507fa00cc4f38dea81fb06bc71240e587520c1a051c60d060902866f78ebc80af080c6e9400b8062028476680571d76002c23c84810e6e3b4a005c0fd1dae091c7608ed3004600a40058ebd152e2832005c00b01fa3b5c0518e5b0b1a056475c833101ca06b409140fd9cb616340508ecd02b23ae407e8e511d7903f600585a11d8a16340ac8eb9048e3b0472d833101423b342c380fc8b43091c138400b8b1a091c76080a11d9a056475c83310dea168476b8587001624dc76446f58b1a091c76080a11d9a056475c80e5013e23e476282dd05ae047476b8ec30e5e161c37a45a18b1a056475c833101ca0ba41718ec91d8606d4388458d9cb6028476681591d72132476882471d823b4c02b8ebb01ca16840d68ebd0a7a16346ee81651dae3b3c2c383a7103e1e848698e411d8d24de16d8a0c8b43056475c833101ca181c76980571d7600c40388ecf0912168239bcecf0b4314240a842479c3e091a2c6c4910e19059624489a281fb002c7648ec707024652051c0571d7600c4017806f00e23b0c767848b050205940a8405782b23ae40d8806d01423b3419880e51cb6015a050ce6d0062435405190d30e0e37740508ec101fa3b1447c882704c63b2c49b8ed481fb00bc2c682d90b4102866ee80a321a61c1c12b80fd1d8a02842c640fd84b63b542108d2a8147056475c8737014606c475d80fb01fa1634762803118ba316c1fe83b31bd51cde0ac8eb90b4f039408d458d82b23ae402d83310062169c16c82db05ae3b047648ec3036a01bc2c68e5b230d169e0ac8eb9066203940188023005207d462e8c5b018a031c0708ddd1d7a06b408d860721a601b400187071d76019c07d80fd07fe107461c8ed48b4311fc8b98ed68b1b46dc643872282b316340ac8ed705ba3b1417382719bc23b020acc5a10b1a03d475d806d01f203dc1988c5d18b61cdc76282d91d8205641388ddd04b63b542d3858f1d99169e760805d090a396c90d427182b2163439b8ec505b23b0402e80f51d76168403683310b4e486c7638ddd01a239220acc0f51d76163439b8ec505b63b2416b8ec3064e0b6476081fd0b42030c19880e50062464c8ab827102b2179c27b81511d9d1cde6f08ec11bba00bc07b80f918ba316c1318ed50496166c5e845a18b1a030c07a8ebb004600a40d581b31d7a3b2449282e524fe37722c6c029004607d42d080c50b1a3b241238ec11bba095c7638ec50702192a2d0c0b10b1a3b241238ec11bc23b146fe83088b1b168475585a1048e3b0407c80f718ba316c39b858d1daa1d7612d8ddc8e6f18a42d0ce5b0b41169e24284831c25168676b80f51d7606cc1aa82471d82017407b802f0b423b0c0fe83270b4e247c1418ddd04a6289475f45a780da0cc4072875d23261cdc90d8159090a120c27b8ecd21c23b3a2d0c28124d209ea1b2c5a10b4e19d2198c2c1005e45a4018801b004600a476082d1058a0b2c7648ec51d8637741b28fe506760cc42b582531d7d0d9676082c51d8a07d401482c11dd60b447648023018a0b2c761802f183a0bfc1b24eeb9d820b4c770ced71d5712447694e6d891a3b4a628ce5b18ba316c4138ecb18a2019c1ff840b083a3b3476a859d07f1397623f82d5230d393e02e8ec300de1c043d28ec71c973b240da8eb9035e39260978ebc941b3784762480d81a2019a167c2cf14191bd637a872283eb37740fa8e4b1d9a030420d84151c923b420face5b1c963b340fa8ec1101a11fc23d8ed71da63b3c0e381c307623ae475d8ddd185a096c8698ed50e0e0c1c695c8271d9520366ee8e5b1c9e01b400180091d7606fc0e08eb91d9220346954e4f83ea3b0472781f51d8239741688ec903923b4a732c785094d39760608e4b1d9a397476b85951a2e3b2c72d81f51d8201740d491871cc31c144134e5d9cb6392c76681f51d8201740d480c105a6461c38288271d960ea465a4e5b81aa3772727c25b1da9392e7278e4a9ca7019c00383e899af100466b4e4f88fa07d476081a91c9e3af406c8ed30392070c7648ebb22d60b4403686069ca31ccc6ee4e4f837a3b4a725ceb9038e3b4a724cd551d95331e8dc828091f3034c6ee41f59bba02b405f9169040e3afc12e8ec506123774763825d1d8a0e3c1c081f51d790cd68b48ec083eb07d476a8ddd01a23b240d480bf00b2080c16f824d1d7e3b0c2ce85971d9a3b5c2428df10e0a102c5f341f583ea3772124c299060907d68a18261040e3afa08cc20f1d8601bc1038ebf1d7209241728ed3039207d42be8cc7066a04647674335841e084417281c911f2142419a4cc79d7e3ae476981f50056009406284891d9e377408cc3a700be00f4677826b0f3a04643764249841e3b0c1038ebf005600941678ed7049233047694249859e3b5c1618ec5198e0922722c1c5024d3906264811b1da206b409d8ebc9c7b12247694e3ba3ea3afa715c47b074610f2712c37303ad387e16c8ec51c3b0b9c6f5400b836a016c00591870246) (ReplayFast.packedGroup 6 0x18dc819417b953a05ea6dac28105690b3616882cd1f79337e10d8cde9b4f05cc2864d7b8cce197c3368673198d34ae07b8e449a0b115c40b4c5b8356316a665c4d71995213e0d5884e852717d414942918bf60a42021c0cb008512d601784b4943f1adc50f4ced8902389a66bc4551c55072e28e81ca996711f466b4b3d80e62cf25dcc0c91771268627789a089d305cc2744b4f8dc62d3a2b4c1930ad106fe0df9134995f198433481210b5e123c35a90e12396029a32ac67d0ca929ae1a58a6a951f0d345474ba78cfe2e9a25ac01b0969287e3608a1e852b181414a487f8c0a21fa17dc05d05f51c9e28e8726938b146c4e243858a320e12645cc0708e5321e06e8d5098ff19e433f8a9086fb03741be4c5d80a2440a62dc0cb1b692f961438be4831b47dc1fb4167838603bc0c6816685c70b8c6c24c5198a2101c6e34c519c06104420d8e969873147430483cf08d93076172824c980712ac6d34bd1804e2c9e306901694b3158c2ed4a0d8cf21f8a4f3c6931c1e49cc593926a936718dc1bd49a3885e322c216495983ce147c2788bb2927f1b9c28f854a926f053c90b491fa2fe1a6a313c1010c4d232e1dd88ca91f318340f548878c021f9243dc6831ea5218e2eb89b282f7041c0bd44758c26185c60144458a32182422283cd08e9118e17a8462906f014c1ec4827862a0e523ffcf850ffd1dae33e8db88ebf19e46e5473784561cda3aece110c2e162a39bc67f101e1ae43f687730632159a399c4dd1e2d1cbe30990c08e370d648ed469588fa1cca317c1ad03a517de2cb8b348b770f3c2bd432b8eee1f3c443832a8b4301ec14388c48b370e5486a458d805e00cc7b88bb507b111be23b851902a211ba162c6e7249109a613482c48ad3037424bc04b012d0e462d985af0c1e16d41c84483927e2b020e5c6570cc2072a19ac22b066a0c7a231c5c90c02185c23185ba889b17dc24b4335a45215a2198c05102850c1e2ff869485a701e424491a6814b029477e8eed050a3bda08dcc491b21018e031811a858b17d488842718c1615e2124c34b049109ae08891308493375c4318a532185091e0e4852e8487183401342118cfa4902102c60d12b107d617491aa824711948a9411981ae0c1a052c0a51fe60a247d240a585160a1c7cc40578d8e2962007c04f1439002e00280df053a467a002c0051bba002c76082c505a20b2c1298ec51d923b0c75f8ec70702382a005c005014a002c76482c7040a3b12005c005014a002a002c00508fa3b3402b80b108fe3b5c23d800f1d9e3b041d8875d19663b52007c47d1d9a11fc7698ed70b4a048a002c00f000a3b04005c00b1d72015c06380af1bba45a412691251d7e09741308ec51daa03842ce8ebd1d9a04643994005801e002c75c8057018e377402c82571d8a3b1c07083811d7a06b410887a50e0207d40028606842301bc0368de883eb015c06380b11bba209c0338ecb0836102c7688d551d99003e0058eb900ae031c0588ddd00b23b240da81f51d8a0844760825b04a63b540078ebe842307d47628ec9040b37748fa8ebf007a015c418800b1d7206d4063805904c230a416f8ed504223b0c2cd8df10e0a31420facddd04ba095c0fa8ebf040e3b020fac057015e377412b833482cb14f40b2411b840e33e2007c11b0f4a461c3038701236e0014007882700ce090c765840b0afa345c766411b80ae002c75c80c71bba01bc0048ec3023611348698ecb0e0e209a050c3ff180d002e00581f5024d015e050805704e1059e282816880af028470e80a100ae3772050cec50b423b540b380a11d82167441840a19d8a059c03281f50492028423f847b1dae3b3c16e80790189028676280a1040a3b0c1658e5b1bba0164135806f048e461a135cec71d8a33b472542499d8a39b40b342059bba094c19841cb8c1a43620b3c1671d9a02840fa82051d9e072c761807706ba33ac76082d300c23ae46ee824904d60b442c64249835a06d424141cb9d9a02840e5862f04923b02317c16703ea018c16c887a839708147678ecd03961dac76041cb81423774677879d232607f4165826b03963b1c76b8e4b059e0b6c91a42059d9a11f46ee8e5b02ce01640fa807919d63b0410282d31d860c240e58ec705b63b5c7648e4b1be246dc41b42d383ea49ec1ae420582ce07d403c8ceb1d823b3405082051dae092430f8ec2849311f46ee8e5b00b23b1c1c08ec91c9637c4123d1b70e45081623e8ddd0816396c050805905a6094c75f8ec7071e0e0475e8ec9035e09247618e4f1be2460c72941679d9a030c0b383090142081476082471dc116366fe8ec8848f37741698ec70702392c1358246840b081436a86d1048b0b7c8fa82bc82cf3b34061830508f2030c6ee8059001607d4141858d0da60c2414f82ab1d863afc03781f904a63b0476390a307023af40d38ec901a206bc166871b106230a43af8245123e059a2c6c0c30612317462d83891d8d120e2c68ec88143028466885a11daa02840e58ed70dea3b042c38ecd0afa18bc8688ecf1bba3b0c241911d1d95120e2f38483007e10546bd8caf0e23158c2ee462f8b423b5405081cb1dae10847658e6d03ea01941ae8ec30afa2e8423f8e5b1bba3b3c6bd83a30bce10f473087a881431bd4760857d0b423b546ee862f1a0a0c1476b80c305820b6c16b85871d9a)) (q (ReplayFast.packedGroup 6 0x28243af4a7b81aa019a53bcebf14ee137453d4ecf8bea1f8a0a0c51f03ce13bc0a0915903421b242a54ecd8c12441c2bd49e985ea27a2733c189008e16da724c2bd1cce0afa70fc2571ff137fe4268889040935ee1158227136d077605f81dc83c3145c0f04d6b819e387a3aec68d0eb92f960648be48b1b00ac2c649f381b227ca34ac0d10d29170e2fa85c290ab2a4c42a41d98a36076225ac0310969287e35f8a1e9527156c5494b9380da392219bc3371af526ee37189ba8b1717242c549e78ba6279a3aec5c90eb9168617585a08b1b00742c640d781ae37fa4f9c47d1725250e83f89428b87170c5ae49ed93e627b245bd07f116d28462e78b1d1ad627724fec5fd0bea2c724f9c9f313fa139c5084ecb8122014c23b4ba38a2e14745d14ec983da147c53f80ef17ad3b1e36286c9056d3b160e4814c86170aa41854937895e24da75dc1451d763912761c4ef06b71b9c1ad47278dce07c43934eab9d863aac5794ec389c613745774ec183e2051a75fc4e31e3d3aee0a380ed02891fae339866704261faa755c4d915fd39de216842f07e20f6a292cf451f1107860f0852496570d1c59543e187c216aa710c13702720e626d5c35110f52a4e1e68a929ab7013402881a69a73156493983a916f934c628f86e721e1348630590d8975f17d42ff8bae8797182c1e5437f86fe151a292c5250a8d299e53380a699f302c406081f299a3041c3b54cc18a2e1b5a576c0ad15d9299e21b8a6698bb42dc41e4bb58a5e070c2894b8d856e0b2c15d4b6980aa10aa5abcd1302892d56612913723f92a0633c8a810c721f8a100c4dd04010f161e28b6696570d8445b4acd8a3a152a54bc35114d7024c29081a2946717f45ae493f83da24fa500ca011575287633d91dc92bf02bc853494f9a620e624a5c6371d1d2496492845708aa3bfa492d03708b63c0a48fd11317ad246e10d810122623d740c445b786a216da48bcb2b056d239618a859a91bf1a2c3af4017802e34e207fc01701fd235e00b8c5c8797005c1e542d3802e0b4a2c6c0170b190f8600b83e0801f005c00748d3802e33e2461c01716ad07d600b81f4917f005c6d548b7802e46b2458c017159922ae00b8a96913b005c53541e3802e078a444c01714390d8600b836090ef005c7f24855802e2ed240ac01724650d7600b835c8ff3005c8d447f5802e462a3f7c01712491fa600b8d5a8ec3005c66040c5802e031201ac01700691d560e78f3e83bb005c06081dc86eb0dd413382eb07a11a263068e768b6f183404982bc878b12845b942f38bfa0cba146cb7905e62e320ecc34b215901863f78806808f0384668401780c2005c1908046817716dc5b44047802e1a2402340ab87420f12052c4ab0ed5005e00b88b6813311f46a0402584a230aa00bc017008d008e6258d4704a6348200bc8e50046215400b88d311ca22240ec822b1295005e030851f069e173c3738755017602ac00b80250d061b5c3058609060a21dc04c88df04f60bd453f828d102a235c2ea80a4804705c40118017022a076603084ef249507560ec809f03a91a2627888b0851b1a2414643198fd2442c18c876089db193448d406180c222da146c5f50c22247a0c4c3510126183415f40bd86a2182c4664065813e019a030c06106460622030c04709da235c46184ef017602ac184928f017a02ec03280610c2e18b475d4189917e1fe40c488ab051a1fd445b84ef11610a36146818911390a3627180611e2e12ac40d87bb097a040448b894e831322dc1468189008d253e7558b54831304042778188851b1fe4710828d1e661fd4458c0611d7d0a3645887f9116e388433e83ff00c2008c4a78145028628cc0e68d2d02e2079c4af8e891e0a0a344194ebf9d7e0512710c4d31c42239275fc1e714653ae675c8fa88ff31fe445b4ebd8d261aba3fcc7f90bae02ec05e862d01560c2446b8617251e401a75dcf4d203a132481147f9916e1fe40234eb98b0e3ec270cc67b1c3109e633a833d04f13aae34588c29af70b846bd4b29894612845944e6d9f361aa47d14de7879e2a4a2bbc6ab0cc615da50cc55d040e15d221dc43b1432136450849bf9bce26fa730c6330c7e408a72dc5e71ffd34e603a8d38894b17242524e51847e029a142c2851dd1393e1ec83d70c1249aa725d063080241aa724c06b00e23b8a242c48507d939061a4833e8897114c2254e3d8bce335a394c7290f2a0f1a71dc5c9175938ae600893d17dd389e02f8485230903fe33780fe9c4b3ff42648f469c3f01040bb91748237046c0534e1d8df22f742bc446988d23542165c04d047509b60fe82cb04d9384e33f81071eb1086610c841916b917ae22c84550bd5382e1a3833e93fb139427189fc871741441c58fd8837f067493381be858701bc16191869c071b44362827e9bfb070c2449115006216123f5c6670ce216aa2fdc7eb145a17ec60047378bfa1cda6f7c48b24b937ae2ff882a8173052405c47378b921cda6f4c5f51329365e33d8d969bc3175493543778ab209c205cc0b906ed0506191814086d31b5436483689bbb17d45234a33802e008c6ee417b829e041c0bd43cb94e60f2a4c0ca331302041c5554cb180aa32c26ebcdd71301377608a81429baf0d644c14dd3a1ce2f726e5c359146503fe07f83e09b8f073c2864db98c7e18cc7c04a9d9ff2) (ReplayFast.packedGroup 6 0xbec71a8c1322ca1144137911508660c9c55342fb8eb6303435a86690cc21adc018803304fa18542d983df0762303c053843706ce283c51383831c8a1e0413791a105f518d633486610e3a18d4657827d0b56185231acc2922d21e04173863504f914a633c852924253c8e37192389bb71a4c6ed421f8c02087a78fc27516fe37fa72bc6b91fce1d7a715c21b1d992df63498e2a96f715642e9869316fa080c06182e721aa383a38dcb7b0e35155e2fa855685230bd4148471786da4534844429184460a4438b89f699d3192c6744005881600124f7c2f905ea27ba412c78f0ee61dfc4124a4b9496293a6bdc233046200d2002c00500cd27ae4f58d7b04c6096c7e14d7b9ce6096472b4b5580be01c4240918694b3116c3cbc4010e1e1e5c8c183a102b20f1c2be8a5894fb35ec52a822313dd284e36486c5060647cc1ae82bc8e53284c1118a7c895317f4254453785f22d52183c4ab09ae0c1a267c223208d0c061e1830087cb12ac34684d5109631742f2883d107e210c3dd87c70fc21f9c267853700921bdc1f287289e371b9c78848e591ca4352788c6831e213c4e14c82369d2b16548d14e4788f6115441d42ab85560c0a12fc25f1f6a403c12e8e9484bf097c73982611f3925c617c897093d30be44f4425f84be098c7234cfd818633f2500c6b706ce029c21884511402303a15ac2df10620ad2189c31324d13ace00d8eb29e2318248424f0d994a40fa715c5d30d5936e66dc8f8b0c6e3dfa21ac4351c553c1e1aa80a694730af402382be84d72a4c1358a73006a08cc42a455d8c1615741188578934b28e431889a49e0b1ad428c86889e07135c6684efb8c02170430b8efa9dff446c1fc4efd8c023bee8e6821e9def14843048a289ddb19f433f8a7c9dd7048423a9026943b0c0c25285e31f49193e7b6864f143935c634790bb1ae2466a4e1c22b138516e60c282ba877f1b14369839c845f08bc2dc83be83ef0d3c0f281f698bb31744254c198d222a6630b8c4495072a6460c8a829d3319ec74c4ee98c26291a771c27519b13b8641186f89bc720f4708408f8a42023c6f14ed79ff23e9c12e8e809d9316cc21185aa9d331f9489c8e989cf339e48894df5a28a0e626f9d0d5091a219263ecc4b106631f2519c6611be507de08981f68c4f00cc6fa43d9a3ca189c5af41dd83860772048c09107b117162e28a3298f319ec63c41e18dce0782540c68f15010dfe373837e922b17d448a40bb8bfa02ea13cd1d504f13a8e6b885369c7f307449a4315862a0ee270ec34f1dad2e161a88b8493cb18042ff89e4973f17d42ff8b9e9b7b029c1c08c0c9983231c70e491f83da147c764891e98cf28449164c41941248b2596c5f50bfe2cb234cc1072416319c34c4a118bea2842610c6790fc922ee7518a468bab175445d4bcd9f563a2412e90009403120c50083e31b65051e0a381430372049a595c42509e909de13b8b2a975b1b9c6604b378bea36f21b5c4e506d529c65388fa69663096c7e4450b8a1608123a8c07700e602a405a8c4084db1d4413649f585f227d221acbad17de10d46004b2f966e2cbc26a8b30861717245e6404d809a0c2a4fac2f513e92cee2e48b3a81ff19c407f4b07960e2bea58cce3f17992c1e58384d51631288e2fe8a228acb18042b2454f8bea3082254c4a90fc9025600e8094877f0f8c2a7428d877e0a32511c601144525864b08ac49db30cfc0e090dc9763184c5d84ea586d20fea3dbc9df1011162655483591579159e0618ea48a9f153c2c487b70acd381e3098e069daf1ad47954e4b9c961064208840720bd392e7258413081241721dfc3bf1dae2f32555cabf06b22aaa76bc3bd07822eb21dfc3bf07822e725b6d07316d93af62ff85fd1759330635a8cc09d3319ec76c4c978d7e1ad435e80a7192e3a6272dce5b23ad1cae0d581ad0866443c3954b8b9d7a10645c54ebd9716104420d8e9e9d6700c41ec4b8b9dae104c20a8eb296db2db42508b8a8b473b8472a45838dca3af22c0cf490b4515fe2bf85810b0641122bfcfd10afe3f6a770c40b1fa13b5e831841d1d35236e2b888da9cd33e3c77782891f79396e72d82571cd1396e7f78e5b200d3b5675d83989d3311dc17645998b32166a2e6c2990b9939861ca90cb0b3538d617491c2800b00ec01c800483af03440eb4da79cd63a842f38e988ecb1d94200878297c32f8420e84131d052f8674684152079255e5f089569b2b398483886372041363620d8e8a8b47168c81c4be1a0da10047414ba7979613545f045a39d12101481f414d873a0e640a682db0b452e1635a851b10f5230e0b08034913306241e8884d040a082403b80550756230c44e88991cc528e634584dd1b1905069178141132a291c57c8de5160928462ff8aea904b28e46d391e4828348bc412891b15f205040f38a47245a36f471a913115b604047dc491b93fa48b20a0d22f15d620942e78697160a2be426c8b850d3e040440d87bb14ea050456d4825a45e2c149178b1709ba173c3458699103a3b545758679104a246c44389dc923718240498a10904b48bc58b84dd0b9e1a2c34c88250f1e3b5457589fd123528466018af8923748bc5658a471422365448d8ba69dab48bc2508b169da717d42728c08942b25dc0838a149da301dc0398f609d0f193c2604e699d0e3a3c2f38e689d7f))) (q (q (ReplayFast.packedGroup 6 0x1640d780d701a503f60e88eef01163f5406e8f790a6a037c7e08fd7018e1c1c3a58c4901fa3f32194c3291f9e074477780df1f8202c41d490d5084210da194c08b1faa39540e88eef01ba3de429a80df1f823f5c1dd83b91b4a1c243c286371c8e3f6c7e983b1180e33142ca842e83a30ca405480b11fae02bc0e88f790ff23f0472a82e306be205a11cc81705060a2c1438f8f1f7a015411c8571086d0cf623d8fd28653114c1c441d19caa00e40458fd51fae0b8c29a880d0e061c1c384919d0e961e1462d8f65067a3f3c194845308ae0742194c2e3018e02b41998081094e3c7423d8328867b39540458fd500720b8c40687090f0a1c0c8ce85351fae02b422d80451c8e0ccc19e426b84d63c72045c08b07663f447eb80b101c61c347bc438988b63f3c7eb815788ae2e447e940e39dde395401c847d09a60b8c06381cd0712038c38787350e921ea43da82eb17721c040558fcf02ae129c62d845308ae0d5e7b281d197aa3f4a0abc06b08fa017c0638d330a66436c27b844508ae11747e985091eca05d40d581d102ae1e941ab909e888b031c0568333010233b419e40ab97721c0c3ca87010f3600e422d8d1f19660ccc05586010149022e1d980df1caa3f041dc8fcf009e248c1318fd9084a271c04588da8773037c7e08e551fa211f406380b1015e35042be86370c523f6a1d9cfd7016234d469b84451fb20ecc77780df076f18fc7e043b39a6e34d40588fd7088a3f643fe84511f8239541dc86331fb642847e7845b1fae0b8c0638d351a6e0ecc1db8fd308f6129c24fc53315d911467eb8d371a6a02c421b84458846166465f44378c7e3f621fac1291e810ee63da838985c61c145dc43758c6e3f6a11fc23f1ddd0b2617180c7094e115c22a8eef1f9e037c7e082c90c7e3f6c0728fd886bf0a0c14582871f1e36147de42e381620ffc1718fd50822101c7e78ca51fa10cf678e832984d63f4a171c5a3016209f46aa8fce84fb105472a426f8ae2141a135c17102ea3d94077853e8107205c0418283050e3e3c1718fbc847f2ee472a42318cf643b2069c74501a614d425f420f88fa035425387b523061c1472942059952329c36b41e9824241420b5c1a504ce361a0b0c55d14e617647b8415d8b5616bc247861e82a30eec24a40cd8d261aaa04ec4d70f89004e334860b00262a4c2b983cf0d6a19a4330871d14ce10c48708151181e122c20485a90c2a09f2009c6bf0c1602740098571054211da009c09d0d8219b433486610cd6182c51883cd019a0afc0098436819b01dc35a812301160a7405387810c6e09f43b0809a813b19a406686c10d6a01d4305815d057a027438a8123086d057635f860b0ae211dc0ae808b00ea1a7430586bf0ae22a34141846d02c2081435a90e1230210c45e4826f0f02303c06d875b04fa11f40fe848b03ea114419381b3093d058603a816a82bb07a403a869d0c160574045828302c21ad435f857108da4384218816b040a46043c08bc904de11441fa8c0f0eb60c9c23e86fe840b0d7c13e416b8d3a1e9a0b0c6bf0ae211b434e816b047e05846c841e98e561cc20b5c6b505d212ca0b0c6b50d7e15c423690e10cd2198430785b302d50576060815d0062280c0e4809a82bb182c35f8571151a01d43608d7b02ba1a740b081e907360bec5038ff502d7184c0b541e98ae21a740b086bf02da18842368431076207a404d86b50a4d07a605f86bf0d6e114c2998547038e33cc607878108a2340c3b2873107ea11f406b8c7082c306f404d415d8ae21afc305847680eb1a0c1a8809302c244c453580ef00ea2c9c4578b851dee289c0608c9680eb0584898835114d603bc03a85b7046607a203ac2050d760584898835114d603bc03a80930d0605746bd83cd088a15241dc833d1c5a458a0aec16122620d4453580ef00ea05740c4820f16fe22fc13883cd006a09d4135420f83120b5c1a8816114d6081435d868302c6142c663420582c244c41a88a6b01de01d40ae8663019a0814118885504e21a841e6803504ea083c6b1814111a20c8c538426ba3e6444a118c20502c244c41a88a6b01de01d40498d7b079a11142a482311c5a444a118c16122620d4453580ef1e3e081633180cd02c244c41a88a6b01de16dc0f4c2311bfd05860ae80930a420d4430581db16fe213491d81e9079a09ac0d28e67046235ec0af8161040a398c061919507a109ae305884d079a14840f4811102ba35ec73342059cf21114461415d82ba09ac2b8884c83ef1adc716911482bb0814290868301260d4430585b7031207948988a6b01de07dc45f8579079e0f3450f80351a621a241c4827502ba444c716923a82bb057427a880884d709ac102c079040909ae0f2826a817302e408091e50ed2442c3ba878906ea0ca205cc52101260d4489881a5039a02e2267c601099d0cae0a7832a8a1b0d64049850d0f12442c3bb91e51c722d7a286c50d23fa07341758a6b0312052466f476d8cfa1db2609c7c11d0d218e190886297f703446514a318d0615e435e8674938f15c41ea48dd8a121122444c67b1dd918d627b85268bef08dc1c18d268867356c11a438387062fec51643838456271a17dc2fb003e1ad4018803308660e0c21b443385f628c435a801f006200cc1c1d0e111121d9217dc0330c6a0bec2fb8c2911b90bee35b80310066) (ReplayFast.packedGroup 6 0x32e208ec4571ddd00467eb81bd025a3f3c0298043001e0ea4210848d1fb2395401080d5018a0b045178f6501de060c6928c8904ee00d2000c0ab1faa010c1ff800100221c0453d8e5480231e6c11683e700220472069c0d9001e01cc89d849708a611947e9807108f6129c3da87b30e0a10fc4068be7000e3e3c21e869d0542475c7e0876101a63f320ebc0ab03ae0512040c0d900722ee43818707233a1d2c040917b18b6114c1ab41d781da20147eb412d825a3f5a0e8ce550e0a3692096c0eb0157010c0968e551e8202ac7e8841f1f9e369438087911fae075c0e88f6483af12340ca81c30b3e3f4a0e8cda502cf1c0408cc22d185902ae09b8f79025a3d040d68e5500b2036402183ff1a6611f434a84cb1fae02ac2128fd90042059c7b2806d031a1c3c39a918702323f040e88eef007205d4040845d17b245ec84b4119801e04641638fdb0ec23f320e8ce5500b204dc7bc812d1e8206b406c80431fae02ac21281671eca01b423e83ff031a461c16080f0831b3f641ef8e5523061c145dc80671dde001c4b28255103e15fc16e91ec82cf3f6472a804307fe06540e18fd302ce1c145dc8eef12ca09540c5869c82cf00840078b5505820314248808a815704b47a081371ef239547eb804309a60ffc0078fcf1b4a1c04381822d233a02ac7778c2d1eca062c0b3819522761c4c24b40f3801e114c22d84971ddd03c68f68254808703c402181371ef1010e07880f3025a3d040d68c3d1caa010c7e784d304fa3694380822d031a169c5ef418d9f9e3694381919d0e021e4477780ab1fa2301c5a28fd31fb6184c66b40f39caa010c7e7817101e6248477740f384fa05c40c58f6500da06ac06c800f1caa016401f8da516b61c0438383710e96074c24c87a505820bc41848fc081e3010c7e78fd701d7149c27b8e551b4a1c043c8836f1fa6122411489df0a5d010e7eb80431faa03c47e883bb0202101c56984c9098e131472a8f4101aa04a40e38f790a5e14d4244849116e624747e98fdb09820e9c3dc907d0c2e186c36f81af1c4d010e0758453026e3de40968f41035a395427a80f10b463f5c0218837075a0ebc1d588e91aae070c29784911fb63abc30a40439fa2034427a818d0ae2174c7c78be70e021c0c382879b233a03cc7e990cd032a3bbc0218f6481e72d545de861901e503ae72a81371ef203440968f4109ea134c0788fd100be014c1dd81011a6a34dc550839f07563f4c03884810b461a5426684cb1fae0f1426187b90f9a06344e386a31f1e0e3401e8be7061a1c0438186550f361e440fd881f0dda154c07584fd088106367ec863f0c663f048af8fda81e704847ed40f180a634d469b8c5f031a2f7488e8559118e1a4c2498f00810f03cc07883a91a6a34dc043418d80a60ea41eb8c5f0a42259c088805318be0ea41eb803502d201d40c689230b1a3e3c7ea800f060a030c68b8ddb13da088c10b418d8752003c6588965060a030c16e818c82d31ff47eb415781a20164036800f1f1e163412e80e51f823f6c182847f05821cb207eccbd1fad03ee6d287090f0a391c071cc071fa5035e6d284550746410438140c78c323f6a045c6331fb502262b88922810f163c1fc405182623d02022c47f1fb622ac7eb400f9fae022c17180c700a23de4071800f1f9e39546d2803f0e021c0c383816f233a1d2c07d8f65010e01145ad81d31dde14cc06f90db1f8213dc1b981551f9a03ac06b408781123bbc0288f7901f63d940b98f1d011603c40438bde81f7003c7e78e551b4a1c043c88087011602b407d8169120e0ca2044c00f1f9e014472a8da50e021e440438f79011602b40ba81d71eca3f4c07d816909ee0dba043c0871eca05c40078fcf011601447bc80e305c6031c72a8da5007e2484380870716b63bbc0b7874b01be074c7e0853306e6436c7e684f71a5605540758f40810f05c40078fcf011601447bc80e30ce2199c33980c7015e34d472a80591b4a24843828eef01be0ee404380891f8209e492a8fbd1fa611ec161400f801e3952071c1af035a3f3406bcd2b1e81003e0288f79016202b402c81571e8206b40078fd50a6a035c7e883a921aa10840e887010e0e1c243a58785128e038c7e980fd03af05e413540e3818e01c423d82c90f49035e2648694801f01447bc81571e8206b402c808b018e1ff47e8847d01c6037c0278fc103ae1c141618fbd042a035c038806d1fa63d9407d800e81af022c0288f790ffa3f4407180df1f8201640ab8f41035a11f4063804f03ae1c141618fbd01ae0cdc7e641d78116248c0e8820b22b9035e0288f790ffa3f4407180df1f8211f40ab8f41035a01641b980d70e8a127c0eb4157811602b4054c0f7024d01460288fcf015202c405787f91f8202b43f48eef1caa08e4229815684730b8c11c4051815202c405787f91f8202b43f48eef1caa022c333867305c6031c69a8d3708b60a1c7b28921102e05dc141828b1e3a3e3c078805111ae32141cf856310b90a1e05680af01621fa4777845b01521fe47e08e5505c60a1c40b432989ee0d7a143c08b0ce2199c33980af1a6a0a0c143832886bf0dbc7e9432984f23ef20e8ce5505c62ee407eceef01be2592045c1d11dde037c7e0837506523f4423e81d11dde022c7ea8e5501ba3de406f8fc11fae0b8c07e880d0006034c6248fcc81a7)) (q (ReplayFast.packedGroup 6 0x39546d287030f2a07fc7e8804b01d5007e014801f154500a65c88fcf0912001c78e80291eca03a40208eef1faa003c04b8171193a1c7c0b782ed09ee055404f84031ca900a67eb808702e200a2043cfd500823bbc7eb84890a12497c7e780071e3a021c7a080e7193a1c7c3cd87db1bbe3f42043cfd701ea2012040c179000901060038f1d00823d940bb8004808300140b88fd70053142448380310ead00160038f1d000a039c7a080e90105001606980071e3a01040028fd500520eac0408e55015620cc2298283010e028402a823d07ae15c42164087800e3c7402080051faa00a40408e55010e02aa050c28300f6003c491919f1cd1020620380a11fa100a60028fd5000e3c740208fd308ae395420d80aa800b034c0038f1d008239540028fd308ae02ac0b485a2800b395426980d3019e001c78e804100f6038c7e885a3000a02ac380870302de42f408680811ef212847eb8007019e01ec0718fd1000a1c243c2847d075601e429e8029032a028a040c0071e3a0104055845d01a60eec0408fd70a6606547f884e91ec9028e27b80a31ec9038e20f8c068147001c78e817701d21c04381816f233a028c0aa40d39caa24847e740a3800e3c740bb800f03663f5c7e68489102a1fbc10b405b80b60ea406990d50182028c0108fd88147016c1d480d3180e3f4c0718b451fb6447486a848d0186003c69a8d370c6e3f0407280a307aa319c2e98bb0814714740518c8a81cb0ea4027916107ae14741bf830881c7114c22b83d7009e3bba069ce5501aa001c78e803b07fe10840338fd90e0e1d2c06980218042003c31f86331f820ae47ed40d38a663f5c064c0071e3a071c0de81c31e823de47b281730c5d021e2298ee680b7012c7e785331caa01340438fd2809b36946568e4680973f3c2998e551b4a03ec384842f0f0a391c7e983b1090e2e842ca8fdb08fe112c41d4007809a001c7e7804b1e8203b40798e5500b60322041d1591ec9012e72a804b01063f440038fcf1a6a34dc08c847f076a3f6a025c11701a6012c0a240d3800e3f3c02680f31caa016c6968eee81932f7c7774083800e3f3c23e81191ca9001e0038fd100963f54026800f080e03243da870501063f4c11f8465092d03260038fd101a6012c7ea840708fa00042998e5501aa03c406484a71dde3f4c2298bb90e0e1d2c3e58c6709d613247eb8f4111ba04a47b28c5b1ef1034e0258fd5080e11f41d58fd301061ed472a80c9800214cc06a80f1023a129a041c04b1faa101c02680010a66460c38286f109923f5c7a08e5502522ee47bc80d31ddd00a6244844924be114c77780cf094d001e72a80071dde00a41d4800100b6114c22b8fd300f2121c29580831fb618cc65a8fd88107003c0728fd90c7e3f0416e80c503c247ca02dc04b1faa106c5dc87090f0a1c1c3a58703233a032402680010a66129c23f847b1fae3f6c7e9890700f2020c7b28fc118b601147bc400780963f54026800f2276125c23284531fa611ec72a80d5083603c43da87b30e0a10fc5f380671f1e001c34e82a1087a25940728e5a80530ea402680010a66003c07680ef1e823d9402d806d036200a4777849701c603f2078c04d001e125c0258fd5000214cc06a841b03ad038e2328fd308f60ffc2108e551fb203540eb87b10f4a0b040788892805303b47a080ef1eca06c4036805b00520ea40078d351a6e03f41ff84211caa3f640648bb903f61c040ba8f791fae06f424683b5018a3f6c1608cf4809700040c6804b0326038c7e780530752317c550851d0c12322a071c193031a395408c847b01c5012e000800f009a125c28e913b031a012c389808789de301a025c1d1009a012c0c683a9083e2f7488e80871c9d0746000800f009a44ec69a8d3703a63f5a0c6c00f0002013472a85331a6e3f440c985a308fa035408c8fcf03a2114c10784a70afa1ed4382818d17722f9c7778f8f227611ac28e8571056239342ef41d38a7214ec15941d182323f3c06a804d000214cc0078d5115423bbc1d58bb91fa61c2422b8e64832713bc0004119809a000429980f31b4a32b441d404d800214cc0b881191dde064c0c58f791eca06ac0268fcf01b2074c0e8874882af13dc870404d82323bbc0c98f7903163d940d5806d02e2000429980d903a61d243a687050f0a055c7e8805f08fa328c72a85a317ce075c1778f8f009a3f020abce5502323bbc0c98f7903163d940d580010a6605c406c81d30e9a1e143a487050332147c0078d3702ae2f9c7c78c4d1c9a075c02689650842343a0ebc45308ca0cf425341578752046477781931ef2062c7b281ab000214cc0b880d903a61d2c0cc804b00e60ffc20e8fd9154232c40438a6b02ae00d208cc0010a3e05c4299807b03ae3f3c72a81191ef202041ff82150b461b141d48c8b154102060408fd6842f3ef45f28fc0842b147c2a592430ffa168a08cc17103063d941fa81191caa0324385870122f62ee47e9820b87fe301c2d141fb836200e420e80ab1772114c22b87011fa605bc5ec84f71bde022a0ebc17112423952096c1e71ef102ae5dc80c91a11010e53b8a82802308a40a24001825a3f3c02181d702523d04000847d08f63f447e9842100f23f6402283b680033f5c0eb80ab1faa00042648fd1091a08a2000c1d7025a3f3c02980111fa200040d88f650306) (q (ReplayFast.packedGroup 6 0x182c1a48add02ae2b6a0b5c67f216105a633f8887044638120b3c075135a2734553829115b505962fa8ada82af38545d48ad882ab0c445c6415387ca2b4a07ec2f901f904b6372832116f904ae37291d08253182c15e411d8bb220ba08cce710d5239fa085c6b706963934013410387863862066c5d3019903f635c878f06f607345d940fb8a3a23e207ac2df224a0ada079c981063d03c6083876c81db0ef456940eb925a15d2074c4ef0f6d039633e8c4481c7135c81f40d7854e004c43d40d38ab615e2068ce1f1d01033e2bf838a8193094c75c40c787063452051c3611c15028633e867f1475027e34784ab09aa19f485d80a5105a31148cd81af01b21f2423f82d51ade134204bc6831a41025678c8f2104a63822045c3630bfa17cc5218af51602379426c8dc113223c5c0808093180644c40f38b12810f14841a8809302d616da041c6171325020628e8e4c80f33a3c12b900680cb256c747405f8bea202a028c5cf11bd0106210911c802b013c2e2804f00a20054020832313de08dc1818f9b1efa29f41bd87890f16442c40e869b0c9a1a2c02f810106362a2202fc2371f363c9c02f89bf09c61ca202fc1e702a61ca40838a88808301042f183ff0bb600544f7804f06060c8c2be82371f3639c401e880d04a61c04002879b0b2e16748038ffd00be1212020c9ef00a20c0c020405f89b21ca200ac9ef00a20c0c00a85db00830c8c80240158afa017c4f78051009e0c0c19190052002178c34f881b140a13bc4df8729181217d430082251382220c4428a1b00823ccc10e868b09560c5c0818811074a005202fc9ef009e014411b83031f3628747d28fa307fe04ec21284231eea390c7cf8fa101b2302422c8b5080a3173c027c30313ea08dc1c183231f3501162e489ae808328b450d84e300432104399401f8da61b144a783be801f37e472f4007815e0b7409540059fae007c7bc80051f9e003c02284211fb206f4010400580823f5402283ff000e3c7472a803b000a3f4c25c80d6808301141ff8e55001e00147e98423083e3f647e780d508aa0e8c0204045800a3f4c0278fcf1caa369402687030a6601147eb404f801e0ea407e400f8b46017c0028fd3001e3f4437887a30e120142007cfd101023f54027801f1ef201940438e55081a001c78e803b001e06e40f98fd7000a3f4c2408d3700f203540418fcf00ce137426a8703233a049c8ac801b1eca35ac7778c8708d23f843448afa810f3f440408fd500ca00147e984810a66101c72a8083803e3de40028fd3000e3c7401d80d5009a019c7e787090f0a129c2298457190e3bba040c01f1ef204c4027406580ca007c7bc804f0372001492791590102146c28940818a4e3f5a032c01f0259016e19d8a0e809f3d047e880051fa6001c78e8e550076013c2d1805b0de1013e72a804f1e823f442648fd71faa168c00f8f790a7a06f40038f1d007600147e98fd1074e120406a80670e021e6c3c88bbd19da019421e4079803e3de40de80051fa612046d280d50e0235043c88cd706de019630884f709763f6a027c04f1e81016e3d087a321a61c240328a16809f114c0028fd3003e3de422b84551dde3f3c027837d1eca016c02fc0d51ca9016e0038f1d1caa168c01d816700cd01460038f1d13f63952025c7990e4901260fc82ce803f3f5c00f85a3000e3c7472a803b01a2019c380822d00921bdc7a040499fae0124777801f1fa2001c78e8e55007603440338701038e012c0d58082809701cc0028fd309020e9c3cd83e900be01c400787a50582031424880c68093001c0408f1c808b10fc31a836e803f073400f40418b92217200fc05b091a007a014cbb50a4d007e003813d038e14ba002c0071e3a007c7bc800501023bba002cfd7000a3f4400f8f79000e3c746038ddf07fe3d9472a8157109d001600f8f790052114c0038f1d000a3f3c69980451eca01b407481ab02e601240258fd7008201e400782c1018a07247e682cd058e3f0414e809504f5012e0038f1d003e3de40228f6502e606ac074806d1fae0104014846708a600147e78079001e34cc42681a10696012416080c503923f3416a82cd0dde3f6a024c40108fa0e8402f80d900921e948c3914f0e3e1e4c8c1810b078e056411084a8808b01047eb81c30a1214c2020c4891fad00a600f8f79000a3f3c06c802908f2121c2458fd11fb6395430b8d4080533f5c00f8f79000e3c7410580291fa214ac92a84f71eca213c72a40299caa11f40028fcf0742017c1058fd7003e3de406c80071e3a01242188d331b4a3504380879b02de32cc34880290a6606547b2806d01d206ac0b9883502aa1c643759077095e0c3c2aa8812805300147e78da50e0e1d2c23e805f1fae007c7bc80d900f2001c78e800f0192031416080291eca1424176402980da06ac0b98bfa803f003c00f82d31fad007e03c801f00523f442438c07084604c47a080051f9e39546d28705017e395406a8059001e01047e681b5009601141ae8df11f79012e1db8fd880833f64174808a8053007c028847d003e00147e78e551b4a1c1406a8059001e3f5c29e819505a63d94160806d0362461a002c01f000e3c740148eef000a05e40bb8f791eca05947eb40298052007c86684251fb2122c045402988ca3cd200fcfd7000e3c740208eef1faa007c22984651f9e) (ReplayFast.packedGroup 6 0x86c0b5809503ae17d457c41d7a22e1f8c5c041d3869a0e5c14c8e0a82d71efc3e187f10ee6491c4b540a596262bd426b80a5060e180457381cb13b1045e1ff8116812b135c88440018dca42ac2c1816b000202542ec81d3170e160465f8d8d1bed074e25186e52156160c04a85d915b102560e981030dca42ac2da8583163608ac2fe8e98800300040e981030dca42ac2da8583012a17644ed83bb05362c6a04ac16b0b062c5437290ab0b0617742b181d309460202000c34d02d61b9435786610b061a04095809503ae07849288f05115e149c5ee8823000107863728c3d03ca3b520ebc09503ae1d4c0a341d782d6040c78281d6812b1b94855834d0b0604ac0b581030bb215c40f081e71e0a149c04a41e7a1ce051a0f0c1e10a4e00020f0c6e5170a3c146e9400180023eb41298e8a83af149c797416b8b06075c2ff816b15d1075e49f81d30dca42ac2c181d70bb22bdc58184ab13263c0c56c416b83e214740b541d783a6040c37290ab0b6a075c1158e9883af160c58d41d38b0629120dcc1f10dca151436a8ed4825730744188396822f160c37287112155040e0eb81e10256079c083898b0206074c4c741038256075c0f381070dca262c2558583010607843578101215607c491f81170206054c2ec808109ae1792081c6850206261c18e81cb130a06e44b741e783c2040437290ab1d8207420f0c1d70b062bdc083812b1325075e2c186e50d5e04045228617147a42ac34281d70bb2290c2c5884a83af28dc2518ec1148104ae1a7812b03ca3aea0e9c617094612843ae83e483a32bcc0e8875d15e907462ec84a315a1054e52181071321053e17d8a0280a307440a785fd00a1053e0e884d9029e054c5e541d1829e1714580414f98ce173c0a784d909be07445bb8a071c0e21aa0e8c14f02a717d4028414f95de3aac2728ad30e4e050208ec25d1f51039625080e502a6047407281d10bfa2fb40a7863108c10746444893712aa027c5e0411d823a19ec2fe868f188a04b63098737148d0476072811d03ae1a3c096815317962e9c2558ded16c63c141b18cd1148d054e34785f50c262224622412d9802153c5028a0a81cb04742b18609025a0ffc1e78a0702a617640908de70cde03940e8861707ca2be430b85190a6617d486781e11831074628c85d91bce15343378a0702420f3c304868f0a660744425883d03a617d48a587e303c310c46ea83850051074e5e78ded105e2d920e8ca0708710396096811d140e1a3c0e880e5029e10e423040e597e22efc2fa861301c907462998527023a04b4503812107fe158c30b8e111baa20f483e882b0f9e17d45b083e51781054e08e812d140e0ffc2b181d71646185c1f281d715f504b6251812d107a38cc56d412d823a04b41ac81d722161f3c5b08153221a2ae43008b4316e22de478289f882a71f3c5b087fb023a04b40eb832503a2292a096c1d70d1e476c41e884322161ddc3fd832b0fc204b454a85ed0946054c52781d194d2298437283211e0a2df44dc8a4704d229920a9cb5f02e64792096d1db108a1e3c41e832b03ae135426d8dc7168629745b88b79221a3c1430089f8823b04b40a9811c825b078409681d303a2218c57441d1864a1a3c0e885890dbd074641e884518f21e3c6e38b4a825b128c52d873715ad04760f08171023a04b42518b40825b04b40e8411d83c2074c0f38b99023a37b45a641e783c21a3c56f81f700de01b44f08863120107860eb893303c2079c0e98b23173a07de34784d503ee20f436d8631013d07de3dd90c51e7617cc46541e783ae14cc5b641e183ae24cc75e809f1739075e54089a483a70ffc30b8e110eba20fc40e873307ca2e741ff86170eba384441e83e5108a1e3c19281d3168e2e5c1ac81cf0bb20de41b3863d0c7e367c3f141d3823a2e5a0e8c1d109462dac708883d2216296c55c8b6683a3128c4cd41c786a21b4485941bd9526189a0dcc605045d06ce34985108363135462e41ab820e08ac18f833518261dc202bc6c51472015a055c0390155028e46080a283431ad40fb419590420ad20c9c6b71ea105e61d884870b0a30d206bc65902da1af436086bf0d76253421982a91452070435a91ff0476035c537416f8c0236720b5c6e309e21edc2a2416789e224fa095c3210255059635a82fb089d055e33c8e5680271aec0094153839e1c6a085c34b067d020656b81570b6a0204567810b15ba47bc40e816a821717fc33f85d315b21a3454c40818b6a2b5c33f810b02ca174c56c861702a627340408abb05f2017c56d4153930a18041118e1315a102063728ad70c12114c1a6801301022b540a98ad082cb042c4c285b515ba47bc40d910b0f76059410d8ecd07763bc45684165930a05bc18f410b80ea273411185210c12059c55d8537154e05040858adc82af055c568817902ca059e03a89cd0c02088c0b3852915b9059e372816682cb26140b2818c82f3055c568816502f226140c6c1071c261db410d83bb0af505e60ab8abb02ca0be430480750a42273418182230a6e2a9c0bc85590282042c2b78eea82f30d2c03a8abb11721824549867f01d615d443b921d236a0cfa0abcacf02ae26142ff922d15ba256456784a115a9055e0ab816f820e2b420abcacf0bfe19fc40787f70fca43cc3f1883d23ca0c7c7b18169154e086c18689cd18ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1df43a087ad148d0026473805301da0d24072815b00d200244ae851702fa3932004c34911ce014c076807100de17d480c8613100620043fb87fb0e861ebc40388bd000621b4371851710f61ba443740038bea0034004800300da01c4035806f08be435c1ee8ccd02fe12741e4804b021d01a60af85f5094201a4430415f894224c2034c07100de35dc39f87430fee01a20adc0e50692002c48989010016014c2fc88e701da01c430984a1121e1b8c28b887b12122444347855122950396005807100de039448985f520321fdc1ee889081cb0274473851900a603b41a4860d1c9a014c038806f01ca1cbc80c40e590e225740e78d770e721d0483e878d13661b6a04ec06f0c86192447086130aad023e2fa890280a7014c473405b8cfa37aa029c00b00b6014c01388b300a621e4456835900da01bc196877b033e01ac0b740698be2191435c405381ca01ac0388053011e3c3a029c05300d60394037808f1de9014e029806902da023c072806d00d63b92047c0690a4d014e03480e5013a068404783d300a5023e0ad81db152d014e072806d00d63b9404e8053067617a41e840539dc6057c072809d06a21a045e88243109a37fc047805300ad0686121923a813b01a40fb88ce80d303941a8806900da01ac037851b013a058c0ec8b9303463b6c13a8273034212d40f18113088e432a0d0c51b06a2058c0d1844303c5027604e80751112027403a81a100da01bc4b188fb05e6291a0d0c07100de336a04ec51b01ca0d44036806b00de06840fd809d1db606ec76f84a103cd02760d0809d03f701b4037892f15622bcc2ff90b50cfa32aa0fcc8eb10e622420fbc071094224ac49e893081cb233c04980e483cf0d6447741a180da01bc48088eb0bfe0cbc44840e5894222f204ec4a100da01c403789011262406449e880312561dfc0b190b511dd016e04e805b06a203920b6ce2d1cc6444a02dc07100d601bc35b86b50c42016c636816d18f5016e310894d0d6a1adc04981a100b60a0405380c305d90686310807100de35746fe8d5e813b1b8c038806b00de027431091d518da35748998dfd24850276005855f013a224443a81e711350276278809d01c9063e06689ee813b1b8c035806f069621e404e88f111da23cc26b818f0d26033435588f70b6a0f0414a409d8dc601ac03788730ef21dec3e3819f10fe0684484891111fe241404e80cd11b10686035806f0341063e1a588ed11e601b403588d91d4a0f8c785818f1ee5079e33e81e180d601bc0b78601210d0686439877b033e05ba005c00b11ce064e278800082db398c0d040ed82da1882072c17d1199002e07288cf11ce05f407688a1000224ec2798919128a0c84372868100d601bc293849b199624ac3be884310e6476c47a8355068e405c1cb8e2110d2041c0058f2481db00040be84f30642134c372868100da01c403581930fae1d0c3bf81e110e6079c0fb893918163664076901710cd07de19086e5000213cc0c987d70efe21cc0f383470f9e1f74269806d1d461b820f0c1930fa21f1c3de889f112a226c257905b013a078445241e783261f443e387bd11e223cc47684ad20b6027447b81e196fa23620c9c06d00e2359483b893881cb01b403588e70d021b9400080e503c229042798949123a2bcc0be81931c3a1464436892f1b3243f453a41e181ca0004372868103c205f40c98e1d0a322184279849b10bd07861a3800109a61b940be81930a32078433f81e7124e0c8449c8d710bf225020f3c00109a601b403581071b321cf43de84c30fce13cc076c0ed12510786000889709e6126c44a40e58dca1a0407281e111e2223c036806b186205f470e885a83c318042ff887d1e0a23ba072c6e50d02079c0be8e1d03c2039452041e180da01ac03788730efa1d046cc886d09420cbc30081e083cf01c403781e703ee1b9434080e483ef21cc3bd87f7203225020f3c07100de29040f3895c81cb17bc44f8e1d01ca214a0f3c87321c61dea0f0c8611e0a21420ebc5272099074691582be839700d443b8d588193032403241b99dc6009a0b5cc9919361b5a08bca591a3d000619080008207081c16540e3849a030c41c40bb80ba2f1a052c24f121a307472040958a5a44745c54001812a000437290ab147a029452185d9146e384441f87c7013a28ea052c75d0001025604a80010dca160c85580a50176158c2ec8081223a05ac1f180e303a102960dc81f10f6d025633f800102061b9435786630b0642ac05d85630bb2020408b809507c6128c05286d3069e15e4630911b07f23cb208bc6e5215602ec2ec80010c2e040c2da86af0ac6020408b849d15c1045e33186090af2086c08b89d3039605ae2518afe822f16c410f40bb8dca42ac35786630cce199434090a50002185c33f86e5215616d40f080bb069a045a05dc6e5000202ec0f083ff0c2e19fc08190ab0b6a1abc0eb831f0ede1bec10f816b13b1075e372800101760ffc33f86af17f205ae0b581d683c319fc00081030bfa075c1a68bf90ffd02ee58084630456274c1a680ba83af000430b86e5215616d4357868503ad05ae30b85fd0bfe2b9c0e58af507ca2c4a08bcefd13b1029600086170dca42ac2da86af0d0a075c2f98601141228cc28e89d6812b1b9435781030002128c08b80a507c6185c33f90ab0b6a1a14331834d04e2) (ReplayFast.packedGroup 6 0x1a041918d7d008e0cfc0a088d0808b0e3c61b81e5070e0e3c1ff86cd0d06197c36786c30d96011468a8a8b046e208c0e986f918e60a0c0db816b106605dc669404583e20e3c01086810052362459584231b02360c23e80d504a6350437a800480531a0c340804314be08ac2928be280430ffc0148021008a037c216842b09a6013c341865b0cae1b3c34086cb171e083c12285af17d5013e1dd80df016202b4341868105fe08542fd83830416309c6328d1906162fac5dc847d0afa1c043cd83e907da12c47b64045808a0084014804f04160bf402881750c563f1a028c02104160bf40148051049a3f1c2488dd080a30084014865b0cae16bc0ff404f80521a0c32d86570d022fac2d78fc7009e12440288d2316d22cca028c261189d013e01486810d062fac7e38045004203bc17e862a808b087c010c0290042050434386830e4e1bcc909402180420eec21540218d0e1a0c2e2852521fe206c3dd8045009e1a0c2e285250d0e43fc40d87bb008a0084580404f8d0617145db82010c1e3f1c70340458d062bcc79d8bda80530ffc36686cf0d861b2c32e804500a2173c6c78dcd027613bc20f81390266341c6298dad040a330c01f81ad171e0dc45ad81731ba2338c2468ddf0051011602786cd010e3b0c02240878d061a041f9821c808b013c05580ef05fa05d40e486830d020c2c897817501de0bf4062854f0cb6195c32f86cf0c5616ac10182df1db22cec18790471c6200b40808bbb008a19dc34086830a9e44bc35c877f06161b3c04389c5044a10d408486028393031432d86570c5616ac6ec822f03923742117c6810cbe1b3c6d082df1db23584110832719c6070c6e842218c262cfa0bac6830d020872077c6830cb6195c34091fb09f20c14105800717d502ae1ff86830d0202b405880e101be0bfc10a83830416309c6738c6517d60fc40558ee7044a115c68e40ab98ca2ee4381919d0d96114c23780ab066605c40ba8c8d199203bc5ee404f87fe1a0c34086cb19fa087c06f89a104423b9c1d8845308de0eec6aa804f045e0a0c6298817190108be3408683009e153c897830b050603c463e85c91631088636686cb08e61a04341804f0506088411286830d0212842e48bf6844b1a0c3408e3a8443314c6e28d051901087e67e91f30d06196c32b8681018a001c10ecbeb03fd085e3418681008614945c1843a842b1a0c78a88b1046d031e3418681046e031a107c68106461a0c11b8bf91a29082e34186810bed07fe340812108ea37620fdc6831e2507e63098bfc80471a0c11b802283ef0d6462c41b58a3e06d20f4c67f1df506d635b81b4810328dc39b808083cf228c412884483c70d4428641e19306041c51a41df8b9e138c79b88ba83bb26dc3aa896c8177139405d41d98c0217d44f141d79c26262a037c8c500de0a1477c41bf984a2aa200bc34912be33e400b83128103020451b41bb84da1c8a0dcc01318cd06d61a58e4c8343174c34989ba80db3d8c329876a801f01b4007419f8bea28520bfd10b23ca04042908777069e3c6c53f81ed08ca3c1c1ec40138a3a004c04b417d89462bca0b7c683198102ee2738af28007000c05d409f8006027a0b6c0031cb9057e001862282b7000c3d241378922091a098cb29156104ae2ed809d0bb904a619d81be821f2df43628ba882173b8415f40ed97d2269c79b8bc081cb06e444e409d89e60002047c1191cf501c630081cf0bc101be46285a105123e6a036c06d04ae098c7f6406d96624082035c0bf024d01a6034834d0dca3bcc0958005024220bc03585d10c2901ae12d8e8e80d33b7433380011de61b941a68069026245641ce8399106207146fa856b04a901a6417912b1dba199c3328ef30dca0d34034839d073204f403581d703d23c1412486151ba62f82035cec5209901a60008f55026e3cc40738e8d03be44ac76e81d70a2a03540018f551de61b941a6812b00d200141c388b1206211e416881b50c0d01a61a686e51de604ac4b2405b85c201dc40a8b5680a70d34094400d83da147c3738bd703ba247a005c09314fd0026186810a8007000c004809d2421002640d800b000617144b180091036002c523881b00a61cec036806b0bfe00343d6887080a720746108002801b01d4498400b8bea2834001400990f2180440d87631b45000e001800b1165000e004800310f10026445867f03c1000e006800300d20024579895100da01c40358d650fae1d0c6cc8a4080070024036807100de016c40087d51102000c047800900e201bc66689528007002403488e70dc6016c40087d511021ebc401877f0e861fdc02980ed001601b403780e5121642d400188f512560d2478840e58012016c40087d511021f6403680710a02191c2fa882a80b70024038806f00b64064440405b80e201bc3e6805b203208c44b1405b8fae1dfc3e688e70dc6014c076800b00da01bc4238913216a23ec1a48f111262016c4a0406980a601c403780690fa61fdc80c887080d30024029886900da01c42818866801b014c42b800900da01c40068d770e721f3427f88c8801b0024005806d00e201ac448890b09fe1f5c3a1800c809719ec156400d9b322412004c009001a01c4037901910061dfc025800b03f1012e038806f2032200c3bf806d216a22b2006c00b0012014c036806b00de21c447d8913216a)) (q (ReplayFast.packedGroup 6 0x17d42ff8ba2809b00ac561804d008e013e2fa8bf2809b01342fe85f517d901364c68a3f008613c40668b0d03ce2aba024c3c10101011e0158140808b17d40364043931a00ac51f8ac3161219fc3aa87891d9e2c3a01fc00301f500f61158318806f1cdc548402b80562c4401b803d007e25f453c8c670026077c520403f98ce00f401b80130b9e1a1c3af85f501d900f62e789d50c0200ac63f8d0c806f1714585402b800213c45848029813a00962518080804710b421789a307de0f6a00cc411010100560a98af4800700ac00c857d0046000c34186cf0d021b2c0128237057600dc01e8c2b186e30bc02e802918a6178c00a80430776036c1ef847d02b210a48c1813302760b0c60d81ad184500561ff8c530d06189c61f8bff084a2f1463a8c431896311c22983a7177a00548c18c1b0f6a04bc4f98c22807b1b2c00186cf0d0608dc5c6801d0576189c411868101aa098c12b8d4b0bc60ffc6a5857d007a34ec6d287010f36056469f85950c6e353a01ec68319622f1463a8d3f1a86024c67781150f4600f4647403780561b2c00186cf0d06008c0128237171a007415d8627104600642be86811866354c69780d5005235d42f183ff006e359c5438bc518ea35b40498cef022a1e8c64a803d8e1227ea01bc03f07fe15f403387010e9e1c8a015c0030d0600ac11b8209243e0a0c6a48055006e30cc637803d1acd00de01582091a92015434182370506487c011803704ae31a469d803d88b6105440b40378056487c1048d4900aa00dc34182370506006401186811856304461f80290079010e62186370b2a315a01ec6371a3e116c6298c570f2e1654621402b8046009601580250086309a012c25d004900ae0018c33008a344200cc02300061a0c34085db17d60064629402380061a0c340803d0bb62fac1278c531aea00ac00186830d9e1b2c1038022807b00f4026804f009a0144024803d0d0608dc02385970055011e3418237008d014601e804d0b3a169431b8dd8809300f40268049009f314c2cb863718ad012601e804d009236ec2cb86371b7d012601e804d0092165c4bd80810856013c0154049850600f42be8683009201446d881590f3a467468f825d1906040c69440518c6e00f2024c04f008f18dc12e8d28807b013400186cf0d9635d42ce8d6900a2011c001857d009a30cc6ba859d1ad2165c6bc805918de01446888ce50d061a041c18c6708a600f40308d67178a35b467782a50f3a354c8c9804880c303546a0403d800630cc01e8d69081602042be8061084a359c1d081590f3a1e5411383c680c3000c6198d69081602042be8429178a35b467783a70f3a10fc5a9843c80b3000c6ba80511a22102c34186cf0d021b2c03d82bf0706319c2298817051e2d72028c0030d061a040278b33020608dc6b3803718de0a0c08b404d800618fc619841d010216d43198d790b4a10ac001804d009f0154599404d84c23442023c2df056d01161298d2e8087095c685402b84ba349a014c00304b609646194023971a08da00ccd7504ae352a00ac683104608dc00186cf0d96132408283eb182a1e846a686f921a6074492c818b183d000e00a801900061a0c34084a518a500660018023180e1b3436580290032322a014c0150006008c60380810d061a041ea8b8b09ea14cc2528dc5009a36b2011c00301021a0c3408023083a178c6dd40238006008620580808033298c23640159b92000e001801900ee00ac0398975239d000e0108003048200542da868105be47d43cf802300522924175865f0d0208ac68a82651a520e043ac8e0b2216309411040298d021a0c58f8023809e48b2001c003002a0084341812a8007000c0108015008a1b3436786c30d021b2c023802301be0bfc76a8b2b08ee319c0634023808a000c04580470d9e00543618399004215f40118d1308f20fcc76a8681165633c461b8d811b0603646a040238d9e1b0c1cc865b0cae051476481371b15000e00a86cd1d8600541c08021008a1a0c32f86cf0d02008c00184210b2a108c0288029008602ac2fe90470b8a2cbc7058a5303f6348a028cc4b1b52366c02c80d51b4a1c1402840038042008c0d48015070215f4022865b0cae16cc307806101460ffc36786c3085238840998003184633dc67d80d50131000e68180031886327c0428cba8007036423e80ad000634ec6a08c2a815b30ec6a08d92800711f406c82d10006057c38087a302b20fa46488c3e81470ffc3408b2b189634046a38d9b1b6e016406a82d108fa057c0ad87a30e0232da030c0210b6a0bac341868109a600a405581510851008e051802300c2196c32b839080c3028c01186830d02018458f4023802a008421183f31162008a030c65b0cae16cc30780210b6a0bac2fe80610c81028e01085b505d61a0c32d86570d02134c01480a30b6610a430783bb092a02ae2928b1881471a0400a83f31162085c583408b802a011401086cd0d06196c32b865f0d0202bc05f80c305ae0b6416e82fd0256028c764836306b6008c2978029008631ac043d0471561011e36686c309de03a42a24015808e0b6434086830d9e1b2c00a88fd048901466808dcf035e05b2027c6830116319a023c0470612268457686810646362a023c2dd0cae196c8f9804500421a0c34085db1d920c8c4044045808a465416d865f0d9e) (q (ReplayFast.packedGroup 6 0x71a0a6c0130326009c009834f0dca0532118c231040908e6009801b0dca0d3c1cc81131c8a04f210fc0130dca0d3c10f839d23f6064c0768df4846332fc016407f80261b9403f422f813a004a10fc0130dca003405541b980260274009819303d5062e70080211e59020604081a3031606e474b4081843e3a7c0408ea884430884112c1a303163a72110ceb70352419a10fc1a90042417a0fdc1fb1d0a07ec0d19042843b058c5b74219808a2fd210bc0130d26174c5be8d3917110856126824b017e1b62109c013040645a408788d4841f386c7428065041b13245814177800a400c12b8e8a80c3004c349806102ee0452105c1fb2085013600281fb009907c652087371355037e92780de81e702fc8824013802603cc33f81f10b96282a104c17d009208220e9c10703a508260a8864e840b40ec0d48e8a84031aa460285d7036e1e0a0ffcb8d040e3b1a0fdc1b900423a320fcc08103523a120f8c5f501e5055e328830d0c9a055a0f6d029035e40aa0f5c0251481078e0bf8e4283bf05fc74241d5807207520ecc2f70e2d034e88d80d283ab05f47f841d38956130206fc0f700a1007e1ce805901be0abc00f41c98b82172458d406787fe019a040c401010106e62048080836f101c04041af880a02020d6c40d010106a620a808083471074040419f881e02020cbc4170101063620c80808317104c040417f883602020bec4e1010105e627b853082ef13dc25b402b8a2600aa0bac523005505ce282802a82c7058c015416d8a3600aa0b5c517005502d629081e2800f02fc05a800682cf0d24189415f8cf612a2082c66d0209056e255868f0fc6435c849883d0fee0c340abc293229a43ba0aac1070fbd05462e380808283109c7258080822f290455889bf208d025604a8080812f10bc04b40fb86920552011ce770045004e0098a4881e7004c59240d38c120f3406940d98c2e07e206bc2df0496307466c40cb984a03ca04dcc251391024617a82f913e1010e17c89ca8027173c0098ddd16b9004e48d80430196024430580130436173c2fa81568123182c009821b0b9e1a1c523869b1036442c0ab831f15f2284408380751329004e6f080128087246c06580430b9e02448f7881b013619e47678a47162e173c8f7881920fa3cdc4d840cb8b9e47bc40d8679166e1f8a04dcaf70b862be204bcb8b010102460a080970122173c8f7881b2216026c5ae81d91bba27dc0cf8e2e8137025c343891b0b9e1adc1a38f1b1d7d025e48d81b902810246048800b0281024662080910102025c3008218812f024448d80750c12147c2e791ef10361a5c0a086e7069e07b406c891513c6291c453817f1c5502460b8891b00ea02440158c39140e10c42e791ef10361f3c0a88d1b1c0d024648d86b50b9e47bc40d910b0c12050478d80fb068e02445a9896e812325dc52389f7133102163068473012211b203fc117005501762e8808080730ef4040400d80160d3c35b86bb0d6a00340f2805c801b0d3c01c81e500fe024c006809a80ff1afc35e86b71c9225340d140398d7e0d3c0f280390d76079435a86b700160d3c02ec39b237a324c04d40398552035c0d1400d8d6a0e4c6de400b82ce056c006800b0072246c1464039801a056c00583d50dce059c0f6851f0a660a0c0b88371094a178c7c38daf03aa02143a3919d00ba3c24065807f00723a7a02ecdaf00ba0abc74f8fb704ba4052006c15b01021b9c907851f0c16025c03a8b8501b2003404682fb07ae37cc3b2415b8a3e3b0a0acc4d70101054e33f882a82a3173c43541458ada014209cc67f111904de6288429010104ce7678de28007000c18a412b8006209a091c00302f1046e00188e4822f000c70e41158006163a084c0031cc1041600187ea81f7000c69840ef8006331a076c00317a103a60018b2681b7000c2cd40d980060b12063c00306c9018e00180628177000c46940af80060832056c00311c502ae00188ae814f000c0cb40a380060e3204cc003118d022e00181ea810b000c86c40778006084a030c0030729017600182b280b3000c36b4051800619d2009c91b18ce004c03a85cf0102014405d8b37181101460018141069e319c29086090b9e0b1469881ed175a19ac33086690cda00ac51883bb143e01440918865127e029c08d87fd1c6a3b147038e510b65014627286fd06d5004e2e7808100a23b4c040891b18ce01440a08b5302fa004c4e84051948e2be42e784e50d322652027c5190055002e001851f03da1b9c1a6860d007e002c4578093152e3b2c4a6823b1c910136821825b1d0900b64ab8080805728fc39b8b0b15e200b4015804f13aa01d457185ff12b20132027c02d005625643008af1009b2c2404f8afc808f16fc040402d962217140168b110b9e47bc40e80470cf237ec3f24047962200ac021c07518cd00b658886872422206483e8b111c522fb2015c047008626a451f867f009a00ac5d287e510561ef43ec8bc301e200b4709830107760ef4328821b17de02042ea8bf308ea17aa01bc49d010100ae0238043135228fc33f802b009a2f0c01b810701e2384c5f781690776086c0c68a210b6a0ddc23a888c8087010c27886e3147e19fc026804f0e6e1f8c5858807019a44b4586404f85f200ae0158ac2809b37ec0238043009a1b8c027404d8006010c02685f303d6) (ReplayFast.packedGroup 6 0x248c0dc86268023003402980b701620304177848d07de00440bb88090286060c0888113006a072c44c81610226014c011805300422e84210884d0ad201ca008c48d05de09c4143829106d2150c2a081b90da2147c0a185690215003600e8005004203840069049023a083a006c011018202c4070801d0042014c0678489085a04dc0dc81730c6a05dc10e816302da00320bbc1f3101105ce1a48c0d04e200fc0cd86671c820d040b98195052505ce00e81de8023038400e802100a6033c1a48c0d002209c4143803f033606e43338e41068205dc09b81b702f205cc14981df8546248a0dbc315032b1d4c66a417784e2066c3338a5302ed0046070801d004200140ef820f0022047612b900281c300740108053019e001417682ef01c20d747208667033609c40ef852f041e067412981b91f5a0aa408e40e185da0384404411d85de0bb41ae8e410cce0c440cd82fb066208ea067c005023a0ac406781b90eba0aca08ecf4f16ea40ac106902c8207033c158902e81e703cc0bc827105ee05ac519407980420482039c92504860b1454e405380820086142823106320bbc01081b7194a0c3a00ec19505be0c9c00e826b05c6066c0818ec6803b065419380730496307441080e3166a085400e8053023a0c8c03c8ed70c2e0ac203cd03300f23d5a193c2ed05de2cf20cac2df032a09ac171819b0d8a1b24122c24503fd0c96523873701b10c6613582850462066c04ac271012901e626482c680cb001403c80650b0e49b2124c2f90491025618c80418082025218cc28503be0c942ca831902fe252a192c30f03bd0476742811d1ff9077e192876703be0a1411882ef0043008478681b6864b077c14282310b2a008481f41dfa0922bb407981df04821d9a191ce3710422f32190c0251629077e0798d7e808306dc010804103be40fa0dbc1b7003205fc74141b7a07206a47444021836e0084744416784860a7c165881519fe059c2dc8016863b09640148b9b133d0c660bf8e70862f0c5c0bf81b71d210c5e749802120a5020e33f8a090fc620f404186da862b09c42a043138cfa19fc03f430f82fe06dc74241179446045a185c029133d0c26138850f0a810c1e65e8136860b18242ee429785360124159424784b2012401c82468003000414b42018002245a009c2010025010e0008042812300040484303800225c207ec0fd00250c0600091de83bb00040ee41b5836a004a00bc001002d078600081e0811f023c009410f821e004a17fc00113d103360668012836706cc00940578002015a17ec9bb0025046608c801282c3058400942fb8002284a17bcf2300250bce00089ee85e32dec00942ab80020aaa177c00119f90bb600091f282cf00040b342e39bb6004a170c57700250b6e0008a0085ab2df400942d380022792168c0010ea10b360008ed0859700042b342c980022582163c00109050b1600085888587000467c42c18002257a15ec95900250ae67368012817b02f400942b78002375a15ac9e700250ace0008dc2856300046d942af80022942156c00114f90a960008b9485432ea4009429f8002192a14ec8a900250a6e0008aaa8533383c00942959c2e004a149ce4d00250a465a78012851f0004706414b8002052a146c00123290a2e85f80128513471c00942878d66004a142cc1700250a06000882884fb00041a9427b89e6004a13cc4f1002509de355801284eb1a9c00942718dc6004a136c6a3002509ae349801284d300044c1426580022b2a130c0011579097600088b484b3000455f424980022d22123c0011695090e000836683e700040f9424180020c2211fc00114ad08f60008a548473174c00942318bae004a117c0011591087e00089ca83cb000451a41c780022b1a0e2c001060506e62ec8012834f1aa400941a18d5a004a0cec6b10025066e3578012832700044db419180022b120c7c6a5002505360008aa4826300046744129802600040c7410980522672077c0291311029e0008ac08147000451a8b9b148902760008dcb146901fe014897880d311ac053406180261a8c2b6809880a700cc43b82751c8100a60058a3b00022afc579867f0eaa1e247678af8801728ec00980010cfe2afc577873715ea068457b8b9b1556002c77d89d08017004c371860b007e022c57c8adf12d205aa000c0130642004c005819303720004269802915e6011458b40298052004a005c0130016014c0c98029131d014e009809d032606e4083802b804a2bca005c1e50015007e346868f16050036339802a8017004c10f800b045e00341ea857100d20532006c013069e1b94005822f073200b400680131de601a477f400d802600b43728e95040a32fc65e84710c4d002e009814d069e1b941ce800d0732002c14e801f0322066c09e81c51a560d146fa400b802608bc10f814d069e1b941ce839902520404088805300160a7c0308f71151d0186009834f0dca0e740a6829f00fe08bc006839905b60004016806904621a8c030867301dd002e009822f043e0534005834f0dca0e641aa81b9057a33840a485930261014e009834f0dca0e640a68129022208bc10f800d01460af40298ce107aa058c19c802d00d201842ee40a380260534000834f0dca0e640948111047208bc10f800d05be0cdc13a82550d46028c084802c8253069c0ce813d0252)))) (q (q (ReplayFast.packedGroup 6 0x265a000c26b04ee09c4000800705860b04315800f04d609dc1388001002a00b400382c105860a0436486c5059a1aec31581050b5616b400b856101ba0afc41180bb005d00ee5208e1303e100b6135827704e2001c16082c3000218ac016800f84d6003a016c02d000e090c135827704e20a04000801513d500b6135827704e2001c16082c3000209ac3158047001f29cc2ac8858800f0014000826b04ee1b2436282cd026a04bc3638f6703b6003c177828d19d6001c16e86710ac215642d6802d030a015c11d80550075011e1598737013900ee13582770d7600be21780da805b069404680fe801f09ac13b86c900021b14138802d030a003c00a82df01ea2864150834322d2086c0618229005e0b2401d900d0c76415a017c047005e41bc7588263203d003e0028135000209ac13b86c90d8a0b34097802d030a023407f809303b63d9c13885ab0b5e123c0fa852f04d609dc36486c5059a03fc0ae83431d8e086c2d5860f04e2003c6ee8b2d173e30943b4907d1095003e01d8047005e003a023d00d0c7e415a01dc087148100b613582770d92000436282bb05be05742ac826b04ee1b2400086c5057e074411d8055028209ac13b86c90d8a000415f81d104760154217802c805f0a6c26a82c6805b09ac13b86c90d8a000415f81d1047601543138271109a00b465e802515e6092401c822520cd0006135827704e207340178af3000219f40c889d70c022d62017c26b04ee09c4017842d07be10bc1dd804707e608a40e6803b02e200a4189804d014e0dec3c4910b0f763bc403889bc80770014135827704e200bc21683df085e0eec02383f3045204d4097803a809b071426a901e808f0bfc347804709aa3152023c2f904b100ee0e28047203e39f47a58f2909aa035401d80e7021a1c8403340479cfa3d2c79480d50076019c380822d023d00be135827704e207140168025000100b6016817f031a39fa016ce7b03464082006c2310b2a003200ec279012d006e03f87370211004613c8271060e1502006c005026e069c0404005800a003413d80110036013401685dd008e022400e402d800a003413d801b009a07ea00dc011001a09ec0028217005a006c2d69165024e3acc040401b800a0034135802d03421aec008827b042e016440281270182006a016c00d000a09ec0168805040a003413d8005005a049c176801104de248a016cc0d001a004413d8217000a03dc07c8eb3022a0076006827b00590046002801105ca052a008c00d04f60014030826b002216442ce8c0d003a493c05f82130059007603b8051017e02a2008c00d000a09ec0088805024e03040fd801b9aaa0882008c005001a018413581a10d921aec13d802f003600c407b80f91286031c02885591d66007414b801080c308540024059806203dc07c8eb3197a0454110404d87f20fec01880c1024d011e00682db000a0bb41778127249e0fec07b81fb005a09b40a24033820e00a2010c46d015a0212002c00d04f6001200ac6c90d8a0b7c0ff82d923ea0802002c033000a0054010800d009a0b542ac8239008e085c362857301860b9c6aa8298809b0184026803715c90136290800d06a218340498c0d00b2322c0c7804d05be0912030c1c5046e26fc0008f9a808f043c101821680830bd4021403380820092002c00d04f6008403080150042003400280ed01ae063c12a804d12ca06f417783f6800b00542908c0d001a090c002824f10620934410824b07a2030c76b803307ee0ac4157802d008e01bc235820b031e01a402c8199027900162908c0d001a001405580930c1a063c54f804c800b0014121800d09a60714068889312ca248c15785dd060a15c454282f5011e3ff40d78ffa80c300dc0128ae4802b008400a804100ba01940358079187a0b6c1fc804100ba01ac00684d3004a07e40168a4115e6333c5ee821b005e0184125825480f30054010804100ba0194035813d05860fec0c5406b84d60b542ac82390d8a1aec0b78f3080cb0084020802514822bcc083898e80b7073c0aa4053948a041c4c9404184f6003200ac00d04f600840f58021002a05440154015801a134c0848015004a0862015c02b045600d602490c8804701242fe876c804309e4006401da07a40d40cf8e82802307b4740400d801a004413582850462066c0e2809480230104008801d037210b200ec00d046e071400e82f317f23e6a00ec00d038a1d740488f9b044e270a008c00d038a038c00883fd2236248a008c48d01c600340e2801103722592008c00d046e2fe47d6400d803a014c006801101820bbc093892312ca06e441140118022003400e8021006a008c17682a5024e00c41fe805b000a29c406482b080b70084006805300460bb4093803107fa006c0178809051a0a9401a8011003a0aac153823b01e606e40814023806a00440068053003a0084491802312ca0ff40dc805b104601ac316405b800a034403282b0806b00440069159181a014c00e8349068219cc33380f7033a049c0a381b905da02bc4914011801a4564165829f1a56090c02d8344801b014c010801d001a0b2c6508131000a38dc01183fd00ca083c58182571c49003603c8021001a00441fe803502860af461e403580420044029803505da14bc4d1904f037201ce3098324806b0034010801107fa014c00e802392ca) (ReplayFast.packedGroup 6 0x1141aa919a805f0bf4342801b803600ba00ec2fd0cc209c401e80ab0c4e31d400e402f81961da483e86de80370bf4331829b058e0af406582b70ee21dcc70987c10096074c2f98e230565004e008821b0026005c15e80cb22161e24879877304e20bf4330823704fa3c4433f86b921620b4c16291e8802709e413880130036147c13f401b80220bf41358355002e086c077801b063e07845cd805280371a141358769221641f43c486dd21de47a414740138022011c90e823519b203bc0088c61038a0bf41358821002e02cc019801b12de004c029401b85ea0c0a00bc011002e290413c802f06aa28ec04e867d00360112023c0550039011617e8667046e3904005801c805f005c0178a40802f02844248017148e3ba40224017802e09ec01240178022005c04e8a3b0cfa006e00d8349004e29140998a4680370d5400c8a451df626d200cc559019a1b14364807d01d6487419f40178a66011c008821b009a090c04e801b004a09ec82a85351f06000400c815f002d006e00d82f9111225fc84f404d804a004411b83490c1a189c4118f150a6609ec026800b00aa22dc0e58877053e04c416581c10fea059c1748db90a6a3652026c27b085d009e008860b052a0ad416683a9004e008201ec2fd0cc202f2010c2330c160a5415a83a907ae35ec13d8020804f281c1784011804e172401e8027009a00442e091e90f0e007c83e90ef16410046013804f00ba09ec0d980111485013e135802724d61b1414e805c809b01340278026808b17d488b403d804e00f4022804f8b8208ba022c03d008a01360e3826b05fa49ac3628191053a0092022c5c9004d00f601385c9004e00f433f805d0b8209ec022829d0366199c33181c9056235142dd857513b62824369822303b1011601385c100ba00f433f86c50d9200440e482b115ee16ec2ba8b2116062ebc2a6815a802309c4362802724d62c4c57a80110c72027a01ec05d0b92170413d8a43148a49ac36281b2804f009c0f28027005b28ec33e82f9005900be17e826b0145009e026802f004e0bf4135804505660ac401e8de2808b01341aa802f004e0bf4333826b04f209c402282d1007e49a472080a504e60af402789350c4a0902027c2790386013c0ba848d17a61d4c0a0404f84f209c4062817903de05ac2a54045805e0112026c02f004e0bf4135804d1f6a08ac0288fdf04a2403c152804e80a32cd4027c0d920b1013617e826b026238fc12f402f804e09c413c82e10516182436885f305fa198c6a2867f01fa09641dd85f301e20bf4342826b010609e47014027804e00bc022c1c517f201047d2402f804e003c050802f13fa202c17581890089011e4e78a40804f0284017802700ea2844022c045008e16f4309888c808f128413040278142009c02382650082008a023c243038a028417c802313fe403a017c02f062601160c882f900462c5a017c02f01dd00d639b81c6805f00bc1898035131637a404f4035820e00d405384d500770114132403580b60be40118b04805f0c4c01782eb05ea291c767802509421e243f9883d04f60774719803b006a16ec536403b8c2615446cb844d0776099c0a08ec707be06cc4b58b02806b0be411e402f862600b652380238c26017a010c559019a1aec1358099000204fc09280de8037172411e401980020734444823f149a2a6c2fe81f6802f2a6c5cd823c802717046b98efa80231cdc580400f8c2604b458e400d84e200fa005c05518ed00161448004800f09d40024003834e0012000c005000600041188239034e15f41ea800d026e1674003800b0022003c00981c521460b5c1418ee702fe39ac6d381ba802705fc73a401182fe3962007c007000208c411c800307aa003412b86371d41002e00280070002069c118823900060f5409b859d1d363f8c00582572025002e00280010462000c11c83d5001a001c0d39065026e16747f1857d05d607148518ff705063b9c83085e70375001e0028001034e08c411c800307aa04dc2ce800d002e001c0d48e7b1cbe3ad40e290a305ae0a0c7378ee703fa3ab471e87ab059d001e00082310031000e0008231000619ac336800f0246299a001c005005e002c000823104ea069c135801b0a3a15040018243013a0c5c0958cbc800700140008239005e002c00d8007034e147413a8541046216d413582430046183401084890006004c008831707760adc0d582b28047001411c8007046209d40d385b517f2008c094802c80470124065876f0fda061a003c10900fe08ac003401b805e002c0008239039a0a0416182c1006a006c118823904d600943068a41156207c455c810702f61dc4027874100420604001807b08de141c46a8db48017000411882390016006c01d80251482041c0118b12807700940f84035800200ec0238231047200d401289be806b0014118823904ea069c2da802d006a04a2023c02912e500ee00081cd0472222400d8005046208e413a81a70c021f8c3c49201055a00b401d82090251002e0028001046208e413a803f17f2002c17a802d846e0714016400b92de002c444851d06c600140d380fd1c26064a017c005000209d401782bd01d900be002800104ea02ac15e82310472009408b402d83c60ae200bc2f9048d004e121814f0235003e00980048003001409d8000800f00a403f82590a6e)) (q (ReplayFast.packedGroup 5 0x1c01481070cfe442c3dd8ecf063647946318653007212f4575817d156e00fc58b4025801616d400b861713fa04e200fc01703d2007a010c159014d007e0218017001616d433f8020803b006c0e34007800e002a00dc737002d00662ee800a802f002c2da802d03c90056308880a802708c4005401183720022005c0110016002400b80130bea005439b8b1a802b19fc2e0888d0069004e00480170e6e2c72008c00b001201ca005c01d0022002411b80170436002c09885cd1c820c344fe916e8017002400b80130e6e0be4007800b0c3a3372009c009006a005a005c3550012003c1358011046e0074009827b053a1b1400a80190036002c07d8e40803740547e2825b1ce900661dd842e8027189c283805d202a409c0099021032e39fa009c119168a06bc80d4009803a1adc00980170022002400f911b0082006c1aa801904f60bc200dd1e3223628942ac826b0436006c03e829501d60eec03183e10c1e00948f48cdd09da1e22012c259032206c4053401f803a0d2401340098012005c33f8025045e0db400f89da804b002400b867f1a7a2e6c41e8ecf04c9002600b867f06aa002401780251df6087a012c25d0026064412c801d002e004410d823304ca17d4709826901ca00c42ad83cb004900be00486170b820d5400e801700220be409c802f069208cc0908a11204e06f42e688b6805f185c2e080170cfe159417c802180462772004c355003a005c33f8011043608bc57b82f9003e276c3008169211245bc02982670011007e00b801d0cfe004410d8349164217d4767815322de20f43ec8156803b005c33f8011043600bc00e86b9208e1e3c8f4814c803b00f4019801f06a217cc16685ff005e005c008821b00ea008400e81be807b17f4019802f003e005c37981c701722aca010c075004100ce01780170022086c11b8a252236478c00d80330c02026c3b4801d20fa09ac2ac80eb046a081c1f0860f09f61b72019c67f0d72411c3b9809b06da053200dc67f0be61b143f1883d00360bc413d80cc805f004c00b82c9053600bc1578601099e027c556402f8026005c39b82b30592007c03a84a10589007e00980170cfe004410d80cb0ee6442c35c87890bea007c16482b70eaa0c0200fc0110436005c065867f0ee61ae42fa910b0f1247a4132401d8ed241f469e80170022086c55a8537045d006e00f86de8027005c008821b05fa1a1400e851f0036007428e816b0a3e004c17e8667005e0d54934814901de2844108402f85fa09ac00e851f063a147400b867f0022086c5088ea703ad007600982fd0d0a198413880170cfe004410d801d005e0d24045887b0be6) (q (ReplayFast.packedGroup 4 0x2c11c8005045e000c000800b0472001401b8ae88007000417c8007001608e400180050c12147400481c501a60c2400781b50562090c006400f801200040058239000a0c2c00b805302d2276a006c00b0006402c80481ad1ce5002600380170002002c11c8005001a01d415891e90f12009c4c940078002002c11c800506410006003801b0032002c2da8001001200dc00a80170cfe002c2da89d9001e3bf200ac01d05f2040400b867f2262008c5d540078036002c2da8009002e007417c803702d2005433f80231756001c05a8b38802b19fc0118a2a801300240774007800e03a2004c0090212005400b899115ce00e42ff80f0802b00544c880150212007c0ac8b00803f00540848017020e27f403640158032001c00a800b000600045664015801616d401580168013012400b822b001616d48644005800a002400e4005800e007c00a8075002200846d5800502c900860088009003e005403a826104b217fc28f816d03aa064200ac01b002a00240e34015802e005400482590022008412c8107007500561348009802e007c01480250cfe005403a80090b6a004417c8023006e2baa00ac0090b6a0be400a89948053005c00f80250022002c2da867f05f2009c3c48755006e00a400ac5f5002900a60038aeb162e079c01f8ab6804f) (ReplayFast.packedGroup 0 0x10026000c002801b1635000e00880018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33656 : (runProg 6 (evenMask 217) (s33656,get4 s33656 0) p33656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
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
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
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
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h47 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R Z7693 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),Z5256,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1819 40),(R Z5858 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6738 u28 28) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z269,Z4226,Z269,Z269⟩,⟨(R Z1075 u117 117),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z6094,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6839 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4427,Z440,Z440⟩,⟨(R Z1229 u84 84),(R (R (R Z5475 u27 27) u91 91) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6334,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,(R Z6994 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4952 u27 27) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,Z5680,Z1637,Z1637⟩,⟨Z2620,(R Z6538 u28 28),Z2620,Z2620⟩,⟨Z3609,Z7443,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,Z7728,(R u65 Z24 65)⟩,⟨Z873,Z5290,Z873,Z873⟩,⟨Z1847,(R Z5968 u68 68),Z1847,Z1847⟩,⟨(R u63 Z2839 63),(R Z6758 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4283 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R (R Z5408 u90 90) u117 117),Z1108,Z1108⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6144,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3102,(R Z6862 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4494,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u76 Z1439 76),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2394 126),Z6386,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,(R Z7104 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z701,(R Z5022 u107 107),Z701,Z701⟩,⟨(R u1 Z1663 1),Z5727,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z6594,Z2655,Z2655⟩,⟨Z3647,Z7515,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R (R Z7751 u28 28) u47 47),(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z5320 u27 27) u90 90) u91 91),Z917,Z917⟩,⟨Z1897,(R Z6000 u68 68),Z1897,Z1897⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6793 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R (R Z5434 u27 27) u91 91) u107 107),Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R Z6224 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4575 u106 106) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R Z2501 u104 104),Z6424,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3456,(R Z7217 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z5202 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5764 u106 106) u117 117),Z1726,Z1726⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6652,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3713,(R Z7578 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,Z7804,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z986 20),(R Z5355 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,Z6040,Z1955,Z1955⟩,⟨(R u121 Z2954 121),(R (R Z6815 u47 47) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4355 u27 27) u91 91) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R Z6284 u47 47),Z2253,Z2253⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6925,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,Z4668,Z632,Z632⟩,⟨Z1581,(R Z5634 u117 117),Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z6486,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,(R Z7297 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z794,Z5222,Z794,Z794⟩,⟨Z1770,(R (R Z5803 u107 107) u117 117),Z1770,Z1770⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6715 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3762,Z7605,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7698,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5264 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1824 40),Z5894,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u126 Z2815 126),(R (R Z6745 u47 47) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,(R (R (R Z4254 u27 27) u90 90) u91 91),Z288,Z288⟩,⟨Z1082,(R (R Z5384 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,(R Z4435 u107 107),Z460,Z460⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5481 u27 27) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2336,Z6348,Z2336,Z2336⟩,⟨Z3359,Z7014,Z3359,Z3359⟩⟩,⟨⟨Z682,(R (R (R Z4956 u27 27) u91 91) u106 106),Z682,Z682⟩,⟨Z1643,(R Z5689 u117 117),Z1643,Z1643⟩,⟨Z2634,(R Z6554 u28 28),Z2634,Z2634⟩,⟨Z3615,Z7472,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7733 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z878 20),Z5296,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5976 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6764 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4299 u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5420 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,⟨Z3117,(R Z6867 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z573 76),(R Z4519 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5521,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6398,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R Z7125 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z705,Z5034,Z705,Z705⟩,⟨(R u65 Z1689 65),Z5736,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6614,Z2660,Z2660⟩,⟨Z3665,(R Z7524 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R (R Z7763 u28 28) u47 47),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5325 u27 27) u90 90) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R Z6008 u68 68),Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R Z6798 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4339 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5438 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨(R u126 Z3203 126),Z6892,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R Z4595 u107 107),Z599,Z599⟩,⟨(R u126 Z1535 126),Z5601,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2505 u104 104),(R Z6440 u47 47),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5208 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,(R Z5772 u106 106),Z1736,Z1736⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6689 u47 47),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3722,Z7584,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4091,(R Z7827 u47 47),Z194⟩,⟨Z1032,(R Z5361 u90 90),Z1032,Z1032⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4364 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5459 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2266 u12 12),Z6296,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6949 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z647,Z4704,Z647,Z647⟩,⟨(R (R Z1602 u91 91) u127 127),Z5656,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2584,Z6506,Z2584,Z2584⟩,⟨Z3563,(R Z7329 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z798,(R Z5238 u107 107),Z798,Z798⟩,⟨Z1788,(R Z5819 u117 117),Z1788,Z1788⟩,⟨Z2738,(R Z6720 u68 68),Z2738,Z2738⟩,⟨Z3776,Z7616,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7705,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5270 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1829 40),(R Z5954 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2826 56),(R Z6749 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z292,(R Z4263 u90 90),Z292,Z292⟩,⟨(R Z1098 u30 30),(R Z5395 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z6120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z6849 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4447,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),(R (R Z5486 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3376,(R Z7031 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z687,(R (R Z4960 u27 27) u91 91),Z687,Z687⟩,⟨Z1650,Z5700,Z1650,Z1650⟩,⟨Z2643,(R Z6568 u28 28),Z2643,Z2643⟩,⟨Z3620,Z7494,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7739 u28 28),(R u65 Z32 65)⟩,⟨Z897,(R Z5308 u117 117),Z897,Z897⟩,⟨Z1871,(R Z5984 u68 68),Z1871,Z1871⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6779 u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4318 u27 27) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R (R Z5424 u27 27) u91 91),Z1119,Z1119⟩,⟨(R u57 Z2097 57),Z6180,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3121,(R (R Z6878 u47 47) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z579 76),(R Z4539 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1475,(R Z5557 u107 107),Z1475,Z1475⟩,⟨(R (R Z2453 u107 107) u127 127),Z6408,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3441,(R Z7135 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z5047 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5748 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z6626,Z2664,Z2664⟩,⟨Z3689,(R Z7530 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R Z7768 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z971 20),(R Z5341 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1923 u117 117),(R (R Z6020 u47 47) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6806 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4344 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2212 u47 47),Z6252,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3207 126),Z6897,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨(R u126 Z1546 126),(R Z5610 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1754,(R (R Z5784 u106 106) u117 117),Z1754,Z1754⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6702 u47 47),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),Z7851,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5366 u90 90),Z1049,Z1049⟩,⟨(R Z1973 u104 104),Z6060,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2962 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4383 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u76 Z2287 76),(R Z6310 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3323,Z6964,Z3323,Z3323⟩⟩,⟨⟨Z652,Z4924,Z652,Z652⟩,⟨Z1606,(R Z5664 u106 106),Z1606,Z1606⟩,⟨Z2602,(R Z6524 u47 47),Z2602,Z2602⟩,⟨Z3569,Z7370,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z803 76),Z5242,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,(R Z5828 u117 117),Z1794,Z1794⟩,⟨(R Z2744 u61 61),(R Z6727 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3784,Z7636,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,Z7714,(R u65 Z20 65)⟩,⟨Z859,(R Z5278 u107 107),Z859,Z859⟩,⟨(R u40 Z1835 40),(R Z5961 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u56 Z2832 56),(R Z6753 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z296,(R (R Z4274 u90 90) u106 106),Z296,Z296⟩,⟨Z1103,(R Z5401 u90 90),Z1103,Z1103⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z6130 u28 28),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R Z3092 u64 64),(R Z6857 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z506,Z4483,Z506,Z506⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5492 u27 27) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z7092 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z695,(R Z4975 u117 117),Z695,Z695⟩,⟨Z1655,(R Z5712 u106 106),Z1655,Z1655⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3641,Z7510,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7744 u28 28),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5316 u27 27) u90 90) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R (R Z5992 u28 28) u68 68),Z1888,Z1888⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6785 u68 68),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4324 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R (R Z5429 u27 27) u91 91),Z1125,Z1125⟩,⟨Z2151,Z6200,Z2151,Z2151⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6884,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4555 u106 106) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1485,(R Z5573 u117 117),Z1485,Z1485⟩,⟨Z2481,Z6416,Z2481,Z2481⟩,⟨Z3451,(R Z7167 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R Z5196 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z6644 u47 47),Z2669,Z2669⟩,⟨Z3707,Z7548,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4064 u27 27) u91 91),Z7796,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z977 20),(R (R Z5348 u90 90) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u40 Z1936 40),(R Z6028 u68 68),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u121 Z2950 121),(R Z6810 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4351 u27 27) u91 91),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1161 71),(R (R Z5449 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z6264,Z2245,Z2245⟩,⟨(R u63 Z3229 63),Z6910,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z625,Z4654,Z625,Z625⟩,⟨(R u63 Z1557 63),(R (R Z5621 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3509,Z7265,Z3509,Z3509⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5216 u27 27) u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1762 u106 106),(R Z5794 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,Z6710,Z2706,Z2706⟩,⟨Z3756,(R Z7595 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4195 u27 27) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z5374 u90 90) u106 106),Z1070,Z1070⟩,⟨Z1977,Z6076,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6833 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4405 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2313,Z6320,Z2313,Z2313⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z663,(R (R Z4942 u90 90) u106 106),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5670 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2611,Z6530,Z2611,Z2611⟩,⟨Z3593,(R Z7413 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R Z5248 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z5843 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2780 62),(R Z6733 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3801,(R Z7688 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R (R Z7694 u28 28) u47 47),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z5258 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,(R Z5864 u117 117),Z1820,Z1820⟩,⟨(R u62 Z2789 62),(R Z6740 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z270,Z4229,Z270,Z270⟩,⟨Z1076,(R (R Z5380 u90 90) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6840 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R Z4430 u106 106),Z450,Z450⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5476 u27 27) u91 91) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6338 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3352,(R Z6995 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z679,(R (R Z4953 u27 27) u91 91),Z679,Z679⟩,⟨Z1638,(R Z5683 u117 117),Z1638,Z1638⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩,⟨Z3610,Z7459,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,Z7729,(R u65 Z25 65)⟩,⟨(R u20 Z875 20),Z5292,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1852,(R Z5970 u68 68),Z1852,Z1852⟩,⟨(R u63 Z2842 63),(R Z6760 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4286 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,(R (R Z5413 u90 90) u117 117),Z1109,Z1109⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6148,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3105,(R Z6863 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R Z519 u27 27),Z4496,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5501 u27 27) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2429,(R Z6390 u47 47),Z2429,Z2429⟩,⟨Z3415,Z7105,Z3415,Z3415⟩⟩,⟨⟨Z702,(R Z5023 u107 107),Z702,Z702⟩,⟨(R u1 Z1666 1),(R Z5728 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3651,Z7518,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5321 u27 27) u90 90) u91 91),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1899,(R Z6002 u68 68),Z1899,Z1899⟩,⟨(R u57 Z2933 57),(R Z6795 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4334 u27 27) u91 91) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5435 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),Z6226,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3200 126),Z6889,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4582 u106 106),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1497,(R Z5588 u106 106),Z1497,Z1497⟩,⟨(R Z2502 u104 104),Z6426,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3458,Z7220,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R Z5203 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5766 u106 106),Z1729,Z1729⟩,⟨(R u20 Z2675 20),(R Z6664 u47 47),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3715,Z7579,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4082 u106 106),Z7813,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),(R Z5356 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1956,Z6044,Z1956,Z1956⟩,⟨(R u121 Z2955 121),(R Z6816 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4356 u27 27) u91 91) u117 117),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u71 Z1171 71),(R (R Z5456 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z6286,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R Z4679 u117 117),Z635,Z635⟩,⟨Z1582,(R Z5639 u117 117),Z1582,Z1582⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3528,Z7300,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z795 76),(R Z5231 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1773,(R Z5805 u107 107),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6716 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3763,Z7608,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,Z7701,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1825 40),Z5898,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z2816 126),(R Z6746 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,(R (R (R Z4255 u27 27) u90 90) u91 91),Z289,Z289⟩,⟨Z1088,(R (R Z5388 u90 90) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R (R (R Z6845 u28 28) u47 47) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4439,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5482 u27 27) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2339,Z6350,Z2339,Z2339⟩,⟨Z3372,Z7018,Z3372,Z3372⟩⟩,⟨⟨Z683,(R (R (R Z4957 u27 27) u91 91) u107 107),Z683,Z683⟩,⟨Z1644,Z5691,Z1644,Z1644⟩,⟨Z2635,(R (R Z6558 u28 28) u47 47),Z2635,Z2635⟩,⟨Z3616,Z7488,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7734 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z879 20),(R Z5299 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5978 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6772 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z6168,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,(R Z6868 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z575 76),Z4523,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5537,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6400,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3425,Z7126,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z5036,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z6620 u47 47),Z2661,Z2661⟩,⟨Z3668,(R Z7527 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3939 u107 107),(R Z7765 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5328 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1920 u117 117),(R Z6014 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),(R Z6799 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4340 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z6240,Z2204,Z2204⟩,⟨(R u126 Z3204 126),Z6893,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z605,(R Z4598 u107 107),Z605,Z605⟩,⟨(R u126 Z1536 126),Z5602,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2506 u104 104),Z6442,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3472,(R Z7245 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z754,(R (R Z5209 u27 27) u91 91),Z754,Z754⟩,⟨Z1741,(R (R Z5775 u106 106) u117 117),Z1741,Z1741⟩,⟨(R u20 Z2681 20),(R Z6692 u47 47),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3729,Z7586,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4094,Z7828,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5363 u90 90) u106 106),Z1044,Z1044⟩,⟨Z1969,Z6052,Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z6821 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1182,Z1182⟩,⟨(R Z2267 u12 12),Z6300,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3317,Z6952,Z3317,Z3317⟩⟩,⟨⟨Z649,(R Z4714 u117 117),Z649,Z649⟩,⟨(R Z1603 u127 127),Z5658,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2586,Z6508,Z2586,Z2586⟩,⟨Z3564,(R Z7333 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z799,Z5239,Z799,Z799⟩,⟨Z1789,Z5821,Z1789,Z1789⟩,⟨(R Z2740 u61 61),(R (R Z6721 u28 28) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3778,(R Z7627 u47 47),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7708,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5271 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1830 40),(R Z5956 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6750 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z293,(R Z4266 u90 90),Z293,Z293⟩,⟨(R Z1100 u30 30),(R Z5397 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2024 u104 104),Z6124,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3046 121),(R Z6852 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4455 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R (R Z5488 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z6360,Z2346,Z2346⟩,⟨Z3382,(R Z7050 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z689,(R (R Z4961 u27 27) u91 91),Z689,Z689⟩,⟨Z1651,(R Z5703 u117 117),Z1651,Z1651⟩,⟨Z2644,Z6570,Z2644,Z2644⟩,⟨Z3632,Z7499,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7740 u28 28),(R u65 Z33 65)⟩,⟨Z909,(R (R (R Z5313 u27 27) u90 90) u91 91),Z909,Z909⟩,⟨Z1876,(R Z5986 u68 68),Z1876,Z1876⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6780 u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4319 u27 27) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R (R Z5425 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3123,(R Z6879 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z582 76),Z4547,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1476,Z5561,Z1476,Z1476⟩,⟨Z2454,(R Z6409 u28 28),Z2454,Z2454⟩,⟨Z3443,Z7145,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z5052 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5753 u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6628,Z2665,Z2665⟩,⟨Z3690,(R Z7536 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4059 u90 90),Z7778,(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R Z5345 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1924,(R Z6022 u68 68),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z6807 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4346 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z6254 u28 28),Z2242,Z2242⟩,⟨(R u126 Z3208 126),(R Z6898 u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,Z4627,Z620,Z620⟩,⟨(R Z1547 u90 90),(R Z5612 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2518 57),Z6450,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R (R Z7254 u28 28) u47 47),Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5213 u27 27) u91 91) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,(R Z5789 u107 107),Z1757,Z1757⟩,⟨Z2694,(R Z6704 u47 47),Z2694,Z2694⟩,⟨Z3738,(R Z7591 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R (R Z5369 u90 90) u117 117),Z1051,Z1051⟩,⟨(R Z1974 u104 104),(R Z6062 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2963 121),(R Z6830 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1193 20),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2288 76),(R Z6312 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3325,(R Z6972 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z653,(R Z4927 u106 106),Z653,Z653⟩,⟨Z1614,(R Z5665 u106 106),Z1614,Z1614⟩,⟨Z2607,Z6525,Z2607,Z2607⟩,⟨Z3570,Z7379,Z3570,Z3570⟩⟩,⟨⟨Z808,(R Z5243 u117 117),Z808,Z808⟩,⟨Z1797,(R Z5833 u117 117),Z1797,Z1797⟩,⟨Z2772,(R (R Z6728 u47 47) u68 68),Z2772,Z2772⟩,⟨Z3786,Z7641,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7716,(R u65 Z21 65)⟩,⟨Z864,(R Z5279 u107 107),Z864,Z864⟩,⟨(R u40 Z1836 40),(R Z5962 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6754 u28 28) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z297,(R (R Z4275 u90 90) u106 106),Z297,Z297⟩,⟨Z1104,(R Z5403 u90 90),Z1104,Z1104⟩,⟨(R u40 Z2041 40),(R Z6132 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6859 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4486,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5494 u27 27) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z6376,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7096,Z3388,Z3388⟩⟩,⟨⟨Z696,Z4991,Z696,Z696⟩,⟨Z1656,(R (R Z5713 u106 106) u117 117),Z1656,Z1656⟩,⟨Z2648,Z6586,Z2648,Z2648⟩,⟨Z3642,(R Z7512 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R Z7745 u28 28) u47 47),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5994 u68 68),Z1893,Z1893⟩,⟨(R u56 Z2891 56),(R Z6786 u68 68),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4325 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R (R Z5431 u27 27) u91 91),Z1126,Z1126⟩,⟨(R Z2157 u46 46),Z6206,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3195 126),Z6885,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4559 u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1487,Z5575,Z1487,Z1487⟩,⟨Z2486,Z6418,Z2486,Z2486⟩,⟨Z3452,Z7202,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),(R Z5197 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R (R Z5759 u106 106) u107 107),Z1712,Z1712⟩,⟨(R u20 Z2670 20),Z6646,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3708,(R Z7561 u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,Z7797,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z980 20),(R Z5352 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u40 Z1937 40),Z6030,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2951 121),(R Z6811 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4352 u27 27) u91 91),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1163 71),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z6266,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6920,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,(R Z4658 u117 117),Z628,Z628⟩,⟨(R u63 Z1568 63),Z5627,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5217 u27 27) u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1763 u106 106),(R Z5796 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6712,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3758,(R Z7596 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4196 u27 27) u91 91),Z247,Z247⟩,⟨(R Z1072 u117 117),(R (R Z5375 u90 90) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6080,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6835 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4407 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6322,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3335,Z6985,Z3335,Z3335⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4943 u90 90) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5673 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2612,Z6532,Z2612,Z2612⟩,⟨Z3594,Z7416,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z821 1),Z5250,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1816 u107 107),(R Z5848 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2781 62),(R Z6734 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z7689 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7695 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z5261,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1822,Z5878,Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z6741 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z272,Z4231,Z272,Z272⟩,⟨Z1077,(R (R Z5382 u90 90) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R (R Z6841 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z458,(R Z4431 u106 106),Z458,Z458⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2325,(R Z6340 u47 47),Z2325,Z2325⟩,⟨Z3353,(R Z6997 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z680,(R (R Z4954 u27 27) u91 91),Z680,Z680⟩,⟨Z1639,Z5685,Z1639,Z1639⟩,⟨Z2630,(R Z6544 u28 28),Z2630,Z2630⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7731 u47 47),(R u65 Z26 65)⟩,⟨(R u20 Z876 20),Z5293,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1858,(R Z5972 u68 68),Z1858,Z1858⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6761 u47 47) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1110,(R (R Z5418 u27 27) u91 91),Z1110,Z1110⟩,⟨(R u40 Z2048 40),(R Z6160 u47 47),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3114,(R Z6865 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z520 76),(R Z4499 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1447,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1447,Z1447⟩,⟨Z2431,(R Z6392 u47 47),Z2431,Z2431⟩,⟨Z3420,(R Z7115 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z703,(R (R Z5025 u107 107) u117 117),Z703,Z703⟩,⟨(R u1 Z1669 1),Z5730,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2658,Z6602,Z2658,Z2658⟩,⟨Z3661,Z7520,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨Z956,(R (R (R Z5322 u27 27) u90 90) u91 91),Z956,Z956⟩,⟨Z1902,(R Z6004 u68 68),Z1902,Z1902⟩,⟨(R u57 Z2935 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4336 u27 27) u91 91) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5436 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2191,Z6232,Z2191,Z2191⟩,⟨(R u126 Z3201 126),Z6890,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4591 u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1498,(R Z5594 u117 117),Z1498,Z1498⟩,⟨Z2503,Z6428,Z2503,Z2503⟩,⟨Z3469,Z7231,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5204 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5768 u106 106),Z1734,Z1734⟩,⟨(R u56 Z2677 56),Z6666,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3716,Z7580,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4086 u107 107),Z7814,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5358 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z6817 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R Z4362 u27 27) u91 91),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5457 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6292,Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R Z6929 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,Z4688,Z644,Z644⟩,⟨(R Z1600 u91 91),(R Z5643 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2581,Z6500,Z2581,Z2581⟩,⟨Z3531,(R Z7322 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z796 76),Z5236,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1779,(R (R Z5807 u107 107) u117 117),Z1779,Z1779⟩,⟨Z2731,(R Z6717 u68 68),Z2731,Z2731⟩,⟨Z3773,Z7614,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7702 u47 47),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z5268 u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5902,Z1827,Z1827⟩,⟨(R u126 Z2818 126),(R Z6747 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R (R (R Z4256 u27 27) u90 90) u91 91),Z290,Z290⟩,⟨Z1092,(R Z5390 u90 90),Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z6114,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6846 u28 28) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4442,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,(R (R Z5483 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3373,Z7020,Z3373,Z3373⟩⟩,⟨⟨Z685,(R (R Z4958 u27 27) u91 91),Z685,Z685⟩,⟨Z1646,Z5696,Z1646,Z1646⟩,⟨Z2640,(R (R Z6560 u28 28) u47 47),Z2640,Z2640⟩,⟨Z3618,Z7490,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R Z7737 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z880 20),Z5301,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5980 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6773 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4315 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6172,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,(R Z6870 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z576 76),Z4526,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5538 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z6404,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R Z7130 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z5038 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6622,Z2662,Z2662⟩,⟨Z3675,(R (R Z7528 u28 28) u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R (R Z7766 u28 28) u47 47),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5335 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1921 u117 117),(R Z6016 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6802 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4342 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5441 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R u126 Z3205 126),Z6894,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z606,(R (R Z4607 u107 107) u117 117),Z606,Z606⟩,⟨(R u126 Z1541 126),Z5603,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6444,Z2507,Z2507⟩,⟨Z3475,Z7247,Z3475,Z3475⟩⟩,⟨⟨Z758,(R (R Z5210 u27 27) u91 91),Z758,Z758⟩,⟨Z1744,(R Z5777 u106 106),Z1744,Z1744⟩,⟨(R u56 Z2683 56),Z6694,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3733,(R Z7588 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R Z7830 u47 47),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5364 u90 90) u107 107),Z1046,Z1046⟩,⟨(R Z1971 u104 104),Z6056,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2960 121),(R Z6822 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4375,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1187 20),(R (R Z5462 u27 27) u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2285,Z6304,Z2285,Z2285⟩,⟨Z3319,Z6957,Z3319,Z3319⟩⟩,⟨⟨Z650,(R Z4921 u90 90),Z650,Z650⟩,⟨(R (R Z1604 u91 91) u127 127),Z5661,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2589,Z6510,Z2589,Z2589⟩,⟨Z3566,Z7346,Z3566,Z3566⟩⟩,⟨⟨Z800,Z5240,Z800,Z800⟩,⟨Z1790,(R Z5824 u117 117),Z1790,Z1790⟩,⟨(R Z2741 u61 61),(R Z6723 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3780,Z7628,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,Z7710,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5273 u106 106) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1831 40),(R Z5958 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 Z2828 56),(R Z6751 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z294,(R Z4267 u90 90),Z294,Z294⟩,⟨(R Z1101 u30 30),(R Z5398 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2035 40),Z6126,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6854 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4474 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5489 u27 27) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2347,(R Z6362 u28 28),Z2347,Z2347⟩,⟨Z3384,(R Z7058 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z692,(R (R (R Z4962 u27 27) u91 91) u117 117),Z692,Z692⟩,⟨Z1652,(R Z5710 u106 106),Z1652,Z1652⟩,⟨Z2645,Z6572,Z2645,Z2645⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R Z7741 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5314 u27 27) u90 90) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5988 u68 68),Z1879,Z1879⟩,⟨(R u56 Z2885 56),(R Z6782 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4320 u27 27) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R Z5426 u27 27) u91 91),Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6880 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4548,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1481,(R Z5562 u117 117),Z1481,Z1481⟩,⟨(R u40 Z2472 40),(R Z6410 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3445,(R Z7155 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5754 u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z6632,Z2666,Z2666⟩,⟨Z3691,Z7537,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4062 u27 27) u91 91),Z7792,(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R Z5346 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u40 Z1925 40),(R Z6024 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6808 u28 28) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4348 u27 27) u91 91),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1149 7),(R (R Z5447 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R Z6256 u28 28),Z2243,Z2243⟩,⟨(R u126 Z3209 126),Z6899,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z621,(R Z4635 u117 117),Z621,Z621⟩,⟨Z1553,(R (R Z5613 u106 106) u117 117),Z1553,Z1553⟩,⟨(R u57 Z2522 57),Z6452,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z7255 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5214 u27 27) u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1759 u106 106),(R Z5790 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2695,(R Z6705 u47 47),Z2695,Z2695⟩,⟨Z3739,(R Z7593 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5371 u90 90),Z1054,Z1054⟩,⟨Z1975,Z6068,Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R Z6831 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6316,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3326,(R Z6979 u47 47),Z3326,Z3326⟩⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5666 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩,⟨Z3589,Z7400,Z3589,Z3589⟩⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R Z1813 u107 107),(R Z5839 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6729 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3787,(R Z7650 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7717,(R u65 Z22 65)⟩,⟨(R u20 Z866 20),(R (R Z5281 u107 107) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u40 Z1837 40),(R Z5964 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2836 63),(R Z6756 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z298,(R (R Z4278 u90 90) u107 107),Z298,Z298⟩,⟨Z1105,(R (R Z5404 u90 90) u117 117),Z1105,Z1105⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6136,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6860 u47 47) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4487,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1312 u28 28),(R (R (R Z5495 u27 27) u91 91) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),Z6378,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z699,(R Z5015 u106 106),Z699,Z699⟩,⟨Z1658,(R Z5715 u106 106),Z1658,Z1658⟩,⟨Z2649,(R Z6592 u47 47),Z2649,Z2649⟩,⟨Z3644,Z7513,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7746 u28 28),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,(R Z5996 u68 68),Z1894,Z1894⟩,⟨(R u56 (R u40 Z2894 40) 56),(R (R Z6790 u47 47) u68 68),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4327 u27 27) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R (R Z5432 u27 27) u91 91),Z1127,Z1127⟩,⟨(R Z2159 u46 46),Z6208,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3197 126),Z6886,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4562 u106 106),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1490,(R Z5577 u117 117),Z1490,Z1490⟩,⟨Z2487,Z6420,Z2487,Z2487⟩,⟨Z3454,Z7204,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5199 u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5761 u106 106),Z1723,Z1723⟩,⟨(R u56 Z2671 56),Z6648,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3710,(R Z7568 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,Z7799,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z5353 u90 90) u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u40 Z1940 40),Z6032,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u121 Z2952 121),(R Z6812 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4353 u27 27) u91 91) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R (R Z5452 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z6268,Z2248,Z2248⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6922 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R Z4659 u117 117),Z629,Z629⟩,⟨(R u63 Z1569 63),(R Z5628 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z7276,Z3522,Z3522⟩⟩,⟨⟨Z788,(R (R (R Z5218 u27 27) u91 91) u117 117),Z788,Z788⟩,⟨(R Z1764 u106 106),(R (R Z5798 u107 107) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6713 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3759,(R Z7602 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z267,Z4199,Z267,Z267⟩,⟨(R Z1073 u117 117),(R (R Z5376 u90 90) u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6086,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6836 u47 47) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4408 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1210,Z1210⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6324,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3337,Z6990,Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4944 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1633,(R (R Z5676 u107 107) u117 117),Z1633,Z1633⟩,⟨Z2613,(R Z6534 u28 28),Z2613,Z2613⟩,⟨Z3595,(R Z7434 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),Z5251,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5853 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6735 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3805,(R Z7690 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R Z7696 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1823 40),Z5890,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u62 Z2792 62),(R Z6744 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z287,(R Z4239 u117 117),Z287,Z287⟩,⟨Z1079,(R (R Z5383 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6842 u28 28) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z459,(R Z4434 u107 107),Z459,Z459⟩,⟨(R Z1232 u120 120),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2332,Z6342,Z2332,Z2332⟩,⟨Z3355,Z7009,Z3355,Z3355⟩⟩,⟨⟨Z681,(R (R Z4955 u27 27) u91 91),Z681,Z681⟩,⟨Z1640,Z5688,Z1640,Z1640⟩,⟨Z2632,(R Z6548 u28 28),Z2632,Z2632⟩,⟨Z3614,Z7466,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7732,(R u65 Z27 65)⟩,⟨(R u20 Z877 20),(R Z5294 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1865 u104 104),(R Z5974 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6762 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4298 u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1113,(R (R Z5419 u27 27) u91 91),Z1113,Z1113⟩,⟨(R u40 Z2052 40),Z6162,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3115,(R (R Z6866 u47 47) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4515 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1461,(R Z5517 u117 117),Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),Z6394,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3422,(R Z7118 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z704,(R Z5032 u117 117),Z704,Z704⟩,⟨(R u1 Z1672 1),(R Z5734 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6604,Z2659,Z2659⟩,⟨Z3663,(R Z7522 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3915 u27 27) u91 91),(R Z7757 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1908,(R Z6006 u68 68),Z1908,Z1908⟩,⟨(R u57 Z2936 57),(R Z6797 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z334,(R (R Z4338 u27 27) u91 91),Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5437 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2197,Z6236,Z2197,Z2197⟩,⟨(R u126 Z3202 126),(R Z6891 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4594 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1530 126),(R Z5598 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2504 u104 104),Z6434,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3470,(R Z7238 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),(R Z5206 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R (R Z5770 u106 106) u117 117),Z1735,Z1735⟩,⟨(R u56 Z2678 56),Z6672,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3719,Z7581,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4087 u107 107),(R Z7815 u47 47),(R Z163 u12 12)⟩,⟨Z1023,(R (R Z5359 u90 90) u117 117),Z1023,Z1023⟩,⟨Z1959,Z6048,Z1959,Z1959⟩,⟨(R u121 Z2957 121),(R Z6818 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4363 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5458 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6294,Z2259,Z2259⟩,⟨(R u126 Z3306 126),Z6939,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,(R Z4696 u117 117),Z646,Z646⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5653 u106 106),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3534,Z7325,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z797 76),(R Z5237 u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R (R Z5812 u107 107) u117 117),Z1787,Z1787⟩,⟨Z2735,(R Z6718 u68 68),Z2735,Z2735⟩,⟨Z3775,(R Z7615 u47 47),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7703,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5269 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z5942 u47 47),Z1828,Z1828⟩,⟨Z2825,(R Z6748 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z291,(R Z4259 u90 90),Z291,Z291⟩,⟨Z1095,(R Z5391 u90 90),Z1095,Z1095⟩,⟨(R u71 Z2022 71),Z6118,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6847 u28 28) u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z464 u12 12),Z4443,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),(R (R (R Z5484 u27 27) u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,Z6356,Z2344,Z2344⟩,⟨Z3375,(R Z7024 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z686,(R (R Z4959 u27 27) u91 91),Z686,Z686⟩,⟨Z1649,(R Z5698 u117 117),Z1649,Z1649⟩,⟨Z2642,(R Z6562 u28 28),Z2642,Z2642⟩,⟨Z3619,(R Z7491 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R (R Z7738 u28 28) u47 47),(R u65 Z31 65)⟩,⟨Z882,(R Z5303 u117 117),Z882,Z882⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5982 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6775 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4316 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5423 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z6176,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3120,(R (R Z6871 u47 47) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z578 76),Z4527,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5549 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6406,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3428,(R (R Z7134 u28 28) u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5743 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z6624,Z2663,Z2663⟩,⟨Z3677,(R Z7529 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R (R Z7767 u28 28) u47 47),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R Z5340 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1922 u117 117),(R (R Z6018 u47 47) u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6804 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4343 u27 27) u91 91),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1145 7),(R (R Z5443 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u47 47),Z6248,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,(R Z4614 u107 107),Z609,Z609⟩,⟨(R u126 Z1542 126),(R Z5604 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6446,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z774,(R (R Z5211 u27 27) u91 91),Z774,Z774⟩,⟨Z1750,(R (R Z5779 u106 106) u117 117),Z1750,Z1750⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6698,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R Z7849 u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5365 u90 90),Z1047,Z1047⟩,⟨(R Z1972 u104 104),Z6058,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2961 121),(R Z6825 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4379,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u76 Z2286 76),Z6308,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3320,(R Z6961 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z651,(R (R Z4922 u27 27) u91 91),Z651,Z651⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5663 u106 106) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2599,Z6512,Z2599,Z2599⟩,⟨Z3568,(R Z7355 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z802 76),Z5241,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1792,Z5826,Z1792,Z1792⟩,⟨(R Z2743 u61 61),(R Z6724 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3783,(R Z7633 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7712,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5275 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5960 u68 68),Z1833,Z1833⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6752 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z295,(R Z4271 u90 90),Z295,Z295⟩,⟨(R Z1102 u30 30),(R (R Z5399 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6128,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3071,(R Z6856 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4478 u107 107),Z493,Z493⟩,⟨Z1296,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1296,Z1296⟩,⟨(R u126 Z2377 126),Z6368,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨Z693,(R Z4969 u106 106),Z693,Z693⟩,⟨Z1654,(R Z5711 u106 106),Z1654,Z1654⟩,⟨Z2646,Z6576,Z2646,Z2646⟩,⟨Z3635,(R Z7509 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7742 u28 28),Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5315 u27 27) u90 90) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5990 u28 28) u68 68),Z1885,Z1885⟩,⟨(R u56 (R u40 Z2888 40) 56),(R (R Z6783 u28 28) u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4322 u27 27) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1124,Z1124⟩,⟨(R (R Z2131 u106 106) u107 107),Z6192,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6881 u47 47) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4554 u106 106) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1484,Z5570,Z1484,Z1484⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6412 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3446,Z7156,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R Z5195 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z5755 u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2667 56),Z6638,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,Z7544,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4063 u27 27) u91 91),(R Z7794 u47 47),Z88⟩,⟨(R u20 Z976 20),(R Z5347 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u40 Z1928 40),(R Z6026 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2949 121),(R Z6809 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4350 u27 27) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5448 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z6260,Z2244,Z2244⟩,⟨(R u126 Z3210 126),Z6900,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z623,Z4650,Z623,Z623⟩,⟨Z1555,(R Z5617 u107 107),Z1555,Z1555⟩,⟨Z2530,(R Z6456 u28 28),Z2530,Z2530⟩,⟨Z3505,(R Z7256 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5215 u27 27) u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1760 u106 106),(R (R Z5792 u107 107) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2700,(R Z6708 u47 47),Z2700,Z2700⟩,⟨Z3741,(R (R Z7594 u28 28) u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4194 u27 27) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1060,Z1060⟩,⟨(R Z1976 u104 104),Z6074,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2965,(R Z6832 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z427 65),Z4399,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1197 56),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨Z3328,Z6980,Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4933 u117 117),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5668 u106 106) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2610,Z6528,Z2610,Z2610⟩,⟨Z3591,Z7404,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),Z5247,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5841,Z1814,Z1814⟩,⟨(R u62 Z2777 62),(R Z6731 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,Z7663,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7727 u47 47),(R u65 Z23 65)⟩,⟨Z869,(R Z5288 u117 117),Z869,Z869⟩,⟨Z1846,(R Z5966 u68 68),Z1846,Z1846⟩,⟨Z2837,(R Z6757 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4279 u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R Z5406 u90 90),Z1106,Z1106⟩,⟨(R u40 Z2043 40),Z6142,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6861 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4490,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5497 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),Z6380,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨Z700,(R Z5016 u106 106),Z700,Z700⟩,⟨Z1659,(R (R Z5721 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2651,Z6593,Z2651,Z2651⟩,⟨Z3645,Z7514,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5319 u27 27) u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R Z5998 u68 68),Z1895,Z1895⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6791 u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R (R (R Z5433 u27 27) u91 91) u106 106),Z1128,Z1128⟩,⟨Z2160,Z6212,Z2160,Z2160⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4574 u106 106) u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1495,(R Z5582 u117 117),Z1495,Z1495⟩,⟨Z2490,Z6422,Z2490,Z2490⟩,⟨Z3455,Z7216,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R Z5201 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z5763 u106 106),Z1724,Z1724⟩,⟨(R u56 Z2672 56),Z6650,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3712,(R Z7575 u47 47),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4075,Z7801,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z983 20),(R (R Z5354 u90 90) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1949 u46 46),Z6036,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2953 121),(R Z6814 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4354 u27 27) u91 91) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z6272,Z2250,Z2250⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6923,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,Z4666,Z631,Z631⟩,⟨(R Z1574 u27 27),Z5633,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R Z6484 u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z7287 u47 47),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5220 u27 27) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1765,(R Z5800 u107 107),Z1765,Z1765⟩,⟨(R Z2716 u84 84),(R Z6714 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3760,Z7603,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z268,(R Z4214 u106 106),Z268,Z268⟩,⟨(R Z1074 u117 117),(R (R Z5377 u90 90) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6092 u47 47),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6837 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,Z4423,Z436,Z436⟩,⟨Z1222,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1222,Z1222⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6328,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3341,(R Z6993 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4946 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1634,(R Z5678 u107 107),Z1634,Z1634⟩,⟨Z2619,(R Z6536 u28 28),Z2619,Z2619⟩,⟨Z3596,Z7442,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),(R Z5254 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6737 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3806,(R Z7691 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33656 ok33656)
