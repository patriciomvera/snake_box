import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32301 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 100059853537291) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 7527109351664846848054) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329734856) (lf 126458870415456) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023603) (lf 7010456384819777716246) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 119855827861590) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 8265060181606887161914) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 1130500274231050272) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 7453250305681208459296) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 8486340029205837201436) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 1035953265466703936) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 1130534361642156102) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 1071957878195994672) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 7527109346167288709164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 8412724216084984234060) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608413863) (lf 7453277316283856453644) (lf 128108608413863) (lf 128108608413863)) (lf 3391851))) (node (node (node (lf 1204363) (lf 981886982408585274) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 1026920777310011446) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369477) (lf 137998104690700) (lf 48933972369477) (lf 48933972369477)) (node (lf 974951) (lf 7305703369191469744150) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 14630469643) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 123157785346106) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 1130534359360454692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 8191327234213792120864) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 954873082634993692) (lf 2214846491) (lf 2214846491)) (node (lf 1459221259950268482) (lf 13691846732) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1859683) (lf 738667307118788620) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 1044953873154637912) (lf 3244363) (lf 3244363))) (node (node (lf 127005875298467) (lf 11543248940) (lf 127005875298467) (lf 127005875298467)) (node (lf 119860392116362) (lf 14227783764) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121032805) (lf 8781650055176219508748) (lf 8121032805) (lf 8121032805)) (lf 3408249))) (node (node (node (lf 221195) (lf 119856096297024) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 1008906378532274230) (lf 4362477615) (lf 4362477615)) (node (lf 118761551708356) (lf 16845832212) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303956185305) (lf 8191291199919214952470) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972877333) (lf 1138794) (lf 5972877333) (lf 5972877333)) (node (lf 4362575931) (lf 136352864600128) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 8781695104366632828964) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1008926176720978010) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304280612) (lf 6272568601973985820684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 8191327260602071187536) (lf 3539285) (lf 3539285))) (node (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 136353669906516) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742797) (lf 101165807435796) (lf 7315742797) (lf 7315742797)) (lf 3383707))) (node (node (node (lf 112710479093893) (lf 1638411) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 12214681654) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 1130534358420930582) (lf 6510288983) (lf 6510288983)) (node (lf 2105595) (lf 7969759136447480545306) (lf 2105595) (lf 2105595))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844192414) (lf 1117009263874179136) (lf 105015844192414) (lf 105015844192414)) (node (lf 15034212570) (lf 138003608961118) (lf 15034212570) (lf 15034212570)) (node (lf 3359031) (lf 8191210143922015158310) (lf 3359031) (lf 3359031))) (node (node (lf 123156108116112) (lf 123155772080156) (lf 123156108116112) (lf 123156108116112)) (node (lf 1035937878814244998) (lf 8265096220299510841420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 7010483400919983849484) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 26941055131685) (lf 8486484153190006341676) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 1958062) (lf 122058139484180) (lf 1958062) (lf 1958062)) (lf 1008892087766876188)))) (node (node (node (node (lf 548883) (lf 954863182198259723) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 8264979114614571089974) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 15301689444) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 828750302432985110) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 123154631229526) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 8043735281518988918842) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625000986) (lf 1130514567882424352) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 8560081971703559094304) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 109961632284700) (lf 51129505521677) (lf 51129505521677)) (node (lf 13356277955) (lf 15435874368) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1130534361910591562) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522881) (lf 7969885249331675054128) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565667) (lf 837764095804915756) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1026932872340865100) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143297191) (lf 7453340366678639755276) (lf 131407143297191) (lf 131407143297191)) (lf 3539307))) (node (node (node (lf 1597587) (lf 102263910383674) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 918844287360794678) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 855785094336987158) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 123154631311456) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 126456320278586) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 1130507971215212582) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 7969741127546529169444) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1026930676673052700) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1008922878186094676) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778806307) (lf 101164465160204) (lf 6778806307) (lf 6778806307)) (node (lf 3457357) (lf 7969885257028256448574) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981061849222) (lf 981894681473007660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 981901274113589332) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835899593) (lf 747680004065902612) (lf 136904835899593) (lf 136904835899593)) (lf 3506553))) (node (node (node (lf 1269899) (lf 9329000512) (lf 1269899) (lf 1269899)) (node (lf 11879694508) (lf 1116992771199778870) (lf 11879694508) (lf 11879694508)) (node (lf 52232775720983) (lf 1130488178931875862) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186392) (lf 8781650060673777647638) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 270357) (lf 16644137080) (lf 270357) (lf 270357)) (node (lf 4362575901) (lf 1008918473160097856) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 138001058758704) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1008892084881113116) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1026943873765376096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425509) (lf 7674521151578461880332) (lf 128108474425509) (lf 128108474425509)) (lf 3490135)) (node (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 119853881704534) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1044923081459761172) (lf 7315497005) (lf 7315497005)) (lf 3506559))) (node (node (node (lf 7526974222789667537028) (lf 981896874993221643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606373) (lf 954865381221597242) (lf 12416606373) (lf 12416606373)) (node (lf 8120901717) (lf 1130496975293464602) (lf 8120901717) (lf 8120901717)) (node (lf 2105565) (lf 8191210137324945391642) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 7527091322972686172188) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356260913) (lf 7114244160) (lf 35738356260913) (lf 35738356260913)) (node (lf 14967062686) (lf 1130512370872401982) (lf 14967062686) (lf 14967062686)) (node (lf 3522871) (lf 8560262118987189125158) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 10469851164) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 9150539935839179931724) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231)) (lf 3539297)) (node (node (lf 24741897609229) (lf 8412724198492798189612) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 999903577189629972) (lf 958547) (lf 958547)) (lf 819749693805658123)))) (node (node (node (node (lf 1138821) (lf 1008906381149601846) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 102266795671606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102157552558725185994768402) (lf 136354877866086) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 991349) (lf 8560009908611962896406) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 1106006) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 1130534359092019232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 936849888300892192) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 981870486714056732) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 16643981376) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441441) (lf 1130534362850115672) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227973) (lf 8560289146082511536176) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565637) (lf 918828887084367916) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 13691076684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 8191246158425383026700) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 13422878784) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 8265060179407863906358) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 1130525561656688652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 7305766419586253045782) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965458) (lf 15301927012) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11584834534455803985946) (lf 112163608428608) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510321693) (lf 1130525563401519142) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 918820091662532636) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 14228717652) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 909804095509004300) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 7969930293024530235454) (lf 3244369) (lf 3244369))) (node (node (lf 319525) (lf 1117002670294368300) (lf 319525) (lf 319525)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080077512) (lf 972859988789870612) (lf 136355080077512) (lf 136355080077512)) (lf 3375485))) (node (node (node (lf 42334217805837) (lf 136347495432203) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8412724203990356328502) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130496975025029142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058409375531192) (lf 6272640667264605274138) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1261056276323024916) (lf 7527046286976412385308) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 4362592315) (lf 1117004865827602496) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 909823889604427824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8191147093527231856678) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 1116978477548617756) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 15302459492) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 6272586616372495335436) (lf 130307766132901) (lf 130307766132901)) (lf 3473755)) (node (node (lf 102815948431523) (lf 981879282807259180) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 15033172054) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 1044926379994693652) (lf 130307430383788) (lf 130307430383788)) (lf 837755296490422283))) (node (node (node (lf 1216014783430770698) (lf 1117004867103031372) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 1507492) (lf 1026922976333267002) (lf 1507492) (lf 1507492)) (node (lf 136903762026697) (lf 1130512368456482842) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986864191) (lf 7010501426313609642016) (lf 7986864191) (lf 7986864191))) (node (node (lf 120409073868947) (lf 9150404801462079504412) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047702560) (lf 1026940568519524416) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690018337) (lf 1130531062570352702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 1044936280029069354) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 7527091331768779194412) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 112157300277324) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777123) (lf 828755799320117260) (lf 131407277777123) (lf 131407277777123)) (lf 3457381)) (node (node (lf 90673421238059478307651596) (lf 1026915280154820652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 936856480001851412) (lf 974899) (lf 974899)) (lf 94563771711499)))) (node (node (node (node (lf 1138823) (lf 102263910039610) (lf 1138823) (lf 1138823)) (node (lf 3288719399) (lf 954863182198341686) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 138000521404464) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 8191102048734865047574) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 8486484160886587736122) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 138001058660388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084556) (lf 85769021030428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1008918480139583564) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 1130534363923857512) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260743) (lf 1044942878038360132) (lf 3260743) (lf 3260743))) (node (node (lf 3691307043) (lf 1008900880973955116) (lf 3691307043) (lf 3691307043)) (node (lf 981896882577490058) (lf 1008922871206690900) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908841) (lf 8560199054298754662412) (lf 1908841) (lf 1908841)) (lf 3391859))) (node (node (node (lf 1368199) (lf 116553870213131) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 8265096208204882935862) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 137999446966292) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988130267224) (lf 8781505945485701529622) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100066162565254) (lf 15435874315) (lf 100066162565254) (lf 100066162565254)) (node (lf 1126004372998078634) (lf 123158724870208) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105180088500219139439820828) (lf 138001058709546) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3375389) (lf 7969849213937586257956) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 918820093004709916) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 125357748158550) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1044912086343385100) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 8560262132181328658494) (lf 3391829) (lf 3391829))) (node (node (lf 401445) (lf 8265060173910305767468) (lf 401445) (lf 401445)) (node (lf 100344827939109294114897932) (lf 9150611997831264501844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355929156955920744490) (lf 855768595756695572) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 13422911574) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 1026920777712959542) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 893021) (lf 8191102050933888303130) (lf 893021) (lf 893021))) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 1026937269984591936) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087639) (lf 1130531061630828592) (lf 6376087639) (lf 6376087639)) (node (lf 3440941) (lf 972878685722574886) (lf 3440941) (lf 3440941))) (node (node (lf 88521290514576) (lf 9150566931048665137180) (lf 88521290514576) (lf 88521290514576)) (node (lf 1468229559387799623) (lf 136352864600170) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1062977070778040484) (lf 7453178237092054122508) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211615)) (node (node (lf 837765199746654346) (lf 11543429164) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 1117018059967332438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 972874282441244692) (lf 7449960495) (lf 7449960495)) (lf 918820090991050763))) (node (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1116994970222854202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006204616) (lf 1130534358689366042) (lf 136354006204616) (lf 136354006204616)) (node (lf 210014640521278) (lf 828753601639006240) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043618171440365453450) (lf 7822257242551085383708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 1026943867054456896) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 1130534361507938372) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277119) (lf 882806693846089776) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 819749697295401004) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 8412697194487219961932) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407277777095) (lf 7969759128750899150860) (lf 131407277777095) (lf 131407277777095)) (lf 3408231)) (node (node (lf 97318390292621) (lf 11543593004) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 1117012562409242714) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103079349665842) (lf 1071978764487606292) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 11543863340))))) (node (node (node (node (node (lf 286731) (lf 100064886784054) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 7822257256844736544822) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912656949392) (lf 15033253984) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056419) (lf 8191048005539336503318) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 119856096297046) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 918836585679126586) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 138001058627616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7010555469509138186272) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521691) (lf 837755299711893532) (lf 51129505521691) (lf 51129505521691)) (node (lf 6644359235) (lf 15301640256) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 1130517869235929162) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 7969849220534656024624) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 7822257251347178405932) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045382) (lf 1008918473831350348) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407143526567) (lf 8560081960708442816524) (lf 131407143526567) (lf 131407143526567)) (lf 3441003))) (node (node (node (lf 1335435) (lf 981886979388424203) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 1035927976698970166) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 1130493675819008012) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 7969786155846221561878) (lf 974935) (lf 974935))) (node (node (lf 12013756563) (lf 14630871130) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1130496976098770982) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 8560262115688654241824) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 109961632464924) (lf 2214846487) (lf 2214846487)) (node (lf 1459221260487139394) (lf 1117004871196672076) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6913040483) (lf 747674506507747340) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 1071984267011932264) (lf 3260747) (lf 3260747))) (node (node (lf 127005875364007) (lf 1116987273641459756) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1117009263874195540) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 693636807732150292) (lf 136904835916005) (lf 136904835916005)) (lf 3424633))) (node (node (node (lf 352267) (lf 123151745286155) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 1026920777310191670) (lf 4362477613) (lf 4362477613)) (node (lf 120960574963908) (lf 138001460477972) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303956185273) (lf 8191327228716233981974) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 136348770959466) (lf 270359) (lf 270359)) (node (lf 4094124077) (lf 954875276826345536) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 1130517867088445482) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7010528451209908797478) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 119860190068826) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678058756990325784612) (lf 7231799293808627335180) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359063) (lf 8781650096957661364312) (lf 3359063) (lf 3359063))) (node (node (lf 58827831877675) (lf 954857684774584364) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1008926169741606998) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 855771894291628052) (lf 7315742765) (lf 7315742765)) (lf 3408255))) (node (node (node (lf 112711552835717) (lf 1638539) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 1130491477735243802) (lf 8120901719) (lf 8120901719)) (node (lf 2056429) (lf 8781415875692177211418) (lf 2056429) (lf 2056429))) (node (node (lf 102815008792731) (lf 6863008536317934354460) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844126878) (lf 119852807929920) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269373598) (lf 138004280049768) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408183) (lf 8560145025396877279270) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 8412670172889455689804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029942616135) (lf 7453205258689818394636) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 33538393350187) (lf 981879283881033772) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 127555697704980) (lf 16040902830) (lf 16040902830)) (lf 10470088732)))) (node (node (node (node (lf 548899) (lf 100064618528822) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 8412553067204515938358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1117018059967381604) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7010483406417541988374) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 125351037157387) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 8265096210403906191418) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955624935450) (lf 1130517866417356832) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326211) (lf 855785095008075808) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 918820090991345692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 1117019159478976576) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1130525566220091472) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567))) (node (node (lf 15369281699) (lf 102266124582956) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 125358016593996) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 7453367388276404027404) (lf 135805189808295) (lf 135805189808295)) (lf 3162479))) (node (node (node (lf 1597603) (lf 12482723851) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 1026930678417883190) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 1130507969470382092) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 972878684648833046) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 12483117114) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 1130512369261789222) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 109961632628764) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1026937276695609428) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 855760899175251980) (lf 7181492323) (lf 7181492323)) (node (lf 3539277) (lf 8191246185913173721150) (lf 3539277) (lf 3539277))) (node (node (lf 1035927981531652230) (lf 1008916279237279788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 119860995244116) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 792716001010696212) (lf 136355080093924) (lf 136355080093924)) (lf 3539321))) (node (node (node (lf 1400971) (lf 1105984) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 8265123229802647207990) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 1130491477466808342) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315186360) (lf 6125039693076896153626) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5972959253) (lf 6862963500321660567580) (lf 5972959253) (lf 5972959253)) (node (lf 4094009373) (lf 1035940071326974016) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 855780694075883568) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 7010555472807673069606) (lf 3424553) (lf 3424553))) (node (node (lf 6509830175) (lf 1026906483659030556) (lf 6509830175) (lf 6509830175)) (node (lf 8412670170696942895236) (lf 123158724952160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681061) (lf 8781325796003048243212) (lf 130307497681061) (lf 130307497681061)) (lf 3359067)) (node (node (lf 90068884532267570048622602) (lf 8486457131592242069548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 14630469718) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 792724797103849492) (lf 15906676941) (lf 15906676941)) (lf 3539327))) (node (node (node (lf 7527046280383705464964) (lf 112159515033676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349489316) (lf 102260353269818) (lf 12349489316) (lf 12349489316)) (node (lf 8120967257) (lf 1130500273828397082) (lf 8120967257) (lf 8120967257)) (node (lf 1941725) (lf 7969903251635556663322) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 8264961085922410414108) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356260897) (lf 704576) (lf 35738356260897) (lf 35738356260897)) (node (lf 1843297) (lf 1130514569895690302) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 8560289140584953397286) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 136349911810076) (lf 3422904355) (lf 3422904355)) (node (lf 119310502125765) (lf 981896874993303628) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214782563847118798918) (lf 7969741114352389636108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 26941055082509) (lf 1008900881645305900) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8486529214475047567450) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 1044939574134423572) (lf 958515) (lf 958515)) (lf 94567328645164)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 9150422830154240180278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 16643981418) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 6494001593950499291158) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 704523) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1008908577555529786) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1130494776941264932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 972878685319921696) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682637) (lf 1008892084880932892) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 954875284611039308) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 1130531064717836382) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162439) (lf 8781695110963702595632) (lf 3162439) (lf 3162439))) (node (node (lf 15369281669) (lf 954857684640202796) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 1117004865827848268) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076843046387410583718) (lf 8781541968785162420236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 13422297099) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 8412634131997808754742) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1130534357749841932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 7969849206241004863510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819742003734659206) (lf 15301640203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 116561655005248) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 8560081973902582349860) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 8043699236229295472668) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1117009269243183188) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 936825693675880460) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 8191291221909447508030) (lf 3342673) (lf 3342673))) (node (node (lf 401447) (lf 7822338316140471222316) (lf 401447) (lf 401447)) (node (lf 51132458639373) (lf 9150593983432754987092) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030076604459) (lf 1044917583901540372) (lf 61030076604459) (lf 61030076604459)) (lf 3391869))) (node (node (node (lf 1206988891270258698) (lf 112163608428555) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130500273559961622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 7010510430214329516058) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 116554004594752) (lf 4362592311) (lf 4362592311)) (node (lf 6510338139) (lf 1130514568956166192) (lf 6510338139) (lf 6510338139)) (node (lf 3309867) (lf 8560081975002093977638) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 8412697168098940895260) (lf 6510092321) (lf 6510092321)) (node (lf 56630687883331) (lf 15436677222) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 6493947545257412608012) (lf 128108474179749) (lf 128108474179749)) (lf 3490139)) (node (node (lf 102816082649251) (lf 1008900880974135340) (lf 102816082649251) (lf 102816082649251)) (node (lf 8117504253868195217548) (lf 1117015860944044118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 909820588183601172) (lf 1957999) (lf 1957999)) (lf 837755301926486044))) (node (node (node (lf 1187979) (lf 116557292945492) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1035930175722225722) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 1130514567479771162) (lf 136904298930377) (lf 136904298930377)) (node (lf 7449862207) (lf 8191093047033168429088) (lf 7449862207) (lf 7449862207))) (node (node (lf 6862900449933387776138) (lf 837755296893321244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 119853881704512) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1071961172771455038) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 7969903260431649685546) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 8043600165833586163756) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 13690912844) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608643271) (lf 7010528436916257636364) (lf 128108608643271) (lf 128108608643271)) (lf 3506533)) (node (node (lf 90673421238057828838834188) (lf 125355869110316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513262256791076940) (lf 1035947768177016922) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 811091) (lf 936859778536783892) (lf 811091) (lf 811091)) (lf 981879282806915083)))) (node (node (node (node (lf 1204359) (lf 918836587893719098) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 100061330014262) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 138001460928574) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 8560036930209727168534) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 1026940568519524363) (lf 5570256915) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 981886980462428218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1130507971080994852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 7969849211738563002400) (lf 3293453) (lf 3293453))) (node (node (lf 120956816408716) (lf 10469507100) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 1026932878649098316) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 675616911396077580) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293511) (lf 1044946176573243466) (lf 3293511) (lf 3293511))) (node (node (lf 6912532515) (lf 1026915279751872556) (lf 6912532515) (lf 6912532515)) (node (lf 112163810721930) (lf 1026937269984608340) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500755045) (lf 8781559983183671934988) (lf 66527500755045) (lf 66527500755045)) (lf 3424627))) (node (node (node (lf 1630343) (lf 9060401216) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 137999849668628) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956299961) (lf 7453367393773962166294) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 819742003734659206) (lf 15436177510) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998078618) (lf 125357748158528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 1130507971483648042) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 8191210142822503530532) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 112160655638556) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 126457259802710) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162520133) (lf 1071933684510261260) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424597) (lf 8781623061066245931070) (lf 3424597) (lf 3424597))) (node (node (lf 860197) (lf 8412634126500250615852) (lf 860197) (lf 860197)) (node (lf 114912724082885) (lf 126458065109076) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164155175485482) (lf 909811792090447892) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506557))) (node (node (node (lf 112710479126669) (lf 123158725189728) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1130514567211335702) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 7231889373497756303386) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 1035944469373550656) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376087631) (lf 1130534360165761072) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 1044936279760633894) (lf 3457325) (lf 3457325))) (node (node (lf 123156108132508) (lf 8412724189696705167388) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027736550504854511682) (lf 16644636792) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1044961022799544484) (lf 8191048000041778364428) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277151)) (node (node (lf 837764100167843978) (lf 1116987273641639980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898083468) (lf 15435874390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 1044931877552914452) (lf 7449927759) (lf 7449927759)) (lf 85771235803164))) (node (node (node (lf 1302667) (lf 14228185172) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 981894682412531770) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007624) (lf 1130493677161185312) (lf 136354476007624) (lf 136354476007624)) (node (lf 210014103650366) (lf 7010510433512864399392) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043618172539877081226) (lf 837755298369716252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 1035951066443415616) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600452128) (lf 1130514570432561222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309887) (lf 909828291610361904) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 100067101294636) (lf 15235080355) (lf 15235080355)) (node (lf 128107668971721) (lf 981896876067078220) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407277777063) (lf 8191120057635816423436) (lf 131407277777063) (lf 131407277777063)) (lf 3424615)) (node (node (lf 130304007577771) (lf 1116987273641803820) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724066449) (lf 136354072559706) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056439) (lf 5903651740395191353366) (lf 2056439) (lf 2056439)) (lf 837769595309211702))))) (node (node (node (node (node (lf 548875) (lf 109963377696822) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 837769592020877366) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734800) (lf 136354475212896) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056403) (lf 6125039690877872898070) (lf 2056403) (lf 2056403))) (node (node (lf 783713206245867654) (lf 123154362794070) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 105015777091751) (lf 112162668904506) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 1130507970812559392) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 7305703374689027883040) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 102265050841116) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 1117018059967332416) (lf 5570650179) (lf 5570650179)) (node (lf 141302345490593) (lf 999910175803162698) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473729) (lf 8560145030894435418160) (lf 3473729) (lf 3473729))) (node (node (lf 6778363941) (lf 837764094462738476) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045380) (lf 123158993305676) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 127008828350631) (lf 1044936278015803404) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 1597579) (lf 981886982677020730) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 100062672191542) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1130494775330652172) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 8191147084731138834454) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321755) (lf 1130500274633703462) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 8560289137286418513952) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 981894680399265820) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 116561655021652) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 765688905285664780) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 8191237178713918963774) (lf 3342667) (lf 3342667))) (node (node (lf 819750800901554310) (lf 918844286689706028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608659657) (lf 720658405899026452) (lf 128108608659657) (lf 128108608659657)) (lf 3449251))) (node (node (node (lf 614411) (lf 125351036977163) (lf 614411) (lf 614411)) (node (lf 1369129474381430828) (lf 100062672371766) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 120960776315076) (lf 138002265882644) (lf 120960776315076) (lf 120960776315076)) (node (lf 141303956054201) (lf 8560262110191096102934) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5972959255) (lf 16644104312) (lf 5972959255) (lf 5972959255)) (node (lf 4094124061) (lf 112155958018112) (lf 4094124061) (lf 4094124061)) (node (lf 15101305037) (lf 1130525563669954602) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 954848890023739420) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 14631370842) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076771388835266596) (lf 7305586270103599759372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408215)) (node (node (lf 58827831861283) (lf 8043735273822407524396) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871693) (lf 1026940568519524438) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 909815090625380372) (lf 7315693645) (lf 7315693645)) (lf 3441023))) (node (node (node (lf 112711552966797) (lf 112155958018059) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 109963645550650) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1130493676758532122) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056413) (lf 882806692369694746) (lf 2056413) (lf 2056413))) (node (node (lf 120407194837147) (lf 819740898383806492) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 123151745466432) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269373598) (lf 138004682702958) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424567) (lf 8781505954281794551846) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 125354795368476) (lf 2885984291) (lf 2885984291)) (node (lf 126457260597382) (lf 954875278302806092) (lf 126457260597382) (lf 126457260597382)) (node (lf 61029942616103) (lf 7453223273088327909388) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1008926170412744794) (lf 5302214727) (lf 5302214727)) (node (lf 16040902830) (lf 882809985133166612) (lf 16040902830) (lf 16040902830)) (lf 10469212171)))) (node (node (node (node (lf 1161964990027153418) (lf 981884780365135883) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1062946280693907620) (lf 8486340043499488362550) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 136354743648356) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 126453166162006) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 8486457139288823463994) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 999887086058979360) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3350935) (lf 882806692772347936) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 954848888547180572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 868416) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 1130534362313244752) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178821) (lf 8191327243009885143088) (lf 3178821) (lf 3178821))) (node (node (lf 11611185285) (lf 9150422824656682041388) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 9150611993433217990732) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266394310) (lf 7453376395475658784780) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244399))) (node (node (node (lf 7158066364012550996100) (lf 12483387450) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 13423263798) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 1130512367516958732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 999900282413105174) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838725143) (lf 15033171979) (lf 5838725143) (lf 5838725143)) (node (lf 11584834534455804051498) (lf 1116994970223198266) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321749) (lf 1130514568285077542) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 8781397866791225835556) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 13423050780) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1035944475950366804) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 882782497342128140) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 8560181067388035842110) (lf 3178833) (lf 3178833))) (node (node (lf 8486322024707295297670) (lf 109962706370604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 9150566961834990714964) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108541542600) (lf 101165136265236) (lf 128108541542600) (lf 128108541542600)) (lf 3187075))) (node (node (node (lf 1663115) (lf 524299) (lf 1663115) (lf 1663115)) (node (lf 11879694480) (lf 8412697182392592056374) (lf 11879694480) (lf 11879694480)) (node (lf 52232641470535) (lf 1130493676490096662) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410315055288) (lf 6272613645666841002010) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 729109) (lf 774704902110019612) (lf 729109) (lf 729109)) (node (lf 1564735) (lf 112157300195392) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130507971886301232) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 7305703377987562766374) (lf 3457321) (lf 3457321))) (node (node (lf 4362346525) (lf 85769021210652) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 15034024032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 6051225687487578062860) (lf 125909316706469) (lf 125909316706469)) (lf 3391835)) (node (node (lf 90068884532267569981440010) (lf 954857686116761644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 1117012562409111638) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 101166210138132) (lf 15906676909) (lf 15906676909)) (lf 819740897712504843))) (node (node (node (lf 7527046286980976582794) (lf 13691314252) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1507506) (lf 981886979388473402) (lf 1507506) (lf 1507506)) (node (lf 123709622493385) (lf 138001058578458) (lf 123709622493385) (lf 123709622493385)) (node (lf 140754267504860) (lf 8560262112390119358490) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 102815008776339) (lf 8412535038512355262492) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 136347495612480) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 1130517868430622782) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391803) (lf 8781695105466144456742) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 6863008545114027376684) (lf 6644129827) (lf 6644129827)) (node (lf 128106595147973) (lf 1008918473160179788) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118798886) (lf 8191102043237306908684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 1026940568922259546) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1071961172301299732) (lf 974947) (lf 974947)) (lf 109962705862667)))) (node (node (node (node (lf 1335429) (lf 12214255627) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 109963377115190) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 137998105485324) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 828753600967917590) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 136348502523990) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 1116994970223034426) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1130496975964553252) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 1044936279357980704) (lf 3383707) (lf 3383707))) (node (node (lf 87971467575436) (lf 1026906483658850332) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235342531) (lf 112163608510540) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191888) (lf 1071978764957499486) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211591) (lf 909834889216999492) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284114751620) (lf 94563771875372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 136353133035596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 7969903243938975268876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023))) (node (node (node (lf 107763146522757) (lf 112159514787904) (lf 107763146522757) (lf 107763146522757)) (node (lf 12819226795) (lf 112162400469046) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 137998775795732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 8191210135125922136086) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86871553228934) (lf 15301959780) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 13422477376) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 8781442902787499622436) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 8265060165114212745244) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 119860189937750) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 972854491231715340) (lf 15504007331) (lf 15504007331)) (node (lf 3342675) (lf 8781587032269226901566) (lf 3342675) (lf 3342675))) (node (node (lf 7046832167) (lf 918828887755554860) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939109294114947140) (lf 1026937270387376212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535475786) (lf 747682203089190932) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3416479))) (node (node (node (lf 1207006483456303114) (lf 116561655005195) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 3959840787) (lf 9150593966940080570422) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 138001058545686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 7305658335394219212826) (lf 2056379) (lf 2056379))) (node (node (lf 50029725442067) (lf 774704903586414620) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 981901273039798336) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 1130517867491098672) (lf 6510338135) (lf 6510338135)) (node (lf 3326251) (lf 8781442903887011250214) (lf 3326251) (lf 3326251))) (node (node (lf 123705863954589) (lf 981870487788011548) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468220762757849154) (lf 1117019164847833190) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 130307497435301) (lf 828747003226963980) (lf 130307497435301) (lf 130307497435301)) (lf 3539291)) (node (node (lf 6862972516324592599178) (lf 1026915279752052780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 125351439925334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960551) (lf 101166881308692) (lf 7449960551) (lf 7449960551)) (lf 85766202163211))) (node (node (node (lf 1187975) (lf 116557561380948) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 102261695447098) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671304) (lf 1130517866014703642) (lf 123159866671304) (lf 123159866671304)) (node (lf 210014640652382) (lf 8560027928508030550048) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043492070650799079562) (lf 900822190524940316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187618913386528) (lf 14630469696) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332287299617) (lf 1130534361105285182) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 8560262121186212380714) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 8264961094718503436332) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013061) (lf 1117004865827684428) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608643239) (lf 7305676342096147333132) (lf 128108608643239) (lf 128108608643239)) (lf 3539301)) (node (node (lf 90673421238059478307602444) (lf 9150611975841031946284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 184723389923404) (lf 126458467762266) (lf 184723389923404) (lf 184723389923404)) (node (lf 811059) (lf 999917870841004052) (lf 811059) (lf 811059)) (lf 1008900880973791243)))) (node (node (node (node (lf 1335431) (lf 102260353220619) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 981884780365217846) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 138003608412254) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 828759098526138390) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 119853881704459) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1130514568150859812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8191210140623480274976) (lf 3162383) (lf 3162383))) (node (node (lf 120957017759884) (lf 1116978477548437532) (lf 120957017759884) (lf 120957017759884)) (node (lf 55531042021443) (lf 1035940077903855692) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397715736690848) (lf 693631310173995020) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3342663) (lf 999913478834339920) (lf 3342663) (lf 3342663))) (node (node (lf 6912663591) (lf 1035922479140831276) (lf 6912663591) (lf 6912663591)) (node (lf 119860459298954) (lf 1035944469373567060) (lf 119860459298954) (lf 119860459298954)) (node (lf 7047274597) (lf 8560262104693537964044) (lf 7047274597) (lf 7047274597)) (lf 3252619))) (node (node (node (lf 1138699) (lf 5771886603) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217476) (lf 138000118136852) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 7674728322658879438870) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214780949) (lf 1106026) (lf 2214780949) (lf 2214780949)) (node (lf 1126004372998013082) (lf 13422641216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853205) (lf 1130511270018580522) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 8560145024297365651492) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 9150503880653881835548) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 13422641238) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 5682272791614206427148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 8560289153779092930622) (lf 3473749) (lf 3473749))) (node (node (lf 860209) (lf 918828889097732140) (lf 860209) (lf 860209)) (node (lf 130306155323595) (lf 14227947604) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 765699900402040852) (lf 1941613) (lf 1941613)) (lf 3539325))) (node (node (node (lf 112711552868493) (lf 125357748158475) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 9150611981338590085174) (lf 1466515) (lf 1466515)) (node (lf 5973401685) (lf 1130517865746268182) (lf 5973401685) (lf 5973401685)) (node (lf 761917) (lf 7305676349792728727578) (lf 761917) (lf 761917))) (node (node (lf 85232590957989897477251082) (lf 8486276978811053899804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 860289795624386718) (lf 116555346772032) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105784551419033653416149022) (lf 138001461477438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 7305766428382346068006) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821505680) (lf 8486511165991677591580) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 954875276960628812) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062975421309026468) (lf 8781343810401557757964) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163)) (node (node (lf 837765199679471754) (lf 8265123224305089069100) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 868438) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 104465953177620) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 981870486713761803))) (node (node (node (lf 1433739) (lf 14227767307) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503480342) (lf 13423296570) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 1130494776672829472) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 8191102054232423186464) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 123152416636992) (lf 5570601027) (lf 5570601027)) (node (lf 12986944727638820388896) (lf 1130517868967493702) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3350935) (lf 972878686393663536) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 9150404810258172526636) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211819716) (lf 119860458373196) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805324288199) (lf 8781415867995595816972) (lf 135805324288199) (lf 135805324288199)) (lf 3457383)) (node (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 125359358771296) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 6125012669280108625942) (lf 2023651) (lf 2023651)) (lf 837769595577647158))))) (node (node (node (node (node (lf 286739) (lf 954863185621057590) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 8043618185729653817398) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329702032) (lf 126459138850916) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056371) (lf 6493974572352735019030) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 123151745466379) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 9150503897146556252218) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 1130512368859136032) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3252619) (lf 8191147090228696973344) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 9150422815860589019164) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 126450951569472) (lf 6644392003) (lf 6644392003)) (node (lf 123709890961617) (lf 1130525565817438282) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506497) (lf 8781505959779352690736) (lf 3506497) (lf 3506497))) (node (node (lf 11611185315) (lf 8412553061706957799468) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 7305766414088694906892) (lf 135805726941351) (lf 135805726941351)) (lf 3506539))) (node (node (node (lf 1335443) (lf 1035930177937129530) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 12214337590) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 1130496974353940492) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 8560081966206000955414) (lf 7986798647) (lf 7986798647))) (node (node (lf 945853788618670227) (lf 1035951068926492768) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33539064422427) (lf 1035930175990972474) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 138001058676774) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1008916278163537948) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 981901280421822548) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806339) (lf 792710503452540940) (lf 6778806339) (lf 6778806339)) (node (lf 3375437) (lf 8781532989073698357310) (lf 3375437) (lf 3375437))) (node (node (lf 1035923583015338118) (lf 954873083708735532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140427) (lf 8412697198885266473044) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835915977) (lf 738672804676943892) (lf 136904835915977) (lf 136904835915977)) (lf 3473785))) (node (node (node (lf 1155211) (lf 7114063883) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 12214517814) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 138004682096660) (lf 52232775721031) (lf 52232775721031)) (node (lf 136904835801273) (lf 8560289131788860375062) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 729111) (lf 16643981323) (lf 729111) (lf 729111)) (node (lf 4362575917) (lf 981896874993221696) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130534359763107882) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 8191120071929467584550) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1117012567778066522) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304034852) (lf 7453160222693544607756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424599)) (node (node (lf 90067113590792198824411146) (lf 8265096202707324796972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 1035947767908483158) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 972865486348091412) (lf 7315693613) (lf 7315693613)) (lf 3473791))) (node (node (node (lf 6346382602072256233604) (lf 981896878013235276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 918836583665762362) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 1130494776270176282) (lf 6510288981) (lf 6510288981)) (node (lf 2105581) (lf 7305766421785276301338) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 900819991501651996) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 125351037157440) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15034212510) (lf 1130511271360757822) (lf 15034212510) (lf 15034212510)) (node (lf 3473719) (lf 8191327237512327004198) (lf 3473719) (lf 3473719))) (node (node (lf 3422855203) (lf 126454307012636) (lf 3422855203) (lf 3422855203)) (node (lf 126457193447558) (lf 116561923440716) (lf 126457193447558) (lf 126457193447558)) (node (lf 57731273252903) (lf 6494001588452941152268) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 59926672416811) (lf 9150566939844758159404) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989323) (lf 123159932829786) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 972881979022753812) (lf 958563) (lf 958563)) (lf 10470121500)))) (node (node (node (node (lf 1106053) (lf 981884783653765174) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 837769593363054646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 15435907174) (lf 6107619411) (lf 6107619411)) (node (lf 1126035161941164210) (lf 8191075027137100775446) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14027071633) (lf 7114244107) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 954865382698156090) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 1130525562998865952) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 891813892027105312) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663780156267462668) (lf 85767678853148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235326147) (lf 136347495776320) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 1130531064315183192) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 8560262124484747264048) (lf 3195205) (lf 3195205))) (node (node (lf 15369347237) (lf 109962706026540) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 126457528238156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 7969885229540465754124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1116994971229945914) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 8043699250522946633782) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 1130514566540247052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 1044936278686892054) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 15033524320) (lf 5838921751) (lf 5838921751)) (node (lf 11584834534455804051482) (lf 136351925076026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321741) (lf 1130517866820010022) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 7010555471708161441828) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 7822338307344378200092) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 116561655185492) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 891789696731086860) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 8781541996272953114686) (lf 3211601) (lf 3211601))) (node (node (lf 3288653861) (lf 13423181868) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 8486511196778003169364) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093896) (lf 855766396733407252) (lf 136355080093896) (lf 136355080093896)) (lf 3219847))) (node (node (node (lf 1155085) (lf 1138752) (lf 1155085) (lf 1155085)) (node (lf 11879678096) (lf 119858981978166) (lf 11879678096) (lf 11879678096)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531562716496056) (lf 7010483408616565243930) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 729121) (lf 900814493943431196) (lf 729121) (lf 729121)) (node (lf 35738356244535) (lf 13690830912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130512369932877872) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7969786164642314584102) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 10469687324) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172896167501956) (lf 125357748207716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 6125012663782550487052) (lf 130307766132933) (lf 130307766132933)) (lf 3440987)) (node (node (lf 102816082665643) (lf 116559775957036) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 1026943867054456918) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 972868784883023892) (lf 15906480301) (lf 15906480301)) (lf 819740903416971292))) (node (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1458340) (lf 1008908577555349562) (lf 1458340) (lf 1458340)) (node (lf 136904298930389) (lf 1130507970409906202) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986864223) (lf 6125057710773940551712) (lf 7986864223) (lf 7986864223))) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047702576) (lf 1008926169741606976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690018385) (lf 1130525565012131902) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 828759099868315690) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 819749694476828716) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 1026932871938097228) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214755541699262988326) (lf 8560036924712169029644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424613)) (node (node (lf 90673421184014633310388236) (lf 9150593961442522431532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449862223) (lf 125358956118106) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 909834881834975252) (lf 974931) (lf 974931)) (lf 954857684640038923)))) (node (node (node (node (lf 1597573) (lf 1116992772206690358) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 918834384642506806) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 137998776573974) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7969741119849947774998) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1008926169741606923) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 8265123232001670463546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1130500274499485732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7231979448788838760480) (lf 3178765) (lf 3178765))) (node (node (lf 120957017759898) (lf 1035913683047809052) (lf 120957017759898) (lf 120957017759898)) (node (lf 14161633475) (lf 981896882375311436) (lf 14161633475) (lf 14161633475)) (node (lf 8302034753247350751392) (lf 1130534363252768862) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227975) (lf 999906881764573252) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 981879282807078956) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 981901273039814740) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 8191264172823892541452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091))) (node (node (node (lf 1237127) (lf 116557292929088) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 8043735279319965663286) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237843) (lf 137999044263956) (lf 121510599237843) (lf 121510599237843)) (node (lf 1693419988264583256) (lf 8560145016600784257046) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100065692762246) (lf 15436144742) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 119860189937728) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 1130500274902138922) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 8412634117704157593628) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 123158724870230) (lf 125908377215173) (lf 125908377215173)) (node (lf 1035953273856082082) (lf 999876089398591500) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375445) (lf 8191327250706466537534) (lf 3375445) (lf 3375445))) (node (node (lf 860199) (lf 8043699245025388494892) (lf 860199) (lf 860199)) (node (lf 100344827939107644646129676) (lf 125358553464916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535475754) (lf 765696601867108372) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3441021))) (node (node (node (lf 1207006484530044938) (lf 13422878806) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1499315) (lf 8486529194683838267446) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 1130507970141470742) (lf 1777753) (lf 1777753)) (node (lf 958557) (lf 7453232287984164061210) (lf 958557) (lf 958557))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 1008922871206674496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001951) (lf 1130525564072607792) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391789) (lf 855785095410728998) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 119857237147676) (lf 123705863938193) (lf 123705863938193)) (node (lf 1468229558850871362) (lf 1638506) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1062977070778040516) (lf 7010456379322219577356) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178845)) (node (node (lf 783720904639398026) (lf 94565114232876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132620) (lf 15301640278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 855780690384781332) (lf 7449960527) (lf 7449960527)) (lf 85771235622940))) (node (node (node (lf 1302673) (lf 981901276059746388) (lf 1302673) (lf 1302673)) (node (lf 11437260579116744491030) (lf 12482773050) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007636) (lf 1130525562596212762) (lf 136354476007636) (lf 136354476007636)) (node (lf 210014640652350) (lf 6494001599448057430048) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8043618172539944263818) (lf 7527109337371195686940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 1117012562409111616) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1130525565414785092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 855785096081817648) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 8412535047308448284716) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 8265123241897275113548) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726957799) (lf 7453250294686092181516) (lf 135805726957799) (lf 135805726957799)) (lf 3359079)) (node (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 184724396580942) (lf 14630600794) (lf 184724396580942) (lf 184724396580942)) (node (lf 679987) (lf 1044953867785797652) (lf 679987) (lf 679987)) (lf 11543830572)))) (node (node (node (node (lf 1597575) (lf 102263910219834) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 1008906378532094006) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 76973665845260) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7010555464011580047382) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 119856096428122) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 8412724206189379584058) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 1130525563267301412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 8560145022098342395936) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 918844285615964188) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 112163608674380) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746396616225063072) (lf 720652908340871180) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195211) (lf 1044949475108126800) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912193109418018) (lf 94565114052652) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981896882577490058) (lf 116555346788436) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121032807) (lf 8781623033578455236620) (lf 8121032807) (lf 8121032807)) (lf 3375481))) (node (node (node (lf 106507) (lf 119852807749643) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 981884780365398070) (lf 1450033) (lf 1450033)) (node (lf 120960776315090) (lf 138000520839188) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775325369) (lf 7674755344256643710998) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 188437) (lf 868363) (lf 188437) (lf 188437)) (node (lf 1126002723126591642) (lf 1638464) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 1130512369530224682) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 8781505953182282924068) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 8043735265026314502172) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 1638486) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304280644) (lf 6124994649384040972300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 8781695118660283990078) (lf 3490133) (lf 3490133))) (node (node (lf 1333122667527847972) (lf 112161729380396) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082829) (lf 1117009263874359380) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 792721498568917012) (lf 7315742821) (lf 7315742821)) (lf 3359103))) (node (node (node (lf 95118293049477) (lf 1638535) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 1130525562327777302) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711431637323710524) (lf 7453250302382673575962) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 14227767360) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195679) (lf 138002669437008) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 7969849215037097885734) (lf 3309873) (lf 3309873))) (node (node (lf 123156108132496) (lf 1008892085552283676) (lf 123156108132496) (lf 123156108132496)) (node (lf 109964519030918) (lf 8043735291414593568844) (lf 109964519030918) (lf 109964519030918)) (node (lf 1062977070777794724) (lf 6272613637970259607564) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375457)) (node (node (lf 1417261) (lf 8412697176895033917484) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 16643981398) (lf 5436465223) (lf 5436465223)) (node (lf 1958118) (lf 118759604551700) (lf 1958118) (lf 1958118)) (lf 981870490002604060))) (node (node (node (lf 1302663) (lf 1117009265149542484) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 8043699252721969889338) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398278171) (lf 1130496975696117792) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249009888) (lf 8560036935707285307424) (lf 17249009888) (lf 17249009888))) (node (node (lf 18143888236565) (lf 8264979100320919928860) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 15033172032) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1130525565549002822) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 1044936280431722544) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 837764092986343468) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747652) (lf 9150566957436944203852) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 135805324288167) (lf 828759097855049740) (lf 135805324288167) (lf 135805324288167)) (lf 3359083)) (node (node (lf 130303739125925) (lf 900822192269770806) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085524113) (lf 9150612004428334268512) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 6272586621870053474326) (lf 2023635) (lf 2023635)) (lf 100064618348598))))))
set_option maxRecDepth 524288 in
private def p32301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15434e87ad0d2d413e1f483ed19f51a3638e80710d1a1a9a343c687209b1a84038504b85f2412603883570d42411e3ce8716a02b011c329901486b70bfc227835aa087194c274503d8ad20d5a80bcff5046a009c0ee50078ca60fa41f68c9999a63e746674c298092401a46bcf9d19fd1c8e0498099202631a20f4cce50e4607a481e4685809a02120f4d035202e08e401c86650caa194c142901f05ce069403d811f028e04fc015816302de04641d08685190231ac6148c97196e335c6698101090607a446b46859932410c34281e103ca308a821c1b91939326633281190ca6309c64a8c6918fe330466281eb0202120c46b4723847200e4391816f193240f2820c79d0d511b7e58685d516111a26354879d0d41091603886a5048a1a2436f503f8082010c634503d8c0e09b2391c723047200e43039041034940b622780b0999308e401c8c99850a0692391c6630472011c81e820d19ca194c00a80270056404c64c8077023e051c035806707420e8c07e8723028640fa391c0272026010c1119043199206e46358cd719a602641f784830b660e4c39180da8d6f1e3c35b46858446010c1f485b303921a143674cc998ca327c8168c9c993308e432a82e7050a32640dc8cc8a087198c11c903d041a1954821904585ce0a141498c54a087009c809802b0ca6051c0a183a118a631346248c5b18be07842d9848313c540fe81f8c50a0830a14135503f996e31a46628cc1043a0104816c09907de120c816503d8caa05dc0ee4ce585c2401467250398ac20d6a802c655050a0b7a170c2e1194206c465a42e1a07240141018cdb203a00e411c816f05c2069281dc111204540e680290352052324481c814318c202f46235039a00a409c81a50378f5e1aca81ac6630caa083c109804b046a40ca7fbc0771fed40ce0b881dca0630e8c3298f9d07860efc6808cf91a1a0be434084e91a2d1c4e3d687128d030f7c09680710d3a1a8434086870e5a1c5c1f984d106a940be3d7869ea05b036c35986858d0a40ae34f8070a05304e4813c655204b08bc1715005a00a3392391c6b70f1e1c8a811c6550ca6408602480f6a03f195409c82e2a03b06cc65a5013827e3fd2355c6ab0f1e1b1a802d013200a405c66386650caa0b8c03b807b027e04e41238cdb03c207946508c33005e045c0335013a0260a1480e50138caa0b7a802d0050caa407c1715005a026401280fc239203b08bc80dccb50366336a802c653028e050c09f81391a2e31848028d091f3a340422789d0a0331f043cb50178caa4036025900ca02b0efc1ce46c98d121b22809c6650cc2194c03d8147027e04e468b8c79192213642698483200634241ce88d513a604641df851aa0231f0c3c0c7b50f0102ce14380b2a01f1b2403886890d49401e32a8653200d403611a81d8a0170a1c16f50098092401e04e80faa00b31e464890030cca194c241811711ad400e07f8c46a003194c1f583e71fff34047ce8d089ffb3fe46504ffb807208e47fcc16f03493fde03c82e29feb19543298ff3809203ea7afc6191ebd0b861428ce485bf0b8404182de8dd30cc4264843c8d271a4c374417b82f205ec3074ff1815e067470b4fef88e23fb62d386489fd710bc39f86370d231a443d44fe98962053c27c4fe781ae042a7f2c79f1fc71a543df8fe18c3219e27dfcfbf0dd51a3e3d1868f0e060bba7e5c25704d913ee32f84fb1f961eca7efc62d053e19327eec15308c213e27edc6950dfd3f6637f8fd78d2a1efc7e94fd582e200bc0ca4fd38c4a19e27e8c2f104f63f3e37f86e18f821b827e6c7391f971ed43b04fc98c2218da7e3c4bf0cd93f16057827a8f371e6c2fc46bd8d7a1cee3d2873a9f87028c30746f38ea61d9c3794fc18e6e1d2e3e0874a9f7f1f043cf4fbd8d1e1b9413d4fbb8e6e1d0e3e087429f73195415d82bd04ca075a02dc4cd00b6055c08c4fb782fe08dc0eb4fb58c5211847d9c0af08a53ec611981d69f5f13242e5833d07a13eb6237867d0c913eae3d187a50ec53ea62ab866b08793e9e31282d304f13e960098029068d3e8e0b98171057d3e8615d82bf009605c411a81d69f3f0c441cc4f9d809a0c441d04f9b8cfa16c215fc655057d15f63c786aa8ae715cc2be860e9f3309641354f978c26151c7cac65f0ede1e943db4f9382e605d4307435f80760d7a7c8c04d07413e3e09d84e29f1b18ac3274f8b89a613ea0b0c4c507b5056e0b0807702b53e2623986509f0f173c3364f85811a09327c1c2310bc50e6602683988a17144c285866c9f03101c03b84e486c300ec1b4830906c13dfe09d850309c93df632f82ef0f661ed43804f7b8326062c0164f798c3e11ac31b4f77899a19b27bac4a907161704243865f0e963dce3e087b09ee305dc0ea4f6f8c2218d42a08f6d8f421db63da876c9ed7197c36d87950f713da62e78f67898a19b27b2c4a9071612327b1c4a509110ffe1ff80849ec3184430c85930b2e16642e98f5f8c6a19dc7aec79f1eb71f043df4f598c22187423186369eaf029407a4f558c1217fc2c9858d047606927a9cf531762116c5e84f5388be11945d04f518c22187c31b4f4f9e9e0b0416489049e9f246c1628a769e9b2b7c16389ce9e970b2416589a09e93246c16388de9e8f105420b802c855b094c16782c105593d1625284d1081e121a319c6110c65) (ReplayFast.packedGroup 6 0x31a2363c1b1036609d4112811f010601045038c8118f605a415482d70dee1be43ce878f0d8a1b1c0cf90d11921281e13a813b21c2281c50e80d709a623940aa8a1e940f194c32a90d9140d438e2d98cbaa1bf04ec0a38c84a16f42dc86ed0c3018601dc04181b321be407c86e50df80ee020c1268ccc8f331ed43cc85f8a16f430c06180ab0c0e17ec166829d216e437c870c077010606cc1268cd6a1bf04ec03b8083036643761268c80a1b731dc09d8c62a16f09d485b82d121b3195426c8a04a1af0b4c50250c38106435c8614a1d8ca6195450e82d514d9435e0618c7d027632c4041901f21ab19cc65450d381061782841c08300f619540b18169210543462b085e4a19f040402950cd998e30e465050cb8bca336a864c221042e3332863c5890bc943162d98d06a187178465a50698ca641a2860c229198d40e6041807f00f6194c6758f9d074233a401582f7089e40e40d64ff9810601fc7fc4ffd84e6020c03f8ffca17f15840d350bd89e60fda85dc083212315ec2f24c8f991e424285cc3ef200142de329865505a2281a84dcc891f3a321a647cc8f213542d63398cc698f731fc61c8c7a991f04d40a080830186323c33985e1192142ce03b808304994246614813f18ae020c84850ab83be091a84ec65307ce0fac62d8f9d18b1426e09f81350186321284ccccd04ea314a817c00d00e240bc34146d38eba1b4a64bc655192e32dc819c04b20651a960b486a505ae0aa43398fdb18f11a9637b86fb0f3a1d7436286a5033e01c42b083ef1f06400281ad03518f130e60b88c38a07700dc0a280b4a06b0aa466350138742334a388c79d0e211c7637e871c83f3011c32a81f903b13f6e11885e0999332dc1548ccc9883012c8534c3fa15e0bd261cc655009607dc0ed4aad82de33224c4c0bf18811e8e252840f09a2122239cc03921391bb609f90248d9b010c0e341bf9fb630dc0df8c391852012430385fb0cc604d481d9035053a429c10786cb811a42b231bc611213506fe84c90ab186e30a47ed86530c0e180c3318655187e1b340ca863718720524136829f161e2ab45fc89fb216a0b1c84582d116b21c0438187b50f4a1bb439c86cb055e06fc2f585f70aae0c6c19b8bbf094e10b2366cc290c0e17ec013816f20260a7231bcc39186e186461486030cc60524366855713121c0c3d287a30c6d262685989888c6f18643088637216b03340638c34a1670c6c308865321162bcc55e833715ba11a420684a70c6e1a44216508b858e090c17a4c3f809219943298655002600bc07c80fb026a0472366c5990c2242ac61b8c291fb630e40a4909b0f4e1e8c3ca87a50d9a1c0c4c481bf8b32181c2fd90b3037e065c14e9029133f30fc05f8c52931319544c4908b133e0b0417850b384862c32858c2c105a20bba853c655214d41de3e18c6d8f6a1bb207bc0490ca6195407b8665023a013c6149077186a03246254c39986e30a46368c29189602fc61c4c6d8192030c61a4c3798da30da34dc6d30eba1a6a856c22d04994156023808904064152636cc6d215631948568fdaa15f425438150ad8cca02fc0648c4918c604dc1458c67036631ac04681590236080c12750ab8c0e42a60c1826ea14f05dc11981dca12330a484850a598be19cc63050a3845a0692850c635213f197c3d087b50f6542460a08c5f0ce642262f08c609fb742447ed90889fd718442068469094e3faa348c6910e7d42761168ff89f573eac27c509b8c3218d2848c65505be310e84880bf1885402e8058ca4a133181c13750978f861d363da874ca12b1e943d150938d4a01c2848cc6f1852315a81ad0292069423e3a487670f9142363da8738a107077465d4fdb8caa3f6c84150898caa4222845c65513120b444cf50899fb629d2843cc79210b19cc63b4fdb85aa0b4451246eb85de3f6c375508385a6283a840c62309aa19e283fcceb07d233d283ec0490caa076c0ec802701063fd283dc1352075166e2cd8f6e985304f4614507984a60b541575077818602fc61c903b184141d663485b318e5308e0f48c230366329a391ccc5197e1c8c816c131205941a61f583e720d141ce32a8143050e0b9a059c037028602ca611cc2320e308f42f0505da0ba31240908c4a8d8f1a8c36380710bb6067a611c23f20e107ae0f58c23184d41c60d9900a8dbf158436f506f8ca633047ce8cbea0db194c1ce905f07460152833c1690ad2067a64ac79d0d8907ae0f581e5192941860a18287202f00dc05c500b8caa402c0f4901719ca194c6279061023e048c0948c7d18ce407c0248ff5207608d40149035184a328c1d081e5195a16cc4fc50178caa00f4020804318ce328c09f9016a0c307a4627906119ca41ac10e86550ca641b4651906f18fa04e416f82730d12419c2748cab19623e7465685b309b22fda837c0bd187541b632a804b046a07740b88c938372324a835c65307d20fb4834ccad1f3a32aa344c0710d1202c2830c09301324182833c653089e13a465850658f821baa831c08f0a1e057a830d01318cd417e329804d1f3a0e7461683bf19f94176091812918c5308e0f08c22a0b732b42b48cfaa0b3194c6338c730ad23e746384f738bf2197c7b98796a0af19e43dfc65f1ee61efa34ac76b0d2a1efc33c50198bf240643b55055805e019a829c7af0d9d4146090810100e2)) (q (ReplayFast.packedGroup 6 0x15462081e7196e08846478c6b0552306481f811f0106194c32a80710d3e1ebc35986cf0e3e1be46678f9d19a60e348638cdb0b662a6c0e681cb072219c42408485000e05b40b585c901b20b2c7b9438d84420aa4004800b01be0e340e646f9991e0154620903f03ce32dc110811f00e21a843ce871700f6194c37c8cd9185a0d5c17b82ff202530b604185610ac6432a37cc1e700aa42ec66d86f9190219cc66b8145182b030c62946f982761b1e3398cd683cf020c2f08c4d191e0154620903f023e07a462581e721be32146378c1b19ea32ec67781370d8e315c03880990d3e33743d785b309061acc367871f01be036c1c9839505560a9c25b866f00160c1c18290030391079e0f38055188207a46258c4d191e40fc08f8655182a1b1c03886f90d42318c63f879d055229d438b85b3209d1b1e1f486c68df304ec626805503d2310462581e7182a323c81f811f00e21a8c3c786f90ce6436c66282a905ae09cc7fc81b9193d30566478055188240fc08f8c91206a04ec68b900100e21a8c3c786f905ae06e47fe41e780aa31040f48c4b189a323c81f811f00f6194c61681e718f2324481a81370276318468b8099200201c434f86a10f5e1e74359871701be120c6848f9d0742340417b844f06a9079e6478055189a07a46208c4b185a40fc08f81e7182a16cc36380710d421e7438b904f8d8e01ec32986730baa414409d8c891f3a0e848278c86a0a301ec3298d071f3a0e8467f904f85ee0d5a363c6530d8e0fbc8274c37865a15720f3d03f186e079c60acc7f02760ba63398cc483cf0ba408f807700f6194c15486710ce6079c60a86cf0f5e1a7c03886c7209f0fb409d88d6a0733e746834c158486072a0f3c6530caa2a6c1f48481090a01c434f87af0d661b3c38f81cd0396002c003816d02d6077c0f281e7072203647b983a301fa01b460a4c2d988240fc08f90df190a31bc60d8cf5197633bc09b8c2d18ae01c404c869f0f5e1acc367871f19ba16cc2418395060a036c1c9800b01be0c1c16484b70cde0724155900383ce3dca66ec11f185a01c4350879d0e2e194c67590391f3a09cc674844f0d11313602a80830bc207a46208655189a090c53b8b0d0386331c65d8673198a0514650c0c318a1313602a8c41010617840f48c4b191e047c626903f0caa091453b8b0d0bae40d467a4c4d85da01540dc8c4d0186315a632d04f1a020f946844c59a02a33aa626cc9b19ba0a2c7fc4c4ba192086c65d40558106178402a4c3999b215e46674c3585522a5a616c65307ce0fac67586a59f3a33a202ac6a502860154400c801044e08a46544801996a089467a40558d4a04dc0a18801010601ec32a8055196a324467a8d17185a331c0ee817103623282616cc8f18f2010408f900100e21a7c3d786b300f6194c154900301b2037400484831a123e741ce8d010746414461990150d02343202ac6a502862004647865300aa32c46778c77185a33141548c3507d20fb446bc8d71a0d30d66168cc502d2323c63b8041023e01ec32980710d3e1a843d7879d0d9e1c5c0e685b31a0e3e741d08cff05ee40f2616c08300f619540ee8a0f82e206c464f40558d4a050c507805521aa020c0d98c178362325a02aca0f191e015450ecc67036631aa507c3ef191e047c03d8653141e06fc6338a1d207e31a483a80710b663e741d086a120b231c417b879d154f1c5c1ab4a1d991e30e40d88c64941f1a9409b8143141e19cc6424a0f87de047c020807100aa1a743d686970d4a050c3398041010601ec32a8cbb03b207e40ef90cf18551bde3398cba80ab0fbc08f804100e21a843ce87170d3e1ebc38f86cf0d661a743d686970d4a04dc0a1807b0ca61bdc7ce839d07420e8c17b8a0f07e2405450e8055207a30b4080906c80ab0104612810100a9283e03d86530d4a050c09b83ef023e0104038869f0f5e1acc367871f0dee0e8417b8f9d0d421e7438b8a0f143b31f481e8c86941f1a9409b807b0ca6050c1f7811f008201c434f87af0d661b3c38f86f7073a0e8c34e87ad0e5a19cc67684f307e51bde02083ef023e194c32a86f70ce632a48418c1b19d6120c2d98a9b03920e4c1ca82a7055619bc50746f78ca6195437b8c84940f16cc54d46f799120aa42d9848315351a96352808300f6195462786f718a207740b881b118991bde352808321121a94627821f1002317c84e86f7191e31240208c17023e020c3298655140e316c24185b3153619bc33982a70556315c80f8c4b00e21a7c3d786b30d9e1c7c0e48393072a283e2e48009060a0c1c7b9810301b5281e37b8c8f1892010403d86531f3a0e8462c82f70ad20d5c38a87af0d06003404b8c3490031a9464786070bf619540a38145053a315c6248c4f036606c46298c4d1872314415490d318c220040ce85d5141d20063528145189e06cc62990d3191e31240a38c570362313461c8c5105521bdc0208225023e200463086530c0617ec32a81cd154e1b3c2cb87af1f3a1a7c62d83e900e120060a286a5189e06cc62990d3191e31240a38c570362313461c8c510552195455486530c0617ec63085970b663e7462d46f7810601ec32a816302d2077462846a58c0e17ec05580c3218642dc86e82cd053a1a92363c65307d20fb484d46a584ea0894647811f036606c436390db18d6319461c88010d4a) (ReplayFast.packedGroup 6 0x13432983a10616007c1ce8663045a1c8c042808902c1318e11d90c698b308b42f04c398bbe2a9e0d981b71871079e095804103cd283e3e1867480af015c413c05520851b16663804b214e32d40d890cc873f0e7c340c23b0bc10e7e7ed8ca1209d07ae10d82251949079e04c80d584ea1a2202bd00303d6015c06a80b919de07660ec81e68173010409582a91a2e088c3298f9d19fe0fb403886a10f3a1b1405c839f19ae1a0432a85d515551a0603886a10f3a1c5c34f87af0d9e0d5c0de81b900160be46898c9f038e33dc0b785530066077c0ca439f8ca63e7468b8cff07da088c038869d0f5a1a843ce87170d8a02e401c869f0f5e1b3c3968055045a1c8c685839f06ae15840d381630baa07321cfc04d0ca60bdc1cf838987460fd205ccd17044633fc02a86030bf61954658859702d215a40cf882704e609d405c8c5e81ab07ac02b8cc5009a429c65880d5009a08ac50741f9845607e202bc1eb1a0e015c677838903cf079c658438983d6076606a816b80aa409a02bd00303d6345c1f48041025608a4038869f0f5e1acc367871f00ae310466285b3055205ac0e6800701b1015e80181eb1a2e0fa4020812b045201c434f87af0d9e32c402b8cc50b660aa40b481cc80af07ac65890031a2e0fa4020812b045201c402b80d58366335a02bc04b0d3e1ebc341869d0f5a1a5c0f580410caa08ac0fc81d903ba30c40ef816300ae014c1c480d5001907ae0f5900320da2a9c63186870446013485c812d0082194c038869d0d421eb43ce86970e5a1c5c64381e9199a31ac3408caf18b1321e80190b9008204b40f5906d154e318c343822300e21a843ce87170d3a1eb43968055045a1c8c65e8ced200a337a631c12d0082318c1168c8698c708846318c878ce642e411080710d421e7438b869d0f5a1cb434b86531f3a340466d8681009a194c6438caf83ca306402b4c638ce6015439190b900e21a843ce87170d3a1eb439686531f3a34043408d0c954f400c8368aa718c61a1c026865307420bdc10a8f9d217204b402080710d421e7438b8caf045e3ff48288569194d32be801868718d640f46544c63809a194c1d082f7042a3e7485c812d008201c433986a10f3a1c5c85c8d0109b20d52553c1eb2006318c34382230ca641b47ce90b9025a0104038869d0d421eb43ce872d19722a9c7fe4ca7a016329a553c6c50e2e013402a865309a61a04657839d0742007c17b8085154e0ff42ea8c029973400c85c8041025a07ac6318687044601c4350879d0d8a1c5c34e87ad0e5a194c8368f9d00aa1c8c65c8cbd8ca63e7402a86550d020b8c6744cb9995e33f2391c04d0ca61c8a657c22300aa19546578ced02d215a41738273033d318e801906d03d604b4020867318c53206185808907b5318e11090b900e21a7435087ad0f3a1cb438b901b0ca63e74680804d217201543408d0d0e470244354ccdd07411a06026865309b2134c1aa83f305ee0e8c1cf41eba006015432a81eb0d02310465d823905ce07a4149902918a91a060f586810d5208d4115870d995206cc66646a98d0241b4329804d0caa077401583a08d0f339467a468183d6194c8368f9d200642e40968041198e328c65d82270d521a1c34046a983d632ec117904e8d031aa402a865505ce09cc3918c5120e632e20f5d06d009a400c85c812d0082194c3319031042a0e741d083a30056005c17b830b210631041168c63197a32dc3408c8100e2013c34e820f0f5a1a5c3868057064207ac29c8194a10740c4841822b200619cc80d5083a00642d2818d0032062310485a506f803a0212818d003059a200483690b9025a0104038869d0f5a1a5c339804d008201543298655198e07640ee81df00560e7c1d1903100ae30ca836c48320de41b46758239045e3382836c483200641b2837d0030906015432a906d05c633aa836c6731a11400e80185e1046208ec66b905f836632c282cc3dd05fe0d5a507c655214e283a801c5e1047608c410a807d090604b4020865320063e741d082f70bbe15847fe905187d64122827ccb7202706cc6515003847608c467050018e5a0fd27ffccaf036633527feccab0366333a670ccd3195b06cc6564cc38caa012c0ee801d0cc6195402581d903ba02140b88cc299bb007c0424a0f83ba283c6584cc38116084a65fc655009608dc0ee802b0ca60e82650c2370bc11a060208680993b1954660804b214e08dc0ee8cad02e206c464e4c8f9a2e113c6304c87986640546864c838396342262cccef19da30ac2418c58990333146138cc3090640546604c1d9a02321c63283e30202417a353c673218919c66168cba890b1a9c03841cb8ce6341a0b5c4ab055216cc2418485071a072c0e68391183a19c4165816a98ff34043398cfe8df31be4110822319d2431c67a46f9988232ec65f90c70df1315e37c8c5698df194c7ff4c6b8ca633a46778f9d090633aa631d06f0906331262bccbb044633d262acca118fd120624083a0989b320c0618c5485d340fc17480df01324292174d03505520ba2616c2e9198d30661d1839c80ab42cc02a416d80ee020c125416b82da05ac2e48f72982b06fc83a8c78872b16cc1ca46f984424302240c6a10f3a1c5c17b802b217e0d5a0f3d00519c101560f38055199a04e40a18c15190101560f3808300aa401c2f08cda80ab))) (q (q (ReplayFast.packedGroup 6 0x2e40e581eb043232a20e5c0b9008201c48098cbf046e072a05cc097199a32dc65f82370171120667583a98b662fda1d3c057060f194c32a8a9c83f3335c2278c5283b3194c5fb85d517e902e604b804103d6072c038409780ae015432980970072310411680b903b20e9c2f090b9060e1a1c1f481f9012202142eb889e860f42e418343a783b208b41a883e507d607e43918fdb18c907e63298d0b1a0631ac27241d98ca60f7c1f183dd071231bc2728c6318d633ea05cc097045a01540fc80b9025633748148cbd0d4902e60fc8097045a310401c805701a6015433286530caa02e481482e7052617846728c5503b202443918085008e227c08c85b30fbe32240808c2e83b3322c0618c5c817302e40fc8097045a310401c805700aa178424083a9074e0762240cced0d0e0244391848101090e9e32986550cdd076637b8cc68173025c116805700aa194c32a80b905ce09cc7ed8ce50d8a0e9c27481d88d8b02e404b8055045a1954173829303f2310402b804118ba3144391822318b601c41538c7b0d3d0e9e02086530132113c5e485d90d1102e60fc8097045a310402b804100aa178462b80710d3e1ebc38f83a70172025c11681f90bc200e402b80550ca61954362866f855220943398085012234321d3ccbb19da1a1c39182a719d507e604b822d00aa194c0fc812b19ba40a4155c4e90d4907e60fc809700aa08b432a82aa83f3025c02a83a703f21a041d4904319dd12060e38cea87533104183c05700aa194c182c4e90ca6195467f8cc51a2e3e741548a071a0d07e60208097045a0e9c37c80710d3e1ebc38f8c4100ae194c32a8305060e306c65d868719d23e740fc8cea874f025c62080570082015432983a7060a315c038869f0f5e1c7c05c8cbb0d0e33bc15384e518d633aa05cc69f0f5e1c7c04b8c4100aa194c27480570082345c66280b9054e341a1d3c097045a310401c80570082194c1828c5700e21a7c3d7871f060e32ec34382a719d601342404307812e08b4620803900ae034c02a86530caa0c1c0468085104a19cc81a4307899e19cc61a430598b2025a155d02905ce40141498c4c854f0bfc1ca41f98b6607e454d8393060a0c1c15582a70cde0e9c1d48f728d8b19cc36246a5825604b467741cba1a21a843ce87170d3e1ebc359905906ae327467540dd8c223d7a04bc055204e015c329809703963f6c83f80dd0d49072e04b80550ca6072c2748cee8397072c04b8ced0122306c6548057008201543298655025a3f6c400868700e21a7c3d786b30d9e1c7c06e8ce900763e7467581c7010a08ac65d81690b660e5454d81c907260024182830705560a9c33785c901b612dc7b941c78ca6012c871889e81bb1a1c65486530c0617ec1a880dc812f0154329809709d2071a1c6c65300aa139402b80d30cca319467e804d073a40547bf83f90232307449241c78ca63f6c85c8d1707da0fa481c8c7e812f209c04b40dd8b2e320a04bcfdb14f604ac02081cb1fb6200403880570ca6195404b83511f3a03740e382a90d4e2a6a0e3c03b00aa19cc6858cc5012230c206ec12b008201c434f87af0e3e1b3c35980570ca6195468686c518de02441548169071a0e3c41280dd038e0e8c02880fd03be01b4619409780ae194c30185fb0b2e31fc04b8c838ad22fd204bc69f0f5e1acc095805700821b1415480df012e311a63ec71518f71ebc38f41cb904e072a618c04b04560212174c04d0739072e1f880570082194c1748389039633bc6548ce9025a3e746758fdb10021a1c038869f0f5e1acc38f8c7b03f10e2632983e107ba235a0e5c2e91fb6200463f8a7b008204ac03886531f3a1a7c3d7871f0d6604ac02b8041071230c415480dd01fa072c02a8c7d186930c63298f9d0d3e1ebc38f8057008230c436243898d3e1ebc359869d0f5a1cb409580570082015400480df01b606c415480fd071231f6046815883f30e541c78cbb075607e46154c7b8ca63e7467580570082199433182f700120bec06d8ce7036e06c407e8cf119360db42a9803320aa0f5c1a441cb872a072a618c6731a0e33141c781f9075630c253dccb10ce632d21c4cc7b029e0fda174c04107be3f6c40082e919de04b4038869d0d421eb43ce872d0e2e0fdc26a8cf485d33f6c40083df00ae010406980550ca604ac038869f0d421ebc3ce86b30e2e33d41c4808d14f601341d0801f0052021411580b505d129ee350879d0e2e1a7c3d7871f06a20f7c02b804118fa0d5c53d905b0ad20e3c1ca83ab194607e46124a7b8d421e7438b83df00ae31f41ab869f0f5e1c7c02086530caa345c6848cb50d8a111c1c78567055234441d28d1914f60de467c4c7d85fe320a1c4c3df06a23f6c350879d0e2e33d434f87af0d661a743d6872d025617ec30185970ca630d463e804d07120e7263ec3f10cc2199428d83df19ee0d5c2b48cb1217a31f261ac3f10cc2199428d80570ca6195468b8c910d8a13cc61a4cf780ae0104329800905fe0d4c06d8c89029e2f8a67ac35106aa0d6417b82ff1972416c6844c9d8256015c020800905fe037c1548c9c99bf41c43434c858ca633b47bf8c848e1b178411e870c99bb034c32a812120ba321414982e6997b194c7bf902919d932e63298f90993f00e41168084990f0134329805509ca0e7415486551fb63ffc1fc8a7c98d7) (ReplayFast.packedGroup 6 0x1c920dfc7ad0d6105ae0b7819481f701dc27440f7846e179206aca7705aa289a05cc2d1142101c6351807080db0244042405584620932004c06d0172002402680550ca6195407d80d48013002403680b980aa195411c82e7050a262403680550caa08e48224009801206fc05c806d01aa03dc11a823d060a339482785b3195903de02a806d203e03da06ac2ab017305ac036c0091886035400480550ca601b40e380391882086434080b90ca63e74026800900aa19540e580fb18e1072e329804d00aa19540e580fb001201543298c49207e31e41f680710d421e7438b8cb905ee0d5422784e918ed072e02a8cb9005202d20e3c0d5038e01b207dc0fb00520e820e3c00900aa32e40148ff5143901b60f5806d18820ea461482e103d601b462083a9185200240df8c41038d01b600480550ca602e406a81f900da32b40ec406d83d6200406a82ab03d207041c4806d07d2072a1c4d07d03be011402a902301fa30a4038869d0f5a1a5c4cf81b300a630940fe8c9283d307a41c641f983d607e462083a918520e520e3c393038e16cc1c4439387263182182ccd3196e16cc66d41f9873e194c02a84e903d60c14614848103d6035440083051852194c32a804900aa03ec049835118ca06cc669909918a607e4022868883d71a0406a81eb073a329465585df0af206f4659439d81aa07ac155804900aa194c32a80fb003600a40d980d5199e2a9c1b341eb8d020e741cf80d50bc208dc0f58ce0873f002402a8653017313a405c41eb85fe0f9402281eb185201c434f87af0d06413c1cf8481989e02fc61d439f8ca61954024805501f6024c0b4800c873b1a0406a82ab8012287210cd0c9189632da06ac00918863f6c02a86650ca6198c06a8c41045a0aac1cf83a907e201341ce83a11902327a06ac0d51fb601543298305055613a4115838d043207a66148009037e16cc0f4438d98520e32182c00900aa31e4821908481ab015432984e91fb6002402a865301aa01341d080291fea421a06acfdb06a2200400481bf00aa319418282ab045630b402186a70ca61954024805501f6024c61480090172318464780d519690aae33286530caa0aaa1d4c00918290e9e0218688873f00240df805518ea31e43919074843319cc10c4395801206fc0f4838d0b660b821c9c5b318a10e366308389817e311a183c0710d3a1eb480043058012421a155c049204603ec00d82ab01090b8662d80bf18890aae044808d023907a662881c7817e30f205cc12f0266317c6148c76812f0114346905880af40dc38a4009812e002402b80b919ca07a403681b320d502e683880578012025c02b86530caa0aac17090b900da071c05c82a91536175c68b8f7f19220bb453640b980120b8485c80b90ca641fc3438cef1f3a0fb41c642e18d020154821830520be0b82182c00905c206cc83442e18d02025c66682ab0012015417081d907ce0ea2170c0090172025c1f283eb19a6321c66b42ab8012025c02a839f217201b40e583ed07d2410c10cc65311ad072e663804b214e40720e3c009217202e43298d0d1a160fb41f4838d1f3a340a036d00719b5002604b81cb0012308c8388009839602e404b80570082194c17082191882312c038869f0f5e1acc367871f05560c141c4830719da1a1c6748f9d19d6071c2d983950726002400583a301b6072407e81df03ca30ac045806c87130c1415580b905c201040e580970432310462580710d3e1ebc38f869d0f5a1a5c02b8653071233b434382a719d6013480a8caf18550e2637c8304860f0aa4183436580720dc42c08364860b086415580551882194c274867085571a0410cc1cb04320aac1828cb5104e1bda182c1b303950aae05c82ab05c304ac0908c850d490aae33782ab039702e404b805700aa194c66a81cb05c2336c0f48ca5060a333c0ec8389196e16cc0db8cd906e22d0a1c4c23519850c160f48ca519b6194c30185fb0cc619541a885690b2e2fcc54c81b1060a07042d981c319a6278480a820e860b32dc11a8c9685c3072c16685d319bd072e04b86c5012e33340958ca1039632da05cc05501720f7c821838883b3194c64c40b9812e076418281e9017206cc65340b98172025c0ec830503d20b847fe83a719490ea68218cd6874f0e9c65b8235182d0e9e3298f9d19a6015c1d4430583b202e402b80550ca61b1c6208481074e19cc18243a783b21b1c62080570172120406983a68d8f1b1c10c86c70e1a19cc0d9882719611c360ec901d0d8d1206329868719d232ec7ce84808def19cc65843a7a06a0e9a363c09703b21b166668cdb104e1b1a0ecd0710d0202e404b81d9187232a20ecc6f901720764155c5e1046e404a0ecc097199e318c61c8ca48173025c02b86030bf60d4405c82ab03d20b842cb81d88557015432982ab01721b146208c5700ae010432980710d3a1a7c3d687af0e5a1c7c37b868719760a9c45183f5183233aa37bc0b90d8a310462b804100e21a743d6872d00aa1bdc37cc2a9074d1bde3298cc707ee19cc27584e519891b1604b80b900ae0d442fd86030b2e015432984e90d8a076480e46c5999a1b1c66d40b9a0e2025c34080b902561c3205cc0b90cdf072c1d382a9043306cc65441cb8082025c86480710d3e1ebc35981c100ae015432986551992208406f8093013202d462940b9812e)) (q (ReplayFast.packedGroup 6 0x8cc0bb81a69a8b08b46864d19806201aa68bc5c30baa19c43e18d0282fb05f40bf860e9a271d343b084f89a23010c10b90929a1b05bc0d34d0b8a02139a3d8c3090f61342604682469a0f15a41ac4d038c4219da680c08d19ff04e40424cfd811a04ec0424cfb845607dc0b881d499f33db431a4cf7858e0bc267ac5250a8933c6019878a99df33540428049057d33b61d583a51a5933ae3088ce99ea20b1c84f4ce79a6a031c68d4ce5a12e1222670c1b31a4517c60d98e1684fb023c0438d3284ef09dc2f8827c8d37079434d4cdf8ad2351234dc0530d361b3266ec1290132036266dc22f05c9336637b875499af1b6c3414cd5809608d40424095812a026468e4cd381463fca667c033005933262998cc78c5e183a0f0c0790bc1059610b816503c20722662c13d013a02ea661c5b7059a070415c479385c60ad43c9424f811201aa124c24f00f2092265ec20904dd136e26d85d70ce932ee16a8f511eba19e265bc4cd00ca047265acf5b0ce932ce0ce8ed6996323e41648a68995f148c2a04cad8816116421746a18d421daa653c40b194d32ae27c8ca98db61f22653c459210210bc652c73b0f89328e261843c993b0b348404c9b8662111264cc43d192f18242ab4c9388261ba2648c23505c9323e209843c991711bc63a4c6185823182644c08b08090d3e1888362868b0d1400b834e990f022c0354c858c9217f42ac4c838c161572640c6c50d0531fe33e866c98ef134c25284f898eb12f4637c413087d30562df8c1498d703ac3ae4c65a11a1db429f85f30859123e26c848e98c7104c2214c6185a20ac262fc18f04dd317612c826e98b703ac08d4c5989aa117c27c4c57866e111262ac5f90d6616e2629c4cf1fc1314619e855c8ddf1cec3774c4f859a0aea626c4c11891312e3608682989303ac1cf4c47866e3ea2622c5310059310e269848a987b1b1461dc7a91f9130e639d842e986b18647e44c33846a0b8a617c3210d0e1cba616c5310a5e00b2553c4b1154d13f6232842d063604741ed814907e213f2615c413072528762538a1c985342bc1784c2582ae05540424c238b7a19b260ed09f0c65306e35387509833096415c4c1782e2075a60ac045008629b25f9d0950f052a9e020803f059205440864a9b8f462a663a78a7ba12a3f22536c5250b712876206848c940f011c043808493c30c241b5835e933f0ba47c8830b02c104ce0998129133d04ce0998e01026239a2099c12f025604cc701499f825a04ac71a49898276235e04780849147086c176889fa126076416b451d8b9e0f62249c4930719145e28e86690a2d209e2a98349069a0de425e843e9043065412d826c900304e40af47df8122092a3e0c47d09d114de29b860e862b0c54189860e8f7b08bc3d947bb861a0d1a3dcc70b0e9e121a3dbc40d090d1ed612b826a8f67024412647b186da0d8a3d7c08904991eb6281815e8f4b3f3c177479d8462092a3cdc08302b11e5e264866c8f2b0aa409580d88f270b8c172879184be0afa3c7c22f04991e2e186834a8f0b132421f477f84d2183a3bec5530ef7191c2d84777841219b23b8c02b06911dbe7c981948ecf08f42f14765861207e23aec259057d1d6e2b081f88eaf0be41ab47538a16057a3a4c6f70cbd1d1e11e82e28e7f3e542a247358286405a1e5c08b079601aa399c6d303911ca6263811a861f197c37b82f0861b0c3c186860e8e4b08f417247238c8e16ba04bc3e5012d0a9e02282a683cf08940f3435b87ce0d6a38fc6551f411c5e01d806c8e1f0f7c1ab45438c26150a2a2c6130a89036602080d88393010c0e440db8082036a06fc04101bd014e01f8052872301141c8438f808a0e3a218c615086110d630a843488671854219442f8c2a10ba0e6c043039918d630886348c73184431c442d8c2a10b2386cf4b1e91151e30985468a7f184c29f45418c261502385c7a50f351c263d2877a8dfb1e943a346e58f4a1b9237dc7a50edd19c63da86708daf1ed436b46bb8f6a1aea37cc7ad0f151bde38587088deb1c2c37a46dd8e161b72361c70b0d851abe38586ae8db71d9c3b246cf8ece1d4a363c7670e911b163b3873e8d831d9c36046b38f2a1e12358c7950ef91a9e3ca87288d4b1e543b844a18f821282351c7c10efd1a863e0877688231bf4208469f8dfa1e4a34ec6fd0e651a5e3ae87908d171e3c3ad449d8f5e1272343c7af0e1d197e3de865e8d071eec32f46718f66197a337c7b10cbd17e63dc865e89731edc32f44a18f2e17e224fc7570971104639a8410801b1a2c006449d8d06003224dc039214512663158fee8903012c7db43a980963ec2037c04700dd01ae023806a834b00e40d2439b809a0e6a0d6c039035906a601c81a8834f00e40d341ab807206aa0eec04b03b9075602581d483af012c0eb43a180963dc20edc04b03b50aee32a82ba873f194c24d439d8ca612721cac653093d0e4e3298498817700dc05d4069808e01a2033c04700cd02d601b80b4857b195415e42b98caa0ae21c6c0491ead03d602480f481e7012407940f9809203e21c4c65309410d8e01d836286cf0c441af40b7806e02da182c67f0cd90b9e3ca86da85c30b8408080ff1a610b866b181051b890aae28485110cd90866280815a83f300ec1b341eb827613a20f4c08f080507663ae86fa839713544e841c78dfa) (q (ReplayFast.packedGroup 6 0x3f22893c259057542960b490a4996332c416082c5121924ce25389329de33c6c79185b31de144968918c090b8a2e42891c5c10b7e2e2a890c45b08161152499c4b5096624ca88fc4c3087d4476048808d0a2d446e317852d0b1944660b88194a22f104c1cf4fe789563f9a42bc53500590ea630c8856852b05dc1d440b3813a02ca148c04d006e0a54148817b0c1e0c64016511588ba11842318bb2a227171429f51118a461d843af876d1eb614fc2b18674a21f17147b74e0d81923832886c4cd0239442e2648442a21304440345107894e103421651058cea3d747e44cd999b21222347c68f0c71138e23e84e2a207125407a46cd8d9a1b4c68851018b963dda87fc5ff0c1a0a7287ec50102bd43ee1dd84028a0f1434283866c9877187422886c7187543e60218169093943de3048442a1eb14b42ab50f39a4643c60d98d26a1df070c1564fa98c3a3f2270cc6910859383e0d98efc9c0b3f9431b4cb581d6430a442c4a71f51215e3198cb50f3d20ee29285bf0a81165629685588b2316542fe85909023186433a4807892a1392402c5cf00ca0f6a3ffc2d11fc11cde2658442871f0bfc1c7443180fe01d470284310c8e057c6e044319c0a1cdc3ff80af086211c440244318e6e1ffc05780bf0186381422b8e1907e200ec23a837f0636204421890cf100d10c62058431106f42343b088309023433c4084831895a13e23ffc737017e030c70284571c320fc401d8857110a11c41bf8873063612b427c8fcd08691cde03f807502be381422b8e1907e200ec3ff8e0f10620324238837f106e0c6c41d862908161cdc2184e0f80fe00dc70747ff80fe01d40af80370ffe383e2738e0e8fff433c3ff4e3d8b8e38f2402d0cf1009370601b8dc0a1db129482b50c98b9a19b2702d0c900fe01d40af8e05006e390c0618ea0a1d7102c2164e059c0a06cc06780c721d5433e316829f219d43ae03f807502be020401b824d1c0d381603f807502be00e401b80c7019e38127a0c813033a22da70cd0c91c31391e166829c9c8300e401b80c7019a36a270cce471c323d0401c8ee7010206cc3d98f0c9c3300dc0638e41006e00e470c808103661ecc71250db9dce112c70c4e47a192391a6e0cdc1018603246d64dc19b8202fc70440b1833e1aac05850c980fe139a723ce472192391c3238f1d21d6030c86d50eb806e20c47074f1d80fe38b603a815e9bc338b405f8de09c8f01fc2738f1d21d600dc87681b71c8d43b603f84e71e3a01fc03a80c302be436a875c07f00ea00e401b8e190186057c73e4f1d8c8e0dec78e50c9a1923c72874c081007600e431590e78bc21652872c2d31fa6438e17790e18dee1f2a865c4c101d6045a3ffc81102a61ffa42dd0cb1f6920c642d8153106120ee442815310753bae0d98eeaa1bf020403a824ca1bb06dc0de8e76a1b700e473e81b71d4943660fb824690f3376c0db8dca906f21e40a98836a1ab17340c78c8304d5433e01c803704ae0a6a866c52d0b25432e3a1875ea19301d420350c79f763ed27e8c12902563f42862cfcf05e1430e12f82baa18304f405a50bf8982047285ec017003e00940158f4708811c863888720a173160468650b79d1206cc73f469b80f2179234cc30b073107960bd81a480a70aa40f2805301b2001c34d40538d6e1a6402950b58906037a34dc2170d35429e18c860ea14b087c0cf50a3825e02c236ac1c90daa1a7c2ee509f82a642766148638a1371cec3815099984a41b2844c6b30ea1421e05a829ca10b00e40d380230109420e32a866ca0ff186c3195075882a0d22374c4710dd141ce292853ea0db131c28d506b82723352212c5f3084a1512653c4ad194d41a63358116a06b14b481a505f84ba09ba82ec4a509a6121a82dc5cf00ca083a828c329067600b2827c5c7058e061412181f4a08b0b4c67b50438baa15b26c2cef11b0a079477f47378e6e1d0c229503f815e0eaa81cc4b5015237ea81ac5a50aad40c62ac860b04d538f60c285469a93013402484c107390eae1d58d49074a350a1d5c3ab075e38f244cc4d509b22262814c0230349409e03d804d009217fc273838899af335c27c502387f2147a80fc60d04d94076362842ca03712cc7ff5013899a0f5a805c6710f4218e27abc047009617347ab4db9820236e41548106a00f11b421e50058cd6083a801c0470092132c08d500188b63ffa083c0470092041c6dc4fff94f612e27fecd25017e35027f7c07b009a0124273839c9c9b18341374dbd8a4a1502080c04b1c9a3fbc08081051b793fbe72680470096349407f8d5e9f8b12e47ded09518693ede023804902353ec61c584869f5310342174d3d809a012425e8d3c9f4318a47e24dfb881611742174db5896a18a4057845d0152114c7dd842e9b470e2c2dc4d3d88260e52083cdb504ea368c6fd81071a79392e2b8860e9b6b011c0248e4b1b6a041c6a74e4d808e012c0248d511c9a041c6db4f7385aa0b444014f71841e3d7e03e807304993d5e0c782108f7f1efc33b4f498c1609ba6dcc047009235866b08db89b8b187c7a44d619b8a370c0828d609e9731b43714e4f9f7a1f126dccdb91c9d3d2613d8fc90d261eaa734c40707ad380e26984889c03008403d80ba8e171c2c3e24c39987212e2640cc81085930763088c1c9b7336e40838d569b8b03fc0808d2a9ac7) (ReplayFast.packedGroup 6 0x3edc3048415082e31442ab837b07a246347bd526980d60472933c2bb057a012c92e526588c2276a931c04900960af2930d25d005a497e073920e9e67118c59b4f3193ce1e8c4ed4e999f6e047408b8d1901ce01d401644ef89de3ccc27a8e9c89df13c42778e9889e73a6c79884f31e6d497613282670059496e2988180a4b3187c30e8a1aa4af057c08c5255822e046c043815ea4a73e441ec5211a4220a72240c2b90902183a928c30b0735489e91385c10b8626fa927c52b0baa330c681524d97ee170c4f2524b9826170c4fe52498cce1922923c9e30b922dea922c4d515c5490e1c591e8a38317fc21c8648a1c7438c33b4c978aae47042af4641888a110c3208c96a483170c4f6523f881210f291ec4d9102148ee166922aa4730d7c2c952378106051c7dc52358b964602919c5cb23bd48c68c482d321c5482e252866f0e9617e435984d31886417406985f30bde16e482b81c1241548be26a845f075148b652584a91461468e20791a2a45718b412f908785720aec14a80e301ce421a36cc6d90e060bbc17a82cd02920ae408e81c1009e07c241bc459106d2ea625684a5175148a626a8fe8a44f2e442e489f8a44b12c42578938a4471d3c37e8fb4a4431bf43a7521f9812171c4fc521d895e12945bd4955896212944aa521b94f647d290ccf5b1939042e258810aa33b134c8ce5217895e12945bc521585a64202909c62f0a6a183a5ffcbf1094a2ffa4b1c4d909a62f4a4acc95917d212ac4b14959894a12c44ac5211852a0ae2907c2bf057608d40eb4a5194a212945264b81970212a45f0520d92221294489520b859a0af2904c4d9179d481e06982be9f573eac7e452058636110a901cf6d0c6548063088fc4a3ff074410851cb8b7e472a8fec25f05b20ae27eccfd905e13f5e1698f51232a1e7c2768fd6a3f747ec25784b1126d47ee5c084b712b547e625e841323ef00cc22151f589a61d3c3e28c4323e73f84627c0d3189d47c61698f7ca3df090c7be51ed8baa2e248088d02a2bf195412f862d0c1d28e68af81d6946f28dc2528a38a3d7271425289c699f316fc67c9072a3d32e2480891daa3cf171c33851e5a0e6407680e8772a3c7129c2598b78a2bf14c48af51e1863e32028efc6551eed4776019834aa3b717543108674a3b30c7c63251d7830a3dba8eac46523a718641638ffea3a30b1c34151cf894e12cc2568b76a39b021c03351cb8b86266a8e4c1c114d9471e26a8674a38b12cc2fc459b8a46186c2cd516d85763f24166916d0f3d31162af8559068231128e0c60b0e3d457637b908aa25313548ae4c818c2a32023a0c2cd20ad1abe8948a6c81a302bc3a086af01a1272e4d989cb0b824702037c02f00dd45062609140a3870e6c853c317214d47062fc86b3171146fe22d8465179d46f62df91bc971314ac2ea85b4937b2e242e385c513792e264f885c9171146f62e185c1137507ce7b581f2a37700bc03451b982a20c3a8dbc2d305e146d611f820ca3673db431c51b1883603c41cf483789aa20dc63351af86220e6a8d6c2b9027e03d28d5c5250b7e46a67ca8540a34f0c5c7c851a58c56165a8d1c4d9090d468631184d920ad467e0a78914a33b13545e2519b829a46528ccc4c9067e110a8cbc2cf22a146561699150a1bb187486e5193845607728c8c0291f2145c60419170a31f0fec042518d803e3e428c5c14905e130fe61f8fc894db16fc53651898c4a0b4c33b44fd899a1e843d4908d0db613f28c3c6c50ee5461611b9170a30705fc0b88558a2e307740158f90953318642328a9922e1452e8a587c4a3030ccc81a517f811e101a8bec0d3057545ee2d1852d22f143d62d190f4a2f318ac2c651778baa2d4a8bac5d5180145ce2ea8bbaa2e3103482e516f89b243927e0c40d1f8228728b6cf5b21013f067e0842ca2d7134c702516981523faa8b3c08302bd45967f28fc8a2c714ac2ea85baa2c3135427c515f82e215728aed081195220c28adc5970b1e169c1af515987f211cc28a51578b4e163a8aac3330ab90f6e01983daa2a70cd41ed515198523d428a7c341229b06442ae514ba12a18da8a4c1350109451e33887a10c6d44f62328b58a27708ac126512d8f4218ca62ac61318a9042e0a8810aa24305dc11981dca20705445884c558b7e149462a50dd88be3ffa84fc46b213d32ee3128cba904f00cc41350b7a1ba42da860c61d22413f9e1628fe6a16b04b485a4d0787da341a833c091080534061178d009b6b102c6da4d0b8276342a247c40f091d310e2528c42854f0f9415350078446419a7c5c4a51f153e26261900699eb12f489d417982f244b2403c141100d32fe0a09102995b144478e4805899a201263cc137016931ce2df8cf498e302748604c6985a63f4a392c1470e49319e2568cac988319f47c446038082194c0228c731f3a31c40218c691882319c65f8c790c0617ec89e4f798c223de2249c14109250e8611983a0a27f0f14100913f228601aa8a2c2e90736104c185844298930ba41cd802b062e31240ed5143802e0e6a8a0c0eb073e183415f513f80f2075c015839aa27b15a42cb88b88d231a447ac513b81d6445a89cc16f03492176239846f10ba0c7c42a513788de193289ac46d0826328a899c6d703e144c62ce81850b8e32ba897c22d035544b614081a8a25705bc0d4512997e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c921a0c34101d6096438f8f9916b248cc907801d1366190c33f4c4988ba2cda5acc34104b203ac15f8b5916c349e42734b59898231241ce4b478b86474254dc61d153526ae121865f1efa1b7416689ab03d92d0e05080b690b7216c27b4a7b811e10124e5c2cd1357070460c46418e02422a1a3d2211e890d064e585cb068e46044d5834118061904920861904b22ec4600846914f5272e4d58be71356300c4e589ab93560d1c1a08641168e2d645d584ad16852d662e5918109a626a48b988110f8a42545dd846b0b3e41fa4d5c3410c8226ac5a3ca9917ed26ae3208ba5068226ac5a1cbab08ca18647e487a10f3e1ea484687430db62f2c20584d51bf6114c591c0bd09f126ae320834104b226a430c8b67071611ac90d43419646300c591834713560ccc1a085cb1686304a4d5cb2318262fdc12c92a71d320d1c32084d3086249844d58bbc96472c8c5f38b23068e2d1c19983410b962d0c5fd4b47964619045d28bab0c2a491c4f28b2f15e92c8e1a38b23168e0d0460285cb066616a464b8557009214bc76c4b479646272e3208bb1250a19045d28615170a2bfc4f682c7048619bc7be874b059a272c9454b23868e2c8c19992330682172c33f8b438b52325c2ab855f0092039c071852f16c12cbe163815322ba197a591c64116462f0459184d3081a185458889fd1eea2e52591c4d3068e19042188b2304924a4456f8f4d139e2d9c121838b25420ba46684b2384b23a6495392611357119c12c85a909a612944d5876109ee13e41f88149165e034c701874f0e762c8a597d069250d2c8e12c92a71d3216a432a910706364a3c2ad826d01ce038c5b0838506fe18fc18a4a9993522ef24d2c4d517990d1e1a389a50cfe48ca53dca7b0f061f149274a39934e380a4e5c0d3224d26ce12c85cb250e039c9538e9924c2155c2ac832d1ef526a626984ad0c32119453d874f0f8a380c7f089a781a60b3489349a5969a19041a389a7255a16643208ba5068e096430a89a5227a26a45fc924715e626cc4f149a9a27a26ac3d0863916b126963208ba5068e269492389a893670b1c80549a5a55a19045d28347134926ae206908d0e9a10b4701831b01a64a3a4d2c59913562c8c55889a50c3211942e182c7183926ae1c589aa934f4a445938b2f15662c4c4d38b3307160b1c308920a935318545a389a923aa2ada4d5ca9916b50d1e1a38259135648cc321826c935719044d98bb113662f9c4d98b85135626ce1a386410b4626cc5d5922709a62cbc5899243165926ce32083470b4609645d289cb01a6185451c8b4313522adc16389b29473096451c4e2d853e3f2a51cce2d1c05272e12c91270e3e28e47cc829f139538b69138b570d9e1f243a886b3249e2d4a1a3c347099a0d042e58e691c5a0cb476cc5cb2306096460c82bf027e039c5b08f99188a0a7c00e8ed896c3062c9548f7a868f4a8c3208ba5255a4a145b089b916ee2b2412c8615081a0b1c1a38b6d0cde034c26c874b09114ab632092a316264a8c58b92a30c822e9495652af82a6335a956c615134a2ac458f85c325570b1c269867108ce1d840a98830a54719049518b29168226ae30a840d16962ae459b89ab09b23dd61638f74a54719049518b30a553433c76c52a3a54617042e489aca54719041d18ba504b20d1c0698b450c2a038c07392a3255226b41638abca553134c20683a3174a4a2c3a7874d0e761d84270846708ea02d421784f9017a390a76cc2591d3200b476c808105ca3062953c19304dd4a9657182c713a14a8e337874b1c054a8693a8baaa53f4a3494ec03102354a0620784d11f690d1e940920f0e3e005401583470ab538b61a084cd0b9638b49308556a5370a54661c2850571272e648813920d126ce91386830d9e26cc661929c93674a6c4e589b307162712648c2bf19220aea59dc62116754a762568e0313c9330e256866f0d461a0c3678cc31c062fd294dc66f0d46330c5dd52998676156a94bc4b317094a5612190e4a52705bc2c951cf8bbe3c02507c671141d28e615f82bb046a28e2800c52d0ab5345e30e90009987345c2ea852b19852e968e78ba4a5234a442e485c113994a465b285c313654a3e940871f241e157400a866b251b045c08d808700d54a2e2068f64947328e40eb9289802a00ac1a34ba5974a12bc2528b5e974b2d842548ba4a50f4a0438f8558998f14b46635247a48e17042e189b69c0710347015285a50a17042e189b8a50b2e0c2e489eaa4c314c42979260a5072ef42e189ce868313342e5801700c20d0492952818c1614c4907527f895a129c5f4527d84860bba93dc4ad094e2bba936c28524d949e603d92369cd3011c02680731cd149de2058c809f83129c7e05183a3063b62936c039052a49ae92e82b883a700740c081d3010946362528bac9db349b49304e998092008c9074e0f9c1e3b62716c075231a101c1e846418996190419e832f068609647db826f03161c7c74c926101c638b2934c6111ffd3c76163909e8c83132c63184cb24d6190412c84431f6e09bc20a841703263dec03a8f1d24d1190626585cb0c8248ca93ac38b241549b604081d6a4d7132c222847b0886105c20a860d0c123edc93586550cfe19b4936855b1ef649ce01d8075080a0dfa938d255057649be09c8116a4db1544137526b8b96132c222844308f6) (ReplayFast.packedGroup 6 0x168456d86af8306317226dc6190b7e16848548ada87531abc4e6834116b21abc4e6814b0c320d044f883a9094a47ac56a815308d63f248ae87aa875311ac13989cd0c32184415185a10c66402c3d0879f0f521e047ad86db182a271426984db07523f8427c85d905d6049444f49f188d618644f885a11e9a30724f8c65d094a28dc7eb8ad48d5f052c36380eb05760b3435785a113e11abe07582bf03820aec16686190d5e28e626785a11c091abe26080eb073a11ac1c386ae937716848eb485185ca08f411c85908297052c36383411819052e363814b180919ee8f282ee89ef134c2568f5b0e9628e47e9414b993a12b412c8e990d8e052c4fd89a308ce054c94289e709a649c427c89c10ec213343a689bb1c05052e25686c719ee184c942814b161e4aac5fc414b8d8e33dc309814b095a2cba0a5c4ad04b21b1c67b885115ee134c233927109ee449c60c80d30382380c3a8874d0d661d840a585b689ef09643638af724e2119c2698851095a0b3468280d31c061b3c3a687c90ec219ec0a5c4f909ee17642eb814b060d3416363825924e22b442668e991f7133de2e385bf13f532ae12c8ac981d62b2264ec6c71781306e0c18a2495931c7c13746cd959218e210bc2170d992dde2d08ada939b171c2df89cc96d707040f64adb8c662b267b68dbc94b31db48548dbc94af184c3678683058e27f2525c2a104d928ce163874919ed28961508f9893e32efc56e8f1d139926d618f8b208ec70c7c58c43b598360ed2363c6c706821d8c5fe4979859a25d23b1c6c70ec6300a345c0710d1613724bac623081e1364672867892e3009c92f4763a4ee16fc30986c704b225e43b184cb12e226d47ba89f08ec725e412c92770d8e28943b180d304da09bc14f818315fe28cc4ee89b912ea274c1c584d9091e425c6344a33858e28cc525922d0952090c8b78b6c94970b1c2df8613168e17e436786a518e60c6c22184091eca292c2444a33858e16fc3098b771466090c36c8f7d05de1bec3808c730dae0ecc82749b593ba26e44da89c6949713645b649f1974a0b1c4f8497192e22b5a4bcc6c712f228963638a3f144a27b251fc2591ee928963639277144a2bfa519c2d3149528965128a2f97ce129c5d84a25858e16fc30989f18cde3d6c5298be717a2136463449bb81a63ee24dac9d308ba3f024b8cae508ba25c24bcd21b169925ce16391ee92e32bbc7e08ac88ec7132c93046a9809a1aa23afc0d3022d1d1665586788e83099c90746fd8b6e404433d46c786824a143a089bd0e8a485c3af84e116061bf412c919d0ec625c42f4897317aa1b1c7da826d053e29624b9c5e90caa0e2c8f4905d1a0a1b3c1cc831706321f24307915f18d218ac52b497186824a143a089bd0e8a485c3af8b030dfa46744da876384b22dbc20786c71f6a3dd451946fd978a467412c815308c2335c27c85e90ec61bf47da826d053e29323afc341250a1d148ea874116060b1c4dd8a2513e11d161a08741137a1d144b9861312e2134c2528153136a0b1c51289d7081e1b1c2308fb509f21d7c4bc4a2582a6134c1c589d9139712942308d131e8926d60a984d3094a335c230927517b925c626984a502a62cbc4da840f0d8e11847da84f912e21d7e90c875e936f0b1c3a4904492e71d1412c861306821d044de9285136e12bc4e58a251eea28fc4b9815308c24602512c2d30c4a31a482b87c9254a1b6c7ee49cb965e072a4dbcb6b136e1354163826d053e4a545174745a516096426989cb15d2103c3638fb51eea2892363c62309a61d14363874d0f921e8c4d3867893974a2c3a082590a4a32741c5927113963dd451349cb89a60d043a089bd23d2096474c928504e6189456d84cb1f72034c62187510d9e1acc3e485b9139619e256dced915b6034c3158cd0993b096464e8a171eeb0a7c1364c9d958a103c26982731f6a3dd436380d30f923274893528ba50a2bd2938c4671f811d061a0921f0e8148ee05f8e22a43f487c2e185bf13e51d0693880d3250a0d043a0919d16062fbc5eb86230f461b3c3e48c690cf248ec52d474f863615123a0d27101a64a143a081cb134227644f287a3094a054c2308d128e83184c93880d3250a1d3c3a084a52486486c5a25219a43248aa3a0c2c70ce219bc3e1874b248a31a494587a31ec6291c2f7874124554a2e5e5815308c2335a922c4d309aa2f2a3a7d24515d62bd420787a30e9e1b3c37e87c91f6a420491d8a26946f12b451b41cb89a6072a938c25924e1491626992449f73045c92a808302723ee2938c4cd24e116de29285b6a50f17544fb528581d62d8430684c124e149de26080eb24c309649384b6181d62d846265237898203ac12c91271d32324491b8139073a0f1408c5243895a12945d55223895a12945d34ed99db22b5290dc4cd175311c464d4b5997522d62905c19d0ad9479638086d703d9475657882c713bd47468538f90a37b10cc8c39072a30703ac9385181858e335a7e0c38b063e441c7e0873d01a61acc8e482bea27b132c222826f00660c341a4507f863e49da4ded1bd13793b6650c8ad3081e3b62668c655241e0afc0138cd09eeb285c5628ed989a2488c3d14e69862a07e2668c02b083a05f264bc31f23c92d665da8add16b227324e2cba7138a2b545acc613165d2c9611d81e48903195424049b388c2)) (q (ReplayFast.packedGroup 6 0x9bc38f80e320c60444136846d0ef6487c263865502d60654015817102ea0ae416682890c1e48e421c83d3070e2d1e8f68c1095ef052c57b867d167b09645254af784b209bc38f80eb01c6052c26386550cda174457b84e915912bde12c826d029611bc1504ac9888a0f2428a45b789b216da4f5c40d13d5278e0578e2a89b7096426d49d5894e12cc5bd49778c5e163a26dd21f09b62b244bb49c9975612a45b3497792ee27242538bf70d8e27924e4c613139227548e989f893ab1494137818315ed272658686c7134127160c18afc92ef2ef44e786c78c32278a2dbc40f1f65136e12c84da83a7131c33683cd20d905fe74c82bb241e0afc142817f03a5136e2db89bd13aa2f0465589c90d8e17a430984db1f8225dc4fd44db93822dd456882c709b51b1e4e286c693ab052c26386550ba231fa2dbc5b713a92c3e0719278960b188c5b0867489b7129c26d49d599ee184c5e089d517f6129c58889fd160a2f7a4eac0eb0e3e0aec15f823513aa0b6c57ec2a104d528ee3118625149116de2db8a3b094e2b7c598814b1742103c26c867d08e62ddc7ef8a3c9477052c263865518fe2bf451d8b449617438433b4a518c56294257ec0eb246e0aec16c82db13a9277e26c8bdc8b6f277c90f85b702962c3c4fc8613157a2c1459e45b78296487c4ef8afd0c2e18ac5878b0b13b24a1c2db4b0f88fa28ee33e84c722b207ac51d4afd8296487c4ef847d19a2034c0718afd161627644d08975059a0b4c915897a9617184c55f8b3f160b0b1c26d4afd8cfa131c274915894a319f42398fec8b6f1364528867501a61f0c2db82be94a3188c26c840f19ca19d251dc67d08e6408a4efc14b098e487c4ef922b059a0b6416d89d515ea279433e8613058e2f2c3119057099e45645a249df8caa052c263921f18fe48dc4ef862b17ee2bd44f28613058e19c42fc87c30d66493c5fa49df8296131c32a8c7f246e2fdc0a58655098e31fc91b89df15e927ae2058bca93bf2794163814b0cfa184c13781832356166432484731689275674c814b01d6483c02d906e9393272425384a916d127265d684b316fd25de5df8b0f17260b1c8f046c7979a41fc5bf45e9881a103c5d143fd87fa021227bc4cb087d136e26c84da8753118c5e74341a1123d920a5c14b07520d045fe43a982960d041d484f707862fb43638c0b04b209bc38f80d313e22f521e1c4cb082603ac1e1839489ef0d04363814b0752302c5da8cab13522fb21d4c2590bd2052c1a084f712ee196425289c907522f1430c845f1f921e843cf87811eb6493c8408beb059a18bc84349c9895a052c1a08bf924462e6c075861922d925de2f4814b068225dc1d489c90b8627544ef81cb0c32117c5a349c992ee0ea42658e990bd218440a583411f72034c582846b1f8925de2f4814b06822fe456489770b8627244ea89df081618640e58b0a92ef18447e28bf123aa0b1c4d489c889ef17a40a5834109ee0ea44bb865d14a2129457889eb178925de27b83a90bd2052c1a0826f0e3e034c5828a3b2396170c4bb89d513be2936169897494772d2c5e28ae715fa290a27bc5e902960d045fc84f70cba12b456c8fd7147513de1a0814b0bd213dc2e189c913522b244ef44f78682052c2f48bf90c222b245f88a4d0c3e3f247ff8ce90f3e475427b89c897f346fc22f8b9a949b28ec4d48a4c97e32b644d48af09697184486e4b05a3aa27c457382c713a917a60a586c706820964137871f01d62ffc5f880d313ea170c58284d3058e054c597824305ea17a466c4afd89a6189463482d30f86415c3a685e91ec5052e12c814a93d7117c7eb43c38996110c08d83c32289215e2548b828db314cc42b44db881e1a0c8d086cf059a45f4244414b82962fe430c84db1e3a27ac137871f01d62f9457e826f0306171c26582c70db2115c222831b16960cc45c185a109523e5a36cc2c709963f2484a86d89c8f484c01640ab8e863d6c20784d908a619e40558e469e3b2fe42df85251537186413781831535136e0a584db1805271e07582ba89b72fe430c814b09b626ec23489c689b7136c5fc4ed989b21e8a6dec31b247d34161958442993b00ac0ca4bf98d8e052c6024b778c4602bc6348b61a11e114a5acc5f709112d1e2078b0b9f921e8e3d0879f0e9a3d6c8f984888ebf1d7c3d14af78b4227322dbc1c10f0216da4f1c5bf030a2dda4ddc5250b7e26ea4ebc61922c927368d98540913f42047de87c48753104c5b0414b939a052c1d489a91592227c5fb49cd939a09bc38f80d313c618644eb4af3858e4a524ebc18313e22bcc4eb85a108d62b6e2df8ada95e727c425286130b8e2bcc5978ae895e7171c2928a9a93c7273413784cb0e3e03ac235861903062bcc4f185bf16ed2bce30c8fc9212a171c57b8af3058e1b6612186d895ef171c30c8b76953716847b749f188be2a6a245cc7307161dac3a5848a939b27c425286c704de33dc1368613139a2c3c59789fa939b12943638cf70e3e03ac07180d30306184c2928af70a8246ac3b5874b0f46273257bc4cb12e2134c2528cf705422bdc58581531e6249946894b0b8c260b1c5a384b90d9e1bec2448c730812481257bc59d161618bc51bc0b515da25d4166921093e309bc38f80eb0d8e2fea4f3c0330edd273657682c713b5271657b82c713cd227e23286190b7e) (ReplayFast.packedGroup 6 0x49c61f282ff06a949b606480c31b5549967438e85089e381a88bc4bd222d498619b85cd2069497e3118e4f2101495e364819ea47f43847ff5237895e19c28c1c4c1230548b61298278901713544054f959f2a444a7d5c4ad08ca3eaa915c2510941488e12982cf04f148863d0921ba11a43aa90cc337191d484e19b9034a2b3162478e410b8592042a8a7c4c522b141e62609078979b01945e6448d8b7e12323bdc4c10ef544462e7914ea0e716fc8394c518b963142833c37120cd2d562608b54991f12f4647426584ca0ae27e8c6212221228e0908fd087ab049445143d387aa19ac1e951e78c26479a908c6130ce147ce25484b8a3df060c2a34c29985218d27f3c4ab081a02a421786bd1fcd33f61188cfca3d7304c2e08b949c57377c05f8e2a9fcb3f9431c51e589a63f4a86ec049008e43728f0c047009a0f625dac049008e01cc03d8bb4a3af17fc30080a6a3ab14bc197855690b3118c42c45878b0e183a8e9c40d086546fe2678518a36718bc2c94f6d86863db25a5c4af169546ae20984171fe546866198139027e04628c0c07922cd45f609a8ff297d3098c7f949a592c626945f4516f805a039c933516d89a61e8a7dec1931f79459689381391921457e12b8cc8a2bb070c630428f851e183a8a5cab308b62ad24f7d26513dd45160e080d305612a061978415088529fe53f8a9709522a0253fc4a5095e29fa89ec04900960afa882d105176612bc5b45105895a12cc5c350dd80e601ec92b4dc7809a371a86bc1470575423e073811aa1130b3c157496d85a60b444b6508780e601f4123507f811a057a83cc0e902352d560748b5483b705c40ed507784b209b2706c13f1fe5371e185802c9b6338346e380c31b61383605f8e0ca0df08d40ee41c98b660722822c3170731408e2e980dca0370b1c93e50118b862e22070c0e1022e04dc053500b8c22402a7ffc2c105a20bc27eec2c120f13f5e1cb83d09f8b130420d80e91f830e6c1ca4bf997f2379a7decf7504d93ee63178f310c1d27fe16889fe95472a8c26a8a949f6717240fa4fa782a6422a799c46b1e650a6e14d8f9b8142183a7cbcf490ab13dd612d825d00593db61978ce49e63098479843cb80620f2a798c26300593c4678281b31dc53b460db81bd1da13bae7758f109e3b08ec0d34edb88d211ac5944e998c32441267bc4cf177d33a616882c10cf241dc1584ce5a0be09bc12d802c99b30b3c160915095932b4c56442ed9e223cf41768ea499a33bfc0d98eda9957132c7a3843e993709c413782570541302e032901297ff0b4486b4bf9817e38ca4d9c4671365044e089866c943329a416a8a1897e31b943e24bed898e31fa51dc61914752fae0de81b71d912f36266851c977f13041c94bb582be04525d6c25316ff06747d34b7b8952468202cc05902312d5620d839e968f184422d901a9667452c4084ae196662aca564cac915c12b4e2348ad282ff11a40bf4b3388ba2ad251cc00f003e00ec1a683808c53074c22b814b147225c45ab8a390c52052c0e98457098e1114587c31b0b422b0630c8cf88c53052c0e98457147225c490f862904be3a642638f7504da09bc88f8445030617fc304841506360cfc2d8926d18e648e43b58f5b0d46493c5aa4a3983a628e451b8ac09473074c5608a3915ef18644dd4ac18c522b040e94a3788d228da569c46315a505fe2318b9680b7097c0a580eb224e016c38f82db02fe09aa560c45702962b04576cbc108ba2f7a564c45d15d92b0633e8fde94af11a45984a3988d2118c4e14a3788c62e7a314c1d315ee18a451b49b193622cca51bcb311363117459f462983a6115c0a583f904b2052c3148517161e324407584e88c5309640a584c702aa3244075811109d21454333899f07ad121e314840f071612a426c85b72442121a4b8c4c7193514460e085108ef703ac1ca4511870e16e226dc07900ee0b92246c5250b690ffe25489748157188c05541d384b2136c137871f01d6038c74c814b098e19540e9848d0492144488f84450bfe00cc843816b032a0b343bd82d9003a25c41ff84e9184a145a4b8cf9b0b423ba40d98f0e8ef719b42e88a391591144612c84db04da12340e9921f04de060c0a584c708da1dec2d08639139a1e8429085250a461db42a3831b088617fc20a9087050a48e4607448d95ee136a0e9c25904de1c7c07580e309d2074c0a584db04b209bc38f80e315ee3dd407580d303063a642638655182626c4246911f088a10242ff831b0066421c89e8c73032a0b643b58775003a1d2c37b83ff0a2e05245fd8f651382422c568448d84b209bc38f80eb15ee3dd40a5826d243e038c0698971098e11b4288811d005e0654015817106920ae422182cd051210245fd848d09522e52246c48d12ea0e2c5ba49b18296136c57b82591eea09bc38f80e303063a642638a37223e11142ff831b00660cc48438c73032a0b643ba801d07fa1bdc28b81491582422c4d84a3784b2052c26d8af71eea11b45ad448d946e12320e9c25904de1c7c07580e309d2074a51bca57146d074e32a814b098e136c33685d115922d1c0e9811c968f096426d8af71eea304c26d8af704b209bc38f80e320c60444136814b08da1dec0758f75243e131c5bd9199067e17fc30483d3210e0e1c7ce82cd050a164c5a34b7b84b2052c26d8af71eea))) (q (q (ReplayFast.packedGroup 6 0x8741ef848521260c1c34e869f0da60e8c1fb81e30bba15842b48d23076e34dc34c8491104e34840b28d631a490ede3398d2b04720c0e6868217837234820f1c4af05fe0be4181800b000a0f7c60f85c1076e1c9c35386a30bf216e40f182450582085a537c11f202d28863398d368aef15dc7254a0d95f2119456c4a0b9416288416a8a7094170b4c1688a0a92df29cc16982d1141925b64b6896f05aa25fa50fca1f05aa29ba504c0c7019a033c6d249ff99da37c247ac8f51be60ebc69948f587620e9469848cf874a1c82460c03306991cbe1d288b50b660e463978c7b072122d61d2928e913339e40618e1491130afc09f82b89107220c0db81bd1acd220e6b78d8290f306ec0db8e6e90eb0b441698a08820f21e408381b31ba121067538eaa905b0b4c4ff481f85920b0447a41098212413a40dc6231675200e16382c9119d1ff61b485568fd732a47c547d78fae1faa3f3c2e703e1116e30e8b4687cf102c22d842e803300641ad882c80330f9c15180191eae04023edc5cb0fb51f8620680a9085d04060238049022a1f9c4608100855b3d447df82ac8faf1f5c4248841106a20640e1804d008e012c02480511aee35441c580d710511f6e264833d23c11f4e261846d18ad1f3e236911e87cf01ec039815f07ce05621c4c65f02671bdc7ff4019916a16844648133004a00640fc42e18cd2437200cc025026600641af4107836e06f46e54019826618ac6ee807d004616641ad838906de278400c86690c960a7c0d2868d00fa01ec16e804700e6057c02487cf1ac2041c40187fc820f013402383d300f6008405a81071b720b8440f903f10351f3e03e807b05ba008405a807302be1f5c3ed87d30fc21f3c0a982cf015e382a00ccddd06b601ec039862b00fa006401288750bc23f2c136860b2052456a43acf5f00fa008c14f81a5071201ec039815f008e04742388457009a0124273839d1da22264441881f0fb622249518fe710e90e26315807d00e6011c008804b00461664324864f24ce199c14f824d034a083c2c7852d032a0e226eec133004a23241af8a5103f121fe25984a910fd2fae32984bb0cd920962e78f769007209416a8802914f1804305858c877301441dc48a59d16030c714488d817e3772412c2d125d91d7673385671ca504ce2cc88c902662094316807d00e6011c025829f049a1d743254825826601f40398011004616641238257053e09ac5f58195034e203e2f0911a8d1b011c024811500f601cc0af83e7898e3eda1c4c07d00e60934753413386b604cc2cc926b114a01ec273928510c504ce0de81b7003201ec039807d2052013401180490b3239640998389073a3d5425d85e507ce3d7c76a85631d990f9e44684d5114d04ce00c807b00e601f481481b71cb20b94026804b009204cc7288ec51d86120c4128841059e203a099c01900f601cc03e9029036e3964700804905ca04cc026803d1d8e395c72a8dfd1ca60f9c22782210d1a49c2763c07d00f60b940de81b7003201cc81492ef049a3b2a72cc07d00f60b9402580491d8e3b849778e589d4f06dc0de81bb1d4d409e03e807b25e11e4602580490f21229602680490bfe409c25d839490ff229443f52f186b60b8a977c2a910324bb616987fc8ebb199c107435b809601243ae405786b6015c85a48c18ff223040e1882ca4d701ec27448a59a7a2292933c07d0bc131162e58c448e9f10242f9874f0e6d48762e58556a1ef132419e90f718a148362e084b70ce1480e901907291fb483454b84b111f9483625584a511fd2bbe90684b109562bba651cbe503a249aa286c4130656328c2868fd697cb00b4078926690af487442b8be4a29b17341a1914c8113022403445318a620624628495592aa257c2558be496170b445858ffea5d70b2c2588670a5d312547c74411877e022c201400d8822003280cd0190a7d30a630f8c28975f11ac5d752e78c5e0a72905c627241546d616082cf055a0bbc0e091b4a5cb0b047be52e3830a20ea18bc31709223e42970c1831f314b7e632912ca5bb074415f4771802a1dc296dc25b04d54b662e6818f0b2948b62e68558a1af132419e843c9da7050486b4eb3833a48b268cc113079e173468c4eab9d5606cc0d88eb29d573aac0dc8ed29023134c4084b618c462d8433c472185f60e443908320a5af00bc64352d5881e3ec2969c5cb0abd29ce53982d514454b4609284848dd70ab416786eaa59f132422252cd8a2a023c28c52cb8c2a12d433852c9a592167c2d08c06a59330342ce8c10a05340a40424d6f836635ba963c0250691122e254848aa58b15d430752c380ee100a960c0a101754afe1c38392a56b004c95a52bd84a60aba95dc14101e54ae60a29016a56f010c0208d50a56b00a41a452b38b9a155a4aec95d02a6245a279c67d0a3d13be27784f2a56314b42d18558a55b05dc11981a4a5574954954c137022d4a9618881f8a547054c0a7890ea54308ec0d5529588d212d4934528f87ba0fd2945c4b119ad227e22f889ea36f186c2ea86748e171c2c33c4759859246da26ec4dd01b640dc3ac47c78d621f1a7e3c6531f8d4a1e0198dc699130efc64452858cfa11cc324522188b6488461a4cd197d63342727c6251c9e3f4a93ec1cf0295235e09a804911ad49e609a80f2a4ef173c124417b82f606a293ac5810f61) (ReplayFast.packedGroup 6 0x106c7dc81a48aef475c453858d0c12029a051c0a3014a16120f1c1211a36078c2bb8d2304ea34ac139809505ca1b4611790f08aef15dc0f18273004e160424d8d111a7115de01481f883c700a41af81211a36006c67380c306de0dcc68f8d331a72078c68881211a36015c01486d1045a08bc1158d231a56349409780430aee4132355c6ab21491b460908d1b0036008404a86b7967602122c5c02719f915de64a875b2149051613981a8824305140908d3b0ae708ec691823121e108860af8d1e824304840a2809d1a3a0104050809f00ae30841108d27045a348c2bb858b036e34e435b85731a5d1ade1f6902a8b1715dc04e8d1d0242010402b86b7205515de04e8d1d028a0884693822f1a5608ac69282a9045a348c0b4812100ae024c0149053206e073406f85b308fa3e4469842218366348c013809f014230840de8d391a520a2c0d4857f258904860a2809d1a3a006c01081210256347c6958d01047243ca0a2c0210036025404281451a5634a414384da828b162c1108d230142027c61086d10aee0512368c5e30b151ade1f683e90f19162e69d809d1a3a04ac16682211a46010404f8057012600a401384d71a4a05a4154858b039a16cc69886d100e21adc06f847d1f211b46014801b004202541f183ed073634cc697918f06bd162e020805701261b4482986b72056037c1f683e908fa34bc7ce8d3089af0aec0ee422189ae08822c2c5850b16183a2f2cd33012234422c3c027034d088601381a480af0fcc10a8027034a0fcc02b8d3b045235ba02bc3f3042a009c02b81dd1a4a088469581a718f61c9a02bc021042a006c1f980290026009c610925d00ae069c2c1858680af00a415183f3042a024c04a80a10836029468d8f911a3a34c42f285610b1234bc02b871789d234da1f9c2151a46089c2f08d3a87230f8c1f88d3111ea0fcc2d982fb07211be601581f88d470f8c1f683e91a6634bc698804d0e2d15c61f1822920990c5e695812f1a3604ac3514293812a02d2148c3ed207900d602685711a761be468f8d2f1a5a0fc404a8c2106fe0a4c2b085691a4635141168c9f006a44bc0d3802716760c5c1488d1a85270be41ef835701861c746948d1b05264ae46388d23050e34741138d2b00824b4237cc3f1012a023487e837c8ae334bc69683f104620dfc2b886cb9f0a347a2b8cc210d96030c68d803720764ae40098029014215c47dc46cb85f20f7c07b87671a4a34ac0218125044240ac0618d1b0df240ec691809321f10a3e13180a1051d0fce1f88d3111ea0f741f946a7847a089604a82e48447033c68f82251a46088c878422585f20fb42b08357208e115c1128d27037234846738aad051634ac9568a6f07c23492112c0cf0d96347a111c091012a308469181e78362348412482050ea5072611181c8823f42b46914095812a348c0a2811f1a5e288469d85791a52359c1b98722828b06dc69c411f8f3a34cc04a8d23023e020c1ef81e71a36050c09e81451a56347469b82250082413482386a70efa111c69a8a211a7643441ab81b705f234e41bc8d2c8efb025469181e71a36050c6958225023e04f468e80410f3a34cc1ef904d208e359c3be85691a0e34ea3bec357036206dc17c8d211a5234e43be8d2c9a0f020c86846a7812a348c0f38d1b028634ac112811f027a3474020879d1a660f7c826904701060d6468385610d4d079e539879d1a660f7c04a8d23026a04ec09c8d1d1a6e34ac22781e68f3b02546918db91a7230845108d671a7643c41bd92c300ee101c3ce85cf0a0d36e604a81b71a4536960618d1a8dd70b04375417d82fa07726b7c6991a551ab62c081a6812b025468d8083144234ec6948d6f051644e204ac0831b4a09cc51080c31a76347c6b78135027605bc68680951a6e45642b08d2f205a113c1f586ad0e3a0d626d2c083034a05bc5108d6f1a75360e1f68d3a9adf34840dd90bb1a71359e69a8ce7019e04dc68f4a219ace030c68d81431a5605145104d679a3e04e4695813b144134460de8d2699fb09cc0d24ced9a660244667c1b91a4d0a4e1ef822d18e2347402086f90ac215ec1ab8d3b208e32a41498d2b045204ac8264ca9834a009c05b46f9845a35140d586f91a41140e2b080071a6608ec69d80b1810619cc69b84e70a0613fc68f80c51a69001e1198d25008608ec69d821501060f8c242902b0d3e40dc2ee85b30ce634c469b84e908fa125468e80950552037a001c12f04ea00048268689192a001c0cf40018002000c0584c7b8af6307e0dd8d38968f027c7cd4b3b811a29ce0618d1e8f1b34c49528d2e8e6306f469c47279a522ab469043e18086088482641e387be0f741f083e31a5e34c469b8d3b009a4a9467e81e31a4d1be60d88d290516348a36ac30d199d1a9e2f18d3a8d4731c468e46978176346a1fbc631193500160d98d2302de1be4396878d208e1a5c1f683f7000a15846b18d0d1a4a08e46888d2b025e346c0d484d7851634a2002c3ed0e1e41641ac80051a62135c0b28d368d3b088c36a4699850a34a21dbc3bb24a10c1e24a8f9c83c716242bc8d23036a34e20b2c11f07be05941ab90470e620fd41fb83a309d60e6c40380291a3a04ac0948d2b1a360a4c05d4165823e0bdc7c884951a3a04ac0948d2b1a3608e414982e4800b0bfc69882f91a5a001417b81bd1a72)) (q (ReplayFast.packedGroup 6 0x349410f81310086413464a90a521261b4c0b481230b6608bc0e682d51a5504c6693878f062d048e02190930da6048a08fc1b10261001e6938095028a34e400d811f1a460dc4203800720ce49dc1248c210362348463f818f0b61047e11685812109006e08f8d2f028a34e40e381c91a62079c69682f9001634ec1f6819b06ae411c3de81e3049a34ac68f822b0035079e1bb90fa83c7071c04a8c2103cd07260228145038e002c69d82271a5e0fb43de824d049208ac0ef83171a4a424c2d981690e65071e0e481c71a4907260f18d311a5e34cc08f819b20b21c548298169043e025c02a8d3b062e072411790aa83c734bc69983df000202540268c9f1a46071c692824d00aa08bc69d8d2b062e0f8464a900704e6075613a8696838f02540cfd0df1861066e0cd8d230ac2051469c80551a7615a4697819f069e071c699906706c20924003851c838f44ec0a28d3900aa34ec0cd8d230ad234bc2b0819f069e34c469281ad0f6234b20d6c5b307e20fa447a87210a7216b20cfc1451a72015469d837106e60db46968095007630c46928d350ac24a946998095072213ac27a82208337158404a822d210905160db81bb1a463484116873900da1b2a098cd271a4208ac86c4129843a4132091c24b03be0722090c0010525037e1ef875681b335146908c1f01631be43564093812607e2056c239046608ec6958d251a7604bc0218570812700ac17b8309062234b469883dd1ac63c74692872f1a7501c60468d1f00db34a41458da480af338401ad12b0516339a00dcd25024a0f82005c00b1fb6349c69c8ce100f24242005cfdb1a4e34e404a8ce1047615ec8424007880613142034001812a008400d802903c634bc0038d1d00020fb41f583e507be34ec69b8d311a6612541cc88070ae60ff2001c27d14e500060908d1b14e600040588f851a4d000600080711a46078c69781211a36015c0058d3b0ad2000c3688d2a801700040388d230242346c02b8093047a08dc6958d25025e09d41d3400183c634bc0908d1b089634d40008d370016048c6858d1e801701c469180d91a561b44005827301b20894695400b815a00d469d806d21a2002a06cc1e31a5e048468d80711a46015c13a80ad00da40ac005835300e2348c049819b0939002e02b904d192a411c0388d2303c6002c6974035815a01c469181e31a5e015c2b48035000234dc0038d1d0036008404a80451a62125407d8084815b02b469380b180e23382056c0711a46078c6978057046208ac69d8d250ad2010c80790a480e3000469b80710466349411d8d3b0086015c0908d1b047234ac0978485038e02b404a84e8815b001c68e81e31a5e11f424a82a71a6101c603881e31a5e048468d8093004e161c2b083590e3215f40d28273214635ba038c071000234dc0038d1d03c634bc0908d1b00ae009c2258d35015a030c68f850125d234c4058809680e3000469b81211a36006c0108d33131229ca000c0270002348c038823919fa000469180710242346c09881e31a5e113c0038d1d00ae024c34480431a4a0adc89040b18ac2069a038cd2b03c634bc04981211a3601c481690410002348c098844f00ae1a241f08d25046601b2038c0011a4609cc0908d1b0262009c0d48503034900060908d1b000209d40588d2a8003078c69780711a7615a40908d1b0262113c02b809300021a22058c1b31a4e078c69780711a7615a4058809504e60b92058c1e31a5e048468d8093045608bc6928d2b04ea1aac81640718366349c118807100db001c68e8029004e010c0228d2500da34c2038c1211a3604c40f18d2f089e015c049868904e609d43538d2a80db07740788f90800f01b40038d2680db01b469d81211a36006c010809504621ada003c00719c101b60038d2321e201b40038d230242346c1178d2b04ea01c2036c1211a36001c691807104ea34ac036822480e3078c69783ed0242346c09480570082121438e90930d92001c6918569001501b60f18d2f07da001c69185690242346c094804100ae09cc01ad093090a1b2438e800b833e002c1ab400781a6001c01a802700da08cc11c822d1a4a34ac6938145016101b60038586806b078c697812100360084013809507da0fac69d8d37047606b40428263014e106c07d4007804e001c11c86990349001e2b08d2b00e234e42ba857b01be078c6978d3b07da048406991d71a3604a40208057012600a4009801b0042009c04a8c21090a1a2438e844f089634dc69a800701b2349c036849b1a66098c7dc82991e8e191c82c84791a620de401a40d98242346c2b08d2b00e234e42bd8d3b01be078c69783ed000e009c0588d2501b20a8c0ea81df03c634bc1f681211a3604a4020805705a2091206cc1e31a5e048468d80410252024c02b8689089634d42278d37205640dc1ea80d91a3e03f410c40b183c634bc0908d1b008204a404980570d12112c69a844f1a6e40ac81b8795055203f41ea82191a3d001e0948007016234ca06fc1e31a5e34ec1f681211a3604a40208057012600a404a8273255a40ac69290370552037c23e8f911a6242d438b407181a6078c69781210036008404a85990aee08ec03883df0bca0212038c12103c6034c2cc85770476160c68d8129008234bc02b80930052004c00d8021004e025461080710afa162c8168d3709d2) (q (ReplayFast.packedGroup 6 0x1dba369d2cd08061452368cc110baa304a365c52b2085049609381251fc91b261658051096e3dac0fa46b7898203ac94646ad8c26185459546ab8a6a0772354c18f19351a9e4d98c4916511a8e075920e8d334ab460c82bf047204fc1724697853e1ed22a7c54f0b591a260578e288b6b09ac300864c86830e2c1a085b48bcb148c181458b9f9e09e22c3c2530f31160e384920a89db1164894413385a2480461a89d70f5613b4099458188d630d2005c00b0b1d15fe22f8fa88afb1164097457b85a242022bbc9b5166115d619992d28ae73f843e18c6d0e9a2d6415745718ae2233416088ca8ae30b1c16188f28a3b0b2c16489988a070b2c162898c89eb03cc07c8141072512761d58e3a880f0c541af43f580f21e6a1f9c02700564a24622834a87db00bc08d415d80e601ec0ae43eb863e46f21f4c25722be391a1f0cc2d031e07321efc18f19c90f7612e80b686c70c541b143d584a242a21dac18f0cd63db41d3cc8304dd0e463bf864a86db106c20c8f7a86cb2ffc50d4359894a134c689848886af119460e4353804e004c0ca434f869e3bb40d88ec0869f06dc0dd8eac86570b3c0a68c28862f3d242ad4303863e444a17fc60d254d0bde29685a525310aa60a682f10dee12dc32f42a7829a427214cc18d18b90a2e25a828a852712d4492428b815230e2122d115048a11a42358b9884fb11a45d7424b89a2272a122d115048a2f4a0b0c3f902c1091688a8467174508ce2698bd0844b2f1c26a8be2844749145f3422189a6300210fc25f17d1086e71580c7019a36b210cce49017e37e210bcc71053108562e7840283e712a42e0838b076a4b5202ac03900a9079e12e8c5e83c70b2c2e48051096e07ca091c25f0245075619892ce839b17342ae41c9881e3b620e3c2bf0572034c4bc4145899605120d6c45718e9069e13d84491fa5066e16a8253015e118c6e2417785a6406a0b4c6010bfe1cdc0b2c26f063647ba0a2c47b087d04c6265843f06ea1cda097c40b063e12cc2164123989a048676984e6823f0cc423d40d9858e479a058c013251902b68fc8c5c812f061c8ff4095831a09ba049c02d1e8e0cac39b40718b9e052a036d27f231a2eca02bc08b00cd00d62e78c0a8017182c2fe8296800b08f467f40038cd20472000c00107e6000402b8d2b043600d46934001801600040018d2f000a01e404a80910d4634cc69d806d1a4606dc69c85791f05002e00090f3000a002c6908ced00db000c69783e31a76162404940038242346c00283df0005002e0b7800500f2069c0058d27037a34e485c857b1b0634ba005c00500f2025404886a31a6634ec1ef85891a5d0006000800b1a46015e34c81211a3600147fd8d21037201c2000c1211a3600140008070806b00140908b3b1a35000600081b9036600d4690816f1a4500d600280790366069469140019a56002c691805700da34b400080431a4a05dc0228d31000a01d49438d21006a333a036c1211a36001403680719676349a036c057008234740228d31008634940908d1b000a000c0368713000a01e40de81b91a72358c69090b900e101b6610872d037a34e46b18d290aea18bc140860f07ea125c1d1904480af048468d812f000a01e4826904700da00d402b8d271a5a06f40dc8d391a4242e468680719a5e158406f406d8242346c001800480af001403a80730002308401a8d271a520a04146821700ab05bc36a403580e20012005c1211a3600140618d1f011a43c2003c1f7049100160038ce1000e00046108039001601f410a823b046608e469d8d251a56010c02a8d3307c601b469781bd037234e4690816f000a00d42b0857f0bba19cc2d98d291a6e34c400d8165209634b201ac007037234840de8d3900ae34a4391803480db015c02a8d33001608cc692823b1a7601b493a85811a5a0d3c0d68d3080db1cc40034057800e002c0dc8d2102de0154699807d0072000461081bd1a7234a40368d2f00ae025c2bf801a80db160404940579a5a001c694800b047634ec0dc8d2100aa34cc1f1835105f20df402b912b00da0a2c68f8d1b015a411c1aa844f1a1634da02bc001012a158438780b5208e02b468d4055801608ec69d800700aa06e469081bd1a7234a41b8837b06ee34bc69a8d2d0446015a02ac0070e6201541b28d2e812f00e40008c2103723484694816f22560a3400d405580aa001c04b912b042d025e02a800700da347c0dc8d211a52015c323850f08f50156005823b1a7608cc6928043047234ac10a80971a62079c69682f900a9025e69d8d2500860bfc02ac56107da000404a8357208e02d4826812f1a35006e13486d4801700e400380950d0a34c4022801b1a5e0f9417f81bd0372002c6908d291a7634345569139051608742b08d2b1a3604bc824401b803634cc01c8095010a009400c8d390b020dc41b1401b800e1cc400380951842006c69780550ac215ec2bf85751a7608740dc8d211a522ab489c828b1a560a0468d86730c1e04bc69b80971a62124435440558606001a00dc5810161001e69381451a72006c0038d23045a160406c4007800e34cc693801b0076025402a83e307ba34ec69882310d090156693811f00aa34ea08fcd270336047c692821f0262010c8268c95214a09cc00d803b000202540918d31009a021411781d51a55048e693819b023e) (ReplayFast.packedGroup 6 0x11b43d0908d0f3e191c150862f1ace095c040807f00720b8c3bd82dd10e602ac43b42dd910a0b721c1c01d006e003c13a86471ace0b34150862f007600e47b0424784ea003c00e86470542095c62f85b080eb12f46314037801e09d400e86470b5e16ac0078599109609d400e8647118a115c31c87ab0dee020403a824d006e091c354926d21161fda00ec383010200dc6d88f85102600e400e81b3017e373a409c0370be348ec6ec438384ea003c42f8e41070623142d3829f1e810e0e2318890848f212c121800f0b521aa43fb401d807200dc2f88e22801f020403a8039001e00741c18247108222dc0ca8cad1472217c3e98812995b01d40408383048e00e408380c9216d28e642f8383007201d40408247108200740078195116e002403f803b20c61424656837f0aaa19b245ecfad08de17fc88f488190f239d40d88e7e87070024040807f00ea00ec01c824d1102217c08388b7019242dc0ac850b098e0e0c656866c916f212c03f8075007222ac0af8153216d2206333866b0b9a173c45882750072020403a824d1082060c42f88bd116e20ec35287a7110223147ac8890910322042ff863f087e28e245bc59d0b4222dc87488c49103007c00792850c9211c44404d1f83623b52659c259192131063068442822b01ac08a447f9e7e3b942b38f2e801b11fc00648a59a3e38d244cc0650b9e084a44ac5cd17d922061a6927290cf0b4c276482f889e388a3cdc5c50f35205e2e285231f29204e004803b003e003c1c1838107f2142c2aa834c9017140486547fb84b2271a13ac2751b810b76440886709660f9a13ac07f029209d44258081006e086c83b8fcb08ae0b7440588130e1e1fea409c84b00fe020416e881305a62232409c03705a638a2405c037112a20bc40b82d10d1110c680f873684eb433c42f884b04ea169c040807f05ca00e440988b705a632ca13ac84b010201fc03a8039006e0b9442f8c41115610c4405815f02a6226445282751c1135be261851494b316fc52c4d67807200dc150825725cd356668f8e32964b104c1c648a785860b1447045938c161804303860d0b262c944534d458066208269dc333243934e6052928c993316a419b84710c92199c3348c98988f132c22245fd8bfa17fc2388c469a6f12d405483e69a6b01248a447ad89b21eb2699cb5b1a6316845a84d2f807e01146ac449189224112111c4d9044534b612189fc9773184c30a8bb89a57010c01f80451aed34a62368d2789861112692cf470885348e16a8a769a43112c2248f0a9a3f347c22784491e51347e795844b1e6d30ae329860f127b106c20c802c81470d74051802c893b182461543ab875612746a383b11c7d24c62e78160925f16845fe429b925e24f449889330535347658185a11621346e28f813b0a29345e55287ff160530865fe84d517ad0e868ba8c02852f0e848068296970b308449d84b11709344e30890a0814f106c0534d119ea23d748c44d0d896e12cc4904d0785be49746484c7d98fa04524dac325136931f685f813c9897010c01f8d74871f0e3c63e92708217042c2588c4a9973111c2248e30971b05047fa8029197127d6300860b0b1d27064e08b8d0b9227d24e0c5c70b8a2702682c5c70b8a26fa681c4070b2d314686b860918a133fe31084d30cf1162e2c582f0856307041584cfd859e1e945d64ced98163d2c5d642af98da1d3415785f71ec51bce3798c4299cf11944424ce180224b1a667c2d11905327e5de85c116cd2d062698b408ae7134c2b94c97859e094c8a880bd1b8932560638dae99070bc463dd0af0c6d1ff628c813718890dc61b887fc8ae7035c255857298930b4c7ec4053820a014a622d2cd02b2146261cc149237d30c625891b89857029c36c4c21895e12dc4b04c1f849a082a605c2cf25792fa67ad8d0297c737240de8dbe978f372405f8e1097670544945470f8e1e30d25d7ca5b175316fc5304ba3960616fc5864b99980a440c4b54b599212054c493427f84fe0b7a34ec3ef0d392d0616889d6967713d41ca4451881e136422847238b8a1c8a3f0c4a70fc11b2e31086ca8b03054c2c049718c46471a3d6c4a925a918a609d87ac87cb14e431441d38a72074a095c46d12e1014e0958052871f0f941c7473189861cc259ac5cf1f8d2cae0fe8fd4955b13246824a7389922ea2537c67d229d288625e8c2a943700fc95b413d827a402214dc6151a2d098e131829a8dfb16fc37e49e38b7e325a4e5c62b22b516de31185b6936b12fc7eb49b194ae26c24d9c4a71c05125e24b91a693132cd426a8b4091e7021c8844831827e3352403c4951f211ef626285cb07f21ec619983d08f3b42a42a3479b895e0c7c23292de8b033ffc85785808f2b0b3c39c477d8efa052a3c6c6e504f11dfe26a87088efb173c8ef46278c4e3aca3b3c4d505aa415a3abc0af0ead114e205861d08ca12b47e48fab0f421e7c846874307ce02f4229475b870a1d941c1475785aa094c92f470982a21c22340c52d219a1a042c6475382a6119c41841818342060239cc2531f411cce30a8c388e6311bc21f472fa58210fa396c46d24311c9e0a68ffe8e4712cc8ec428b8c2a0a2a390c611228d1c762e790828e33148c905471788c6278a348c4b501521a441f34713829a3d64387d0af1ffd1c2663490e10eb11be6329841323f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b068dd820e9bbf377c0648e929737118c2348b9a9d670b1c16488da973b11a42318b9c9d5b266c1618a7098a70b346294bb38b8a48da2b8c57117660b14165897e802f00ac00b819497c348245f0427d8b3e09f2755c43f06ea110a49fc4a9127d3a9e0a587f69d331f3c22184bd09c137ce04a8df2964b1c7c0a58b249d17194c209860e987f054c61f4e7f968e36e2737c2c9241916161ae841d0b092d3e16c82db01092c6e6389126850f095c143826c916f2c6c45b8b4e9a2f182421f421784be085c15d4bb3859215c254bc4a7095a2a5a58dc8b70b822c6a4ebc2c9176502ae2d080aa88a7135422946c988d6118c5e8457f8b921b22055c0ab17ae15fc3188d3312ca2c0c3898aa504be1a445db8f5907d22fbc25581c887d311b463a428b848642c2118c40b0515002e317822f0462002a055c63125922f5c30e862f003216642318f590f3e3d6c3a18e6f17de1364055845113ae3a6468b81a303420d4416685d30caa097c2c682bb0572182407381d705320fa2737cb031eb21eac37b879f1eb6118c00c8e6f196a0b344eb901b099e0c0c4f94e6f8ca62c0c00c8aa51a2e0b44267901b16aa27cc12b8e6f04dd02ae7ad84d90156097c68b4e7584be39d415d457f8afe2ff273acc710539399e0d091b28aff399c5eb8e750afe2a943cf8f5b0af62c0a053c0e9014d39d612f8e7505760b3444f4e7581a603ac4f88bee9cdf06340c38e569ccf2ff44b28b0302a20b2423586191cb306f461f4e57927a0fa272ac331048d318e264833118c5343626a845f1d3132ee16492ca9147228c6868b1281b7133406d43c3957e34cc51683c30c6e1eac37b892d164f05343ac43c396a22c9c1ad8e55078632ea72acd33157e28b45a286370f3e3d6c63484d9167d370633f877c9977325c4d881d2992f03ac12c87fb0606051c64842af858a0b548f284d301ae0abc3e14c39861e30e482b4573858a15ca59bc2cb23cd2626262851e8e1f262426984d9166d1a2e6e0911e8bb3187c234819b197634443878c97024e0fbc2ec8feb0d15394e03284cd02312c9e5938b5a9c8f02bc12982d51c8e3e82728c0af24bd391e3718e4f18da133c72392bc9c97134c8764e49815e13647274e4781a6445a720cdc1087d38fe33f8f769ba337440328dfc964f28b453e819b167d0a4e1498b2712411f863f08b50964f12d42558b26905b20b450a882d05aa299271dce3301863a6a71ad2b5001d2cbe2e38b2e9c6300cc5a34e2b9f6a17dc7d04e1b968e10fa366d2e10d99384670884b709622c62708c927095e247a123c443048e105c20a88c5831a061c016481f903e23145324e098b2609b2701d2b50da9380609b90169bfb132c63a843f082e1fde3fb811a9ba3132c63a843f088a105c20a83491ba200c43fb447b88f6311a27dc4d109f5024e26580650236039c7db829918ba061c0494df3830e2d1a6f8c4cb00fe311c88f803320e92ce62318b389bbb0b3c0a990c50e71374694e83489b97371492a47af841a1ebc1084dc998e24aaa6e3ccc52555340e304860d1a05371609f926e9b8318345254d2581ea0d4c62e400f801e349269ac00f1a6930ae0078c2a8147003c051493d801e24f224ec00f0939341e0078d069063003c41843df801e0f7a1dac00f07690db6007836c87c3003c1f043f3801e0fca36cc00f0db10fa600783e88d0b003c34246d5801e1b5200dc00f0035001600780048127003c0494ca3801e328a6dcc00f1f712f960078be4985b003c6164daf801e40a26d6c00f22dd36a60078dc69b4b003c7de4cab801e32aa6c1c00f1ee935d60078f6c87fb003c1fe4ce5801e33926b3c00f1e6134fe007918e9a03003c92e4cef801e414266fc00f20d533560078cd4995b003c6774c4d801e3402503c00f140d30960078c249883003c7bd4085801e0212016c00f00592d1e0078f46963f003c7aa4a39859226b60a682f485530b24154498f8b7e2d5a401c80312120b2c4c749778e3a0f9246bc31f123d231616082c5121122de2e285bf163d228e25a84b3123d127e0c1883a837f003c961909881b7003c0328cb7100a235c08d409984a6302c1678dc511460bc404c810301b606fc24f45ef990217bc93448b184ae101a3cdc4b3063e1e6c2f685ef203a444a455c72322591f862e385bf13590a4e25382928ddf035c3f086ef257909ae128826a912314945ab487b8b9e019410848778c3e344a439c065023521b60a9830e90bf40cc107484b805e3172405c80b18e90c0e14c8812825f0c0c8c3812e9027003c8a08c4d03a224f23fbd17d02390236046913a8fc706844bb47b1968e02d23bdc64d0c0209b21c1ccdf1a7d0b8e0c785cd20610b762e291f284eb102c2c34247988209ba040c26f0c1a1cda03fc26f0c1a10fa01dc1b31c3500e62e587b0803b00741374037815236a200fc45d21d50076306911e801f09d4007801d0c8e231413a800f003a191c01b8d67059a115c2cc884b0c721e843d586f72036007c84e82c90fee217c13a800f003a191c01b8d67059a0a8431784570b3200ec01c837b06f2169445887e3100a21b43918f6110f6182439b401f909609d4007801d0c8e00dc6b382cd0b32115c31c87ab0dee406c3fb884b029a1f8c064801f001e0074425824706f60de440280370b3209d422b863907060e6c30481531156) (ReplayFast.packedGroup 6 0x116c93484b30b3e0ccc90e85750a5e17ba5b2c0a518822c7e0158313163d167e2cf8b8e91632d94458832d066e3c740c5819300322d1c7ac80ab1a3a3d8422b845b24d13d6625184429a3b0cdc22048b196ca116c19686191162251c7ba8469246a30f493448b18c322d9422d88b1252a27aa458cb6508b60cb491a8b5f187a480222dc32d0b32347422d88b1031e15d268ed23525b2489a5b2c9331a3a3e545b2832d0c223e5c7ac87a1241a254c7cdc5a117153e5e2d08bd69f2b3db4497846b1ef21ea42d086db1f1730847f44e59816e105c88f4d1d8c3218c468e89331ef611a40a68e589ef716845db4f5d91de25a446f891b21de241217bc19305ed2d962d08c0892a711b40ea459592a612dc2ca4b5f88c611a45d049338b42259214dc933053612dc2558b5e927f24fc4a284b3127124fe25a84b716c90a6e32e8933127e0a6a61ecc3d1eb93dd62cf89669ebf02ac7af4f6d8156168452d4f6b88c6291a7b1cf63128e12c45d84f63895a12d44b04f618c3a187c5234f5f8b3e297a04cca5315fe02645504f5d96ce12dc4a34f558c1a18040f289f49d5b306444482e497c346745f04ba7a24e3064071927d010903be077839496c7478c5b184a9174d30ee61d8eac844b2be42568ad8844308841124eb3881a3ec21dbd1af076e0e025bcceb316f224527a9d2a506fd26764ce88dd058e245a4cec2c9059626723a0c0f10e813d2e218826d1e8f0ce41938d829463360c136445388a629aa474c8e9096212dc5184f3188a6243a760c25b04dd257e9498b1e91d717cc2a248e991d212bc475455ba44a257a196c32d0ab50f1e760820c865b02ac3188599065a4b641e1432d865a02ac318801907860f1c2658f31150217ba7a0c18b168d3cc600c85991aea400269bc4cb150201fc21f841718810f1e2cc832d015618c41e183c71a6e3cbe59084b7125934de4018d370c3e38649348f2b88c62cfa785c5cf0f2d3b36698893b0952255a698c4b709562df21e3c52d078d254e4a984a9126d2de6165899a8b2b12ac5bc432d8b3234c496c8b311a6214b42ca8469157e3864055832d145a26bc59084b319d50cb631880ab0032166419685ef854236922cacd310156166480085950b964a2418d8e1908d23b342f784b3094e2e444df8a35159e2df45d28f0b150917be2f78c5d14ed3c2e0758259241d3b363868c3d0bdd29de53b82c1058e262a53bc9a1058629da761c97b0586284273fc14b18062bfc52989ed174a2a8270ccb570b8626ba69bc0ab145930f625a84b312752cee25d8b3a98770b041638986974b070c1564b9d8db2163a2a6c54d1d85087e638821f05390cb6196921c93d7167c5dd48b18b3e2e92340c02f0239161629690cd061248e222dc59f181e17045c743c7867a487217fc25f249d09f613e8bb1095e2d9a13ec4ad252d02ae055827d08b60bfc3e9855a85ff02ac22d852d003216641e3866304ae331c20a82ff1cfe068434043c7815614b431780190b32484c8ea85572472068400483c688b702ac2c288b10b7a172c2e6859f17762f6c4fb8b8f08b60b1c58448b18b0a156c12b80ab0032166430c859f17762f6c5ce8fc90f421eac84686f71a6e259c9538f97031e062c4fb8ecd00522c24121901b21620b346d68aa88f472e2426792be8b0b095c05580190b324b643d185bd0cc619ac2e58cc7081222c434081a104de064c1b689eb06a2161405180b10e3e15c430c8c3d17422eac23184d9187530f6234893324d127ae0d1880e9163166445847a3815638642cc85950326062c29685570c5e48d412b801918560c6c96c861913d62d9c5d089cf1756172423184d91eb2103c254926905861e8c54849eb8c3227ac2348c3d220e10b4763c4b316f9386631780ab0b3216540c58257003214b40c98c2b0aae0c6c5988b45167e129c9104c3f859a406a340c52d0c5e38621b8d00106e20dd42ca866b0cce4004785851e86e3165433586672002147c1b4868084fb02ac308801906e2156c13e83371e3a063c0c581930c322d1c2cf8c01181e1b244fb85c31f921e84975873712cd09f61b880ab04fa30fc1b88ec71e560c6c2cf8bbb24422f6a795cf1d01553ca638686709e3b166418b4c3f831e167c60089f70c322c2412182c7187d3b6612488409d8f167c5dd84ad18011f7e11687de974b303c2e189f68f6301e4202455b8b3e2d4a1b8c0ab1db22e9490986630b3214b419b862f06e2163c3d8860d1d8d0dc676c80ab174a0cdc1b8859906fe0d74296855b2426198c00c81a1032639fa5d2c0ab1db2006478e833b0652359c296862f0b3200245d28e198b1e1ec631790d320e21ec49734ba58156166496c862f015614b476c8f1d067600641948d67034230ac91a8ba51ea600246dc84090636489c30c92691f9238647a64f1d86e23b64318859908ee0e12785c9e10d013bb60ad8db09db302ac2cc800911613b1e2cc85570cd6110a458c62f11623b621e3c52d068639fa1b8c599015614b43188019078e48d41b886630cd610140f0808f0116446c3f1835d06de0da42ad82571882064c08e8e7f1d8d0dc61e3852d0c5e16641b88ed9a236433476ac1a30bc10f1e29685990802172c90e83c7060b00241824ecd803216646778c2d0aad3b1e122815b0012331c0508db09d8b05344ae4ec38872183a3a3c13f0e8d)) (q (ReplayFast.packedGroup 6 0x324a17cc099098e18c4150819b1a3216c45718d06801b187c31987a10eda41cc30885250f320bf43c08c150f3e1b842118a910f2a003213ac1c51605089631882a115ce30ec1e141c58336187c31987a10eda20ec0c18631054209c206fc4091f110266318819b054208940ad82750132256c74a8e930b6216ac1bd837306f215847488e8f1d1a037c17c87150d0e0c8419183a3083e071204cc6310542187c31987a10eda16fc41d81831f3202647a78f6310ed026631882a10c3e18cc3d0876d1076060c7cc85bf083e187c31987ab0dee1e846368f4f10ee260c04c890484eb2c0c318819b0542089430f86330f421db42df883b03063e6413a44dd8422464c109427595fe3d3c6ee891a844b18c40cd8d75044a187c31987a10eda13740a589871076060c57e825104e91376318819b1aea089430f8633115636a42e780650f521b6c5db8bfd09ba054c3a9840d19b2133c5f78303154936a631882a1224609f48058c93858241dc55248ab8c62066c30f86330f421e043b685bf1076324c0c18a2504fa402c1608f5911562a126bac2a1099634646e385b11a0f38bc05f8de2844b0f0c0cd86310542187c68c8d07243e36a41128d749b53187c4dd89a09a0f2c0c31882a11a32187c31987a10f02324c56f88ab159d1b2e0ce86ca974b0cbc6c14b4b81ce371468342a785920a9a54fcffb255a30624c3c19b0c3e18cc3d586f702962d2c5d289871f4e2a7a6a2c8051b5200d256dc2711a8a10c24c1cf510f561bdc3cf86e10c3e0b3c91181af05dd09d67a8879f0dc2187c56d85bf04ea21dc211818513053776258900a932b170c4d043578296187c0cd8e7f17060d5c2e18995131536960cd89a11cfe170c1ab4d7583362d2c6894d3785820b1c4c04d1d93220b0c53341c59ea21e848928d1c801b3d443d08c6d0c3e18447ee82ad038a161c04d800c974b2e94167909f13d1324e2df8adb0a4a480c59bc18306361442571d017198a4aa2562ce45202e04dc6fb80c91d45045680b8cc500ee04dc08a47178e2e405c09b8dde91c70b2416088e2932b0b3c84f490fa39626544878ae7130a4bac59b920d15ca12ac562846d19262b8a0dfc083037d34be164919a8abf246c0a9896087c3417c1f081cd0c1602521efcf570b9a47542af834307bd256e4ad814d233e2be2005c22d00150f0e31883c299eb0b046ee4ced858233b2409cd4910250c0e6a483029017202c67a479b88ca1e6a4bbc4cd12ed1146311845087e7008c1f9450d897614324bfc97f1497400c5254d19a0063d2a651d0031a6d1f8e29a87e298b7130462d407f899601fa2fec5a90bf918a6047862897cb00a47e24bb9808234ba556c611177113f620a8aac834f188c0d344dd895a13f21f5c5c507d50cae160832a86af12b41ab412d825a13721a0c5c106810fce00a83f28a1b199c2864a69a4c62f92043c0871a31278e25989e2876b3d5c1da43e19eae0f8252cd263194528166d282708a2321ec2888bcc92b724540a9895a91ab23542318985932a0b2c487497fa00635d213aca050c661e7c37087a11d8615c4308920315b6149418d81830102261413a82c314d2296453542758c22260c4ca827512fd26162b88a0524060c6c56d818301021494319879f0dc21e847618611058e0b044c1898514b3102c9158a5891ab0b1c164846311a93d067a0890b059626427a0c2c705922342502c61d0c3e49641608a0494eb3d0453a82c512313d6654882c115bd340e2ff8d029e830b2416089029e3b0c940b04b81a42e2e02763cc25022d026625884ab096e0262211c6110a4a33e421184a09cab0b4c1534e2b944e284416882a69c13294c2568a3c9a732b7c94a891a9a3b2c0c5db8cbb12c92e0e56f8a3d177a273c5d28a909517400c0408f4704dd2a260c192050a8d264e3068aad2332360a4c1c99313061e544e148e995121294545473983360c6c198873911d247ec30f8cf90ab748942ad84b71705302e19c87cf968e1f3a521c19b0e411ce630884b91a261bec2f6861d0c3e14fc5214103974a302c167919702061ce446a42e3939e0b0c548424f8cd6062c007419b833602ac2cc863105420b8c12780ab06a318c4150907714ed0cb633586631a72183a0cdc63101564b247b6819b0c320cb42cc859f05423dec2348fc90f3e1d0c7cb80af21820d447044c3b88da396438b419b83363db2499c969059627e2497c9470596273a0cdc5a1125e3de43cf87431f2e4a043d486db0dc211ac00c8bef03362a947c5893302961fec18182cd099e38aa5b9c14b14ed0f9e57383e715b12d2e0a58c3a93d7256c1648af8875311ac1d448b188c62d72364c4a71d8d093e0558f61049d11565e884af16e5093e68e88b108aa132c1968019049e449472a921e849f0cb422a89eb1a3a1b247cb892f24d22d2c2528f9b066201d41274d1d803222c422a832d066e292e040873703263d024f5c455065a02ac318859e8d1703ac64845ef8e2e2baa2cfc46d0d1515d601480b688b722fc60a88b288ab116c7bd8f9708d23db47a8879f0e86187c31892c90156166420580af08aa0d442c98a4a849f16845f742038406093a22dc0ab0c320cb42ba92350b32116c96c8b5f1f9249a43d586f70b3e12cc51e8adf02ee273a2cfca35137e05dc567457593d63d7c30f8469065a02ac00c85990c62) (ReplayFast.packedGroup 6 0xb2c0288fb2924f2f1c487c0c9018636ca029cf0f1cda3bd479c8df700a6367247ac8f513fe37ba3b8c8fb068a33843b8807f1c6210fa47fc70f1c8602fc6fa48fb899613341a248f985961c8238bc71709c21c3c0de81b71e1a126c77348e38352210246ac2d504a63922455d17716ad21de58b84d91629213e8308b1a8ff31fe40d881b31d611fe676781b91d5117c63fc81b30be11fe66e780bf1c2d1ce60fe82be8e2f1c5c6fb4723993a0d2a38bc0bf15891c5672280bf1bed1bbe1ad825918551b3630485ff12bd003e0c58193001d0cf619e84008d9309bc3068440844749141118bd0849f0cdc2d282f72426093c80046a9858a1bba298c6c91391022e87b87db067a13242e58a8124a600bc007853100ce022c7c88fae8d3b118c5b7447988f22b1c255890a8d0f332436c8db88c7319645c491db070e33da08fcc75023e01d222fc61d08be307230fc04b008e3dc22f7c04b008e08422ecc18f0b9e09bc2ec860b186d17660c78f5704de33943059110874f441c18d83a68b63149467c8b37107511e625b84a912210a6e32c829a886336b45a5802c88574a941be4409830e33921dac5250a7e36f425042fd8a4a4062156c33d00e909ee1da8f57031e0f8462f8a810686360a00ecd291816061c00e41cd99de073206fc4131f81003600680df04f6118c522427b801a11a423180df0c3e066c3188ae9173e18d43d586f704f62c9c4a6427b88ae09ea06fc00d1ed6037c17e419988ae328a06fc00d08c62cfc00682ad08c611ac06f8409033606643e9861f08ae066c4e98f3315260b1c2e183370296344c647894909562f0a204c00d08c62baa06fc00d08c62f5c1e186310812187c0cd80de881318c4006845704f6187c0cd84090c6a1e842358463055a003422b89d31e660ea44a488d50b8603642558739191e2f0a204c00d08c60ab430f8457033618c430886350f4209ec4878ab4855b0ab40c7842b001a11a4204861f033618c431a87a108620664512861f0c6a1eac37b8b2711f110c600686310c2224348a58431241a2b0c19982a121a910c60c78430855b066c00684790332187c31a87ab0dee10ac2348409164e066c3188943055a23e223cc42b15a60032218ca25196110ae215800d08ae10c40c7801c8863187c0cd84310c6a1eac37b8b2708f1037e2df852501be3dbc12889c488f3187c0cd8431001a06642318409033618c44a588fb055b16fc1564431801a118c218841f156910c61e1842b001a118c30f819b15ce16fc06f8253033618c453582ad15cd10ae006846b08d210242158ad708d211ac4a082c9029a066c1698c288857003423584630812187c22b819b0c2210ac0cc86350f4210c40c790f7083e2c6473789268863187c31a87ab0dee10c459389268863187c21886350f4218444a4920d03aa2db2218c6310cb60b244f582ad11fd10ae006846b08c62b9220fc18f066e0f82204c631001a115c13d82fd96be0032156c52518363dba13dc4cb1c81066630f86350f3e1b841608253059e09ec0628c2881bf18d43d086110a4a33e43cc831b01bd00360068a610336187c31987ab0dee003417e819905a6406c4fc4199801a18c415082fd03be41dc0cd861f0c661e7c3708f5b1556488c1568bad18d234440cc869c8657026456d42fd961a003617e800d0c620a840cd832b0c721eac37b824912f6090c84580c91ba90f9e7cc832f9832060c5b542fd8c621aa40cd832b05fa003431882a1175e0cbc4778a5b0a4a27349708e2a865f196c16488e30d9a23b2195c00d144d0bf631886a90336003431882a1175e0bf452d86390f421e043b68525139a41cc0c1831b0a2228d43918a3c85fb34641e142f9829e2662006c00d0336187c31987ab0dee1e84636863105420be417e907703363d740a6832b2116262a191c8ad154e1f9217ec00d05f21c340cd861f123626546ee8aff1a7218c41508abf08da39642f74275829a157a081c183193500360cd810305fa0be413a84c70492003431882a1065e0c8c2d284791dfa1c5c1abc24313b10c8e0cd8631054209d426382fd05f2092419783230b5d0cbe5718eff1c5e090c05789d88647040c17e82f903360c8c124800d0c620a8419785c3048633ac77e8eff06f23be42158dd4865f1fe44ec89f7140a02bc0ce802b005206a405b8e14864718c4150907717050bf6081800d05f2092431882a10336213c502802b005218c41508aeb016e02bc2f78e1d1c5e11e42d281a90366385217cc6310d52003213ac103001a09d41358b7306ad09d6081800d0c3e09ac56f8b731b4909ae31886a8844b32dc0e2c899011a21ea081c00d0c620a8404cc43120060cbc502400d838a003404c81030336187c31987a1211a245456c80a9096a0f9a04cc00d038a026411281039a5e2592006c1030336071431882a104ea187c31987a10eda20ec0c18f990b7e3d3c43b826b001909d6081819b0c3e18cc3d0876d1076060c2df81c50c620a8456f891b1f3212d47a78720820702640cd861f0c661e843b69073063620ec0c185bf038a1eac37b879f0dc231b431882a104ea3e647a7887705f2061408185cf236a395448241038206262a17cc31b00ea3b3213ac4c3109e061412389a0838b0be40e28275013213ac0cd861f0c661e843c0863108b62edc17e8b3d0bb22a9217ec6310542))) (q (q (ReplayFast.packedGroup 6 0x147c0f5851481170a8471586470c8a18fc18b82690bbe0f8412483170316064c40188ab1c32022c23a852f0a0e152c40d8e408a5f22ac2ef83e104920c5c895852f05be20b479f8ee5036a3c1a297c3e1062e2c54037818b032644ac0a1881b0a5e0e6c01b481b872230ac1c6408b9156177c237807501163844270870f103538ae2ef83e1049238a413488ab1c5638c4720c2df105a3cfc0de8f069c63050c717c8f507ea2822715c2690316064c89582a10c7a15243078c2b071a0b7c4168f0703663b92714c3e11c3b31741248e0f8bbe0b7c455882d1e0e06e475f4e0b8d4e3bb25acc14b0d4e0b7c4168f3a963b05ec4204b158b963d9a504ca091b61035e4968b53145a29f406b8b4491e70eac4798b13970606f44934037875628a448f8b13163a00dc58a4ab996b2053c0a68ab8939b18b44e64e0781560372461c04b1de2230a107cc33204a083a6fac5a30c9537c612189f29bdf07440c04211842202341094c778c1245345a34885910a31da6f4c13520fd22167e688849b7b18b46de4de5a46a0fe43de83331ea5378e01791cc9bbf3eec4424ddd9fd225aa6eac3971ba926564ca8b0c929305344a44dcfa59216ac61482491b9d375620c84bf09ce0e4a6e7c5df0da23c4a5d9c613176536fe60284ad178136f633e9136845721ec44c831b04561ecc4024db3994e2baa633cc671f9a33226d4caff095a2b7a350c6a10ad9369e85383989b4b132c94e87369b3b0ce439b4b9d980a12bc5ca4a0f8baa283a40bc6130966205a56accab067e11123c2c7850692110202bc02f00ad0d6620783588d0f49ec56a435f84be1a1a1a5c6531cad0cd60f08b9c84cb0744132406380c60cd44984025802200941a591e0847b08f41af859687b7133403083da95af1334030915295ab2b542528ad69aeb0cc462343738b2e0dcc2c74d6fa3223fca69ec4cd022e46ac88541bf828206fa69cc37706f610f2673cf2d0ad23b8a5f4c387239126ce81c89d892c326cc25284ab12c126ce5f384b112ad03fe67389b301fe31da2a1c31b0a851b866578be90ed5069e7ad86e1034d10ce18f84329a6f18443a44d2f863601d2692c051209d32660558720958b12dc2f647198b3a1c6227ac4c11589124e24984f481bf12f406f4409802a10220c0c53503010f860c783e08bfb17f464c4b258c1a2c92051c0490145042e164810a8ecf188c3b34d1d898e3b1a68dcd252041325e1ad8c96846311741184133858204ca143c2870e6934566518df087d712cc1f54d11805233922f6c5ed1a25093618f854681f7093407d911c9a0f194c69e84131b712d762548b5c853b068414e4261898e045a0c0c26103010dc62d2837086f30ddc1bc851499ef3adc76b81af1ded33b64e7828b152133ae14589be9987358c6614ce1987a489c3904cd989760e7a664c461245125463098c0c855f254454a82af149132fe0db8ece880b01dc2024c9d84de25fc37c4c9386a630ee60d87f7005e01aa61bc9ed095a273a60fc30d0a6d27be025804700e601f460f491d923a27ba460c30d118130c61648c30985334b4588467b858e19ea1c6d20f162e0e3260ec259057e222469245379f2614da60dc3ed2519305e801824706720c9c5ffc4090059080e017820292ff25fc04c8ca3149609a42a64bc78d4244c2460c8c104dd16be5c785c5180d0f7e0c7841f0b5e0f7a5d6c97b0b9228d25d2c5a525b11276305849c8ff3383c13487f8969706a489592da855b11ac15649d38b8a2d9a40bc31f102d0ab6231894881170ab4045491d88d6118c4e940d781ae33b201bc19d015e00da483c7f716964a7a162c907123a0b1453c4ad995b22ff25cfcc130b7e30321dfc3bf06f92e265508aff2112294a40dcd151036283a593c4c3164e35ba39fc6130e7d261e4c38b94920f0b241608906970749b46df80bf1c0d2dae0618da691a3171c4684b2781f62b4a4e4c153164d17b62f689c88adb148c2b6442b88560f425a5c03100d52cde54284b315212ca655084ad152128be9218a2e964f053446c4a1f9342171c581487590ea287a58dc0bf1c152c662e285c713212c5e04181d711112bb616882d314212ba62598b8a82873314648814305752b9e032832512612b960ac851691eb305c75640cf819e031c70543ab91ea02fc1d54adb96be2bb205ece37017a3a7a27fcde501923a5a1dec50709fe0ef41c94983930627f2487c90f1d3d268e0648de692532b0c4d149218e1e299a46bc92111ae24a256cc5c713d91cbe09b872e95a7346c0ac851e94cf37a40648e9c89eb32fc27a4a1786862e92500ca0105aa0b4c5334a0194020b4450b4ac78b8e237a562cd49127a0e7a035c7f700d601dc7f94ac385860b1c53c49a3931a0b044d14a93a2e62ef22b2c5650ac63b72540c82d11563cea535cb1105822aba522ca19181928c669b8d1c8f1b189433b878d0f890d961b282d517fe29aa2a1c5230a8528662e28b949407286416882d31405289625d91b093ff3ce478181b51dbd27ae29e895a939b19f432649c98c2646a2458c9fd059625aa234c469116127163098615176d0e061ae830d0701261e18f8bc09307171c606495f88c611ac5b6417d82fa082a453c271031a28c2446c88d1c511d8e3b18b288a07229c2818906929722ac2ef834e9287317c0c7860b245908b611681e49283) (ReplayFast.packedGroup 6 0x100e103890f029a06ec73843b182921424611830e81db20b416f8493037d035e150801b0c560ec413480ed0c9219a406b843f0793101c36640d78542006c31580ed0c9219f406b40ed81da0f2463a8031109e02221e4c0ed01af1a9c0ad80d7109e2822076c2a10c86006c2d183b101da31d43988d27082a130c019866d06920f2459340fb86ae2baa076c2a10c86006c1d8826901f6213c0768e2e86c7090c33d4209a11626ba076ca9f227a168c315818d006e082426d9071080e100c2cb8ad30db2127425d80ed09d22b92104c209031a1e2c60c81ff17d6369c504850b00d20eac51482d3156103ee150801b0b460ec407d8353016e0f8207dc2a10c86006c1d882690c5600dc1f08cc52572405c1b18b4319b2020c03b866b0c1e03ec35583c6881302dc50443b184de317412e80b704fe0ec21f0c2df076320b40344363a5721ff21a2ce830186387a196c60f163e48e2112c22511ce248c48f8925090e24aa112c14d142a2ad45588ab7090e2af200dc00900361a3400d807b004202dc00c80730542056449386471411082659591bb00f23ab2103c8d709fd00c641682df0061035e0ad882d05be268c74d4087942a299455989090d522ada034cbf9019a3252018c15b09c2248200dc01b054200c4034808701ae07ae1348033030e07ac322863f104a380a0f5c8fb0ee22b54412863b0f15035e019912b0b5a0a8412483530e46065405b810502ea035a043c031003601a447d85ad054209bc0bc8087044a0d143b888bd0c8a19b44208207023a37a408d40878b5a09bc0bc8ed880d3006c018808700d2061c0c681eb109e331495c901720c220b427a8083026e347449041eb8062006c043806904b609a489582a103d6191431f8475104a082212dc4cb048d082689581eb031a061c2d68bed098e082410288ab0bbe0474441850f04b620b416f8b211e4e0ec479a425b8862429c12d41eb8b5a022c0f586a7020a36c4186d07f01063e120f5c5ad17da08140824069803600c40438269225616b4150824906a601a405b81050c7e0c3423a8c9d03d61c3c7688eea861b16b48958249117a0554186882d05be3c4445585df036e3b92186c01706a61a2c20e853684b70eac5904105820e03342f840f3819a1c52043c26f02f2021a06bc6450c7e10e41c840378cfa3da2018c03100360a8401b834501ae00cc8ee82690e4600a418680b70c7618fc7b48e0a81af16b41f981a9129500de018801b0b5a0a8401b803304d222f40ad8069030e2d1c06b87850aea022206bc63f183d02260ad8a0880d309241a980b704b500de00d85ad0542317445e882d05be056c13781791572035a018c01b011200c4079826908ea0a8431f8645006e213c66292b9016e405c83080a1105a004c1a98077026e33647b480691ac2299c49284d9124500de1b1912b08ea04147b4832d04b64154102850717d6369c01b432d88ea3da4895850f0a121ddc8e18036822b0ae41178eac820b44ac2d6824906a6096c6f18115105a0b7c93c88831e22041c496810501521d74596425b8b5a2c4a079c01b18ba20b416f8087035606a403c808307ea0054013802b01e6102403381bf9ac224b206bc8791d3d00c61508089003611bc018912b04d201d427085ad0e1e035c16f882d1dc206dc79e40d780ea1c3c27081430bbe22ac10c403185420224237801b00ea31742d682df09c2056c387882d00623aec79289eb1e79022600d85ad0542022c044867d02b61a9c504884f0659022615085ad011209a4045825b030e035c35381bf166a1c5a0dfc2a10b5a022c0ad84011412213c95c9061105a13bc27f87631691035e7b4912b07c2035c50492b9202e4b0c28b40d7903e20b416f86ad0b5a0fd47c289ff037e2b842de8beb01ad0f860a18a09028644ac1fa81e91d5a2cac0ff8beb05d200da12dc353016e28241fa81150bc60b7c41688ab1bda02fc71c41bf8292228c4ff830f15c104561fa88f48117110422285ff0cd21922044c5ad05421b24137860104ba192405b867d1c15021e2d6894a806339cc0dd8ea48037022c1508031010e191c322863f128644044bf824925123e940d4801b1081021e0188ca301160a84044818f0b9a250c44a81e718be317432186a7016e096c26e80871b6102260188ca301160a84124808901ea15545f6814b0d4e0cb207acf4904de156430092488113328c150854f0aa62fb413786a702f21fe2018c2a10062191c4a1808b00620a84322863f0c8e0924044847501ea064c1348b150f7503d612481be8113285c21c854d163900c604580f518be063c2e685d91d82096426e80310112383a07ac08b0542045470e818b0aa6155413480f51c620cb616f85df150103d6353867d162a2fac63f86491f4a489c251861701ea15c416f85df115620b467987be81eb2c5c07a920e837f0fcc47141158bbe285c63a826f0aa622f427088ab0e1e37e40668f4281170a841f0808b149614bc32386450c7e11d418b910117da131c0c9818b04d2045460d854b065a06fc12485df18560e4461d849711ea01e420184e9115623cc43b82188a5f022c52583e10542177c714852f100619f40a586a705be2a02401c3e12202100496b84c703d20472297c5df07c2292c15088ab0a5e19f45ac452f83260f84880852f05be20b479d80cd1bd914be0a586b7098e)) (q (ReplayFast.packedGroup 6 0x2cfa1fece2d003641da043cabf010e24b414e8b5105920ff42378b31167e263c11843fd8cfa0ff47ef8a2c87fb021c49682c90cfa07a4139814d1892133c1fe84c30a32311459f801b1cb204e434443fd810e24b416481e9029a0bc4380829d16a22cc40048cbb0b8a1f8401b8b20810f19f40f4829d16a2131c043897714fa38b45168253034e2cfc55f83fd080f02bc7d08e4f0dca133c381918b0a310ff614e8b510cfa021c4bb8a7d1c5a28b459f82530c4a07a4309846f16623e8420586e311221e620d3c2c1157d021e59f808714fa38b45168253157e0b0414e8b51164217140f4861316f62d141fe8b310aee12cc205866f034e32021fece4714f9021e043834988de3452043c29d16a22c84598857709662cc459f8655053a2d4400f8b570e7a1a9463981830d2e021c7cc41e983d228b41698abe842f103c26c87b883d30b340f48a7d053e18b410b433f8c5637d214ec0d7157e38b4516829d04b23e6434c818f135e09241218cd11d92168c0ce8b52853b38b45168abf14fa0b7c160829d047e092467e818f0b9a4ac45a9429d957e38b451682d301ae3bdc12189af031e17349588b4b19ed09e6312827917e23f4a11dc4671109085691f857a83d30b4455f415d8baa16fc37040d7853e006a046c2d50c4d01f626d878e80ab37c4581403380fa104c30285ff00aa169c019815b07ea130c33e846f0c9a349c04681e91efe0ff419f87fd02722d1c06b860d0bfe0a72046c46f0cfa104c593403380aa169c20b8413099600cc222846f18f2191c7c7870f1bc100ce02a85a702ba01f43068439006609240468c4d05723742019c43900aa169c0ae807d082a00cc5a38349042a132c02a815d082e104c11d8406842b169c302817120b608544104407838a3a9a11dc5a70c0a17fc33e82150c9900ce21c803300fd084e12189e480ab01f420a84170c1a182430285ff1f5a056c265823b0c92022c3338dfd0236038c0af907f00f217840a589cb00aa084a11dc5ff082a1834304860508e248e4203858d047617fc7d6815b0996046c0f08d3482bb01f420b84130bfe168c7d6815d087210dc0ad90f50b9a3a9a0aec4150bfe18242fe85a32472105c30686050c92022c3338055256101f603e807b00e618142ff815d14a219f4237864d0bc2340c14f8dae82bb400c0ae419183220624016447582ea3c22218cf11080706f40db8eca87e70e9445a82fb185d0f864ae8ec5029e2bea13ac55f029e09d457f43d79d0606d473d43c98b4648b21dec9e902a2266a1d9c4cb18ea13dc6238417120d0d7e32a879106bd0ec6023804d07ad0e4605585ec86cf0fb488c432d88b21354256840b12e22c143e187c9211a1b6c5918dfa856b18548e24293866e292a0fac6130b921db436b86711c7a0ecc0fa427f9e92172c8aa423d8b3a148c2b7422d805e1ddc0ca4207856a334a0f5cf0d02eb348471284471c4103d634d91670bc503b64e7824315bd033e0678e3a806332e4452401b80120a8400d862b00621a340ba897f0a5a168c07a826901da0cb430786690cfa3fe45b2925481eb168c1f980f482eb0a84018801b040e085411682150d1a18ac134823d006607ac0ca816b02ea0cb211ec7370116182432280ec845b09bc040807f13c2164a10ac4cb0d1a18ac32186470cda01fc27b8d17188e31d41348415082e00cc0f5834900aa44641e7811d02361fdc3be8c1902ae08f469a4207854200c4346801b0c56021c1348207042a09fc23a86490cd208b213fc62b098e08b654f832d0a6a14cc304843105322c5c20388510902164210ac2a1003618ac1038031042a11d432486691b8e0f8210ac2a10036021c1348207006219f426380ed0c12085405b80e1202d085641682df042a20b45f6820505be06f46eb80bf1c3d085671b80bf1bd5081e15086470c86021c1348031040e213c10a918309c21a9c47f421597da131c11684db1b8a1a2c27485150da608541f28b50845b30640ff85d100d20f9451582d31575081e16f82070d4e20b41f092b9016e3cdc5aa870e840f131c1f080b7202e2d0c0704205840a0922043c2a100363174137808704fe3174416826f0c1a18ac103822d044b089475e81b91e0908960de81bb1d5d081e4fa8fdb108106fe1d58a00810f0a84323826f04ba02dc62e83e080630a8400d862b01ae191c322836701da18242968533010e00c401983491e161dba018c2a100360d9c134862b080e0a8400d80d70c8e19141b380ed0a5a021c45e807502b600c44278a9f0b223f6c58940ed84d218ac1e48390810f0d9c13482a1003618ac678836704d20a8400d862b080e006c150862b01ae191c322836704d21b34043884f153e16440f090d302b2214460c848103ee2c4a043c47505be20b40438abf09762fac2de81bf006e0ef41a9876f005e081c076851a840f140493c8cd8837f1ab440f88a307620c3c0a68206810f0b7c23a881f0d5a20b40438293157e00dc1a9876f076203e401781be810f115c40f86ad052620b445b8087044a0c3a1b3c3670542035c323801b04de164c4f088bd18ba01d4018436781ae006c150864706ce0fce31583170b0a0fcc0d2823b13c245ea1b3c0d705421914323801b04de164c4f08c5d105a115c12e84750c1a164c1b38b3b010e0a4c05b82df0d5a207c1d88403006e1f847be81bd121d) (q (ReplayFast.packedGroup 6 0x2e6c4d885cb066648d42154437946e066c21b8427158110de21b846316ba2e5a21bc5250af619640cd85851742187431a84371ede1e8418d81830f0214422c2c58515ee270a2c2c19b0c3a18d43d0876d25c6273a2bdc4630af6253c2558bca8af7118c22b8c7508d7253c25a8ba085230a444b0845718ea01b2148c06d08ae31d4799806d08d6115c2318bc3095235d44af401b853e4a1400d422ba546053c1154227844e0a4217cc47101ad096e4f6824315fd04264e482f91199014e230885a8097400c12d4049858e171c36b81092421011e024804b008e409c84380528aef18ac7f645758b52250a2afc4c3181611122acc5c50eda0c7c3ce4555831e1a5a0dcc5c30371153e2fe846f0cfa130c801801d07661744841416595163464623826902c903e62d480f884234a9c61640998bfa0262001c6670422000a2a6c15304290bf630982fc878712a4759423b8c4a0f0a010c021047503e652880f8841302a41044433896610ca1dcc4cb182d02de25b83b8813f027c05b454b894e1eda29fc5351ccd0f2629683c8840f129c8e9413f827e081a1dac5bf07690e36306838c85fb16fc17e453b8ca632721dcc5c9077114de1408cc28a670d6c5d3452f9ca217dc5bb451b9ffe3f3c3ca45178c960a7c528801a8a2b1c2c3e1853b2435026606b80988a2716fc2d8450d815618da284c5c11b45141e194903489ff389c05f8dda80bb01745a741f7a0360b1c8998700833f09240fb8c5c812342cc04887b3033e47f226ec5a325b112b61688b10894312cc3994347868e4a0224bc5250e7d124e23882a11a31121e19884c908da11c4545816b06a6047c8858dc921fe38346e54485898a1c72215c3f908550a0e2ea86cb0f8e462205bc283016d06e60e181b88903009c3a0401d88da007221bc19b19f105b60b6819e85230a442b492570e350f5e1688e0687870b1c12182d321c50c0e05a80a108810a5e9208c0283cb36e40f2427d87ae3a7a09bc2b720dd04b66e6812d1cf202fc70a81371f96405a115c0af11c904b60648dcc8137325c65a8303059a133c096406d9b5208ac036809b038609f412186ea84fb3824517827d045701b47b181df045509f66d4809b00da090c7b1827d03be052c329824903860a5c33f91011b7e2bdc1e142978c5a095c14f82971ddd0d6637b828a8457052c594409b977a12b4601406d84fa026c61b85cf1ec601b404d8c3706b208ac21b868686b3173c7b186551c7d08ae04d8c3704560d6421bc6530b9e38fc7b1422b813630dc32e8f6304560ac631b8ccf05a21e843d5814918da1bdc72982ef047e034c158905a859f173c71f422b9ec6066c88285cf00db01b43298e3e825b02ac702409b986e28bc13e85d9078612147b1827d09463fbc2408c971b522ca404d84ad19ea2e8204dc4851b523d8c13e84a31fde120464b8b29059e094c032907908fa03f432c86570cba2ec43128c030a4a026c3b586ff045642c47ff85990b3a08fc0a48c0120b62264340862b0db2448421b409b9eb6419425086770cf22e2404d840b0bae04b2242cf6304fa128c7f78e090903019483c86530c5a1a5c12b829f030e1b544538397179908ae2a0853f030608aa21bcca10b1d0f0e5db84ad17f90d6654b88e8853b31041fb4241894619643d191b684770a6412c80e7211e1ce468842379a7e00d2104c14f047507a631282d51c95075e26884a50d06335c36781490ebd06e61688362834f11841ac411584b20452018c0311ab103e623983f90eb501ae03580f8810f11f42704081810e2d6c0cd8081157d02b60e085ba8103021c5ad86370f3e3d6c3d08781010202b41fb808716b609ac16682d114fa0b4c516825f057205c432a8b5703ae386414a924f046e2d4c6818cc6815b02040438b5b0c6e1eac37b808716b6406c13589ae8103069c0438b5b0c6e1eac37b879f1eb61e843b6886116a20f0c0408a7d2162333c3ff82d10482049c70383ef090a1a7c05685dd037220ea056c561115502060438b5b16a2069c30c84370e4202044d789bb16ad02060438b5b015a24b41e1825716a218dc3d0876d0c3207a416689c7010107a60438b5b015a24b45a886370f421db430c8e05099e0c0c040cb57168a33e441d84a70636060c0408b30834f07a40438b5b0c6e1e84056892d0cb619740d382c714fa26bc32a826b16a208245988a5718ca0c6c2bb88051ed20194289800284130964056892d010e2d6c4058b3f03922d120f4c08716b618dc3d0876d015a24b45a6867f03d2196c0d382c714fa26bc12c877d04d62c845a8879b1662059423d41e9810e2d6c31b87a103d22d343d586f7010e2d6c1358153041107a6043867f169a2d6c056892d16a22ecc59089770b0229f2056c08716b62afc16480ad169a12c40f4829d0e4107a655f80ad169a05440438b5b059202ac5168709232a134c22b8edb18ea2d12056c08716b6066c0f4808716b62afc16480fd0c6e1c843d584a3096a12ac79786f716622d1459f8f2b0e2605341538a7d04120b3438e80ad0a1a29620f4c1e9053b0a7421bc98f16a10a760438b5b157e18dc3d586f704d6053410441e9810e066c5ad4087810e0a744318e2d1326006c13640879662021c5a681e9157e054c21b429d810e2d3455f8153164212bc14e8b510b8a07a4309830f034e0ff453e443789da) (ReplayFast.packedGroup 6 0x33fc072c3c91171031e04088ad109a010402180e502da0194260886f00be00f4022881317ca22fc26783bf0b8247a420c88b9072a169c063416d82da047608e88ac835f01040228043109a20ac45086f318c10666020804320ca066441f8c61104506663a58041008a310a0b6c8ad00ca21bc71684af109a01044508815149a224a08ec041008603ac42680e59056318416881f4818f46bc644830b06fd00060208045008619f4263800100122fb407287770402031c72f81111ba63a0408e80cb1de5047623980d704e1031e004867d104a0ba433e8009104a46bc5f68201112a01040218be5023a124424a925109be02d46ff8e5d0086010472d80c714a211cc7c488b90bbe3984731844b1526158c4458865111e10a421083ea818f01040218853018e2174730411d8cfa0024263877700be00f408e811109ea00ac672411d898e19f428c906d08e61042072c67d0012209401f804301ca286c69591af1896047424a8d7b18e235042278892823b0ba469540e581ca011401f800917da07fc6b281fb1b0206bc6b48c5d224103960048bed03fe07ec2638041007e03946a981191a9a047489081af1a9d04760ab8155039e1a12072c0090cfa209407280eb05d1039606080e5092a30cc638867d001220946509121235e00fc1cd8319234a22e408e889302da0e0c6a5416d807e113c6c986731b0d04766b68da10ad23642060d1711add000633e8045007e010c000860320fa309c660907b202a2e3483640018cfa00040609101116625dc71684c7007e010c06b8ae304e220840ed802f1ff903065f684c70cfa030406b907704e209b4306860104ba192c61d855110421a042809143177d03065f685bd1a2a0ab2000c4c70cfa2944239819900024a7c92880c10796044428f40c1898e011401f8043023a055c6bb8d6302da35a40d98d80800329440cc854f117211cc7168bed098e00fc02182cb023600046628307018235e414a80f7235e35ac6cf85691b1d03062de803f03ee03046a141f7807e010c21487ef1072202412182d303ed0c1e022803f1b2a03046a342cb88e60104021830702220b2c89f8db7019a3982183c473098e13cc2398e2d190e004c20442cb80820114183419988e62fb4263867d0082011488083f907aa29bc45989770596066408883c5060f39ac0668dba8333046c1e983070332201a165c045007e0f041e78d95019a0002156c03f008620cc3f6885510a60b1c12187e7056907d637a87cb2102224a0f6c4b1095e1f620f1c1e31c5a30420f1c1e313ee2c2428687ab0dee30fc58482c707ee060c0fa850d0f421b5c12b82b90ff607045ed8bf50392090c32c81ec83eb14344b381e3161207d412189f683eb1eac37b81e3133a26b458441e384d6301c607850d0f421db4055825701b342a441d406184b21a62024c1e30b8e077c318804901b207d4055850d0f421db415684cb0a72095c0b48c9b0a76060c1a987f70a8e018418d8c47090e11ea156c1f50a1a1e843b680ab03c6036426580490b8e077c29c863104ae05a464d853b192507d606c81e303be18c4150832a823f124c1d940d9801a14343d0876d0b8e1864055804903be15c468981e301b22bbc6978e3c81b3003428687ab0dee1e843b680ab03c60a2c71e8d2f11f901260f1804903be14e431881f5001a14343d087ab0dee05dc15682cb0722036408f86c712a90e4636389188597242c7d3893483c701240ef81e3058e0b0c16581f51542114c17142cb92263cc448641f583be052a0f1c00d015601b42e387208093061407e81df0a720fdc16585c7001a02ac2f6859b002e18dc258806d0b8e1e843d5876d0dee1504290804915de078c57d40498092422a0f1d1f91a0d05de1fb818302ee00342e280ab03c607d41658ac483eb078c1fb818302ee0034055839112260b1c121850d03ea1e821c8c3f7030617142cd800d0156095c257879b072224bc2b882c7133a1864286862f221e1be42f9916d1221078e1fb818302ee003405586310b8a166c0f188d911ba186428684af0f3618bc68987a9125e1b6c37c81090396247427c41e3801a17141fb8183096e0e4428e82c90a1a1ea436d8cc9130905de1d18b7923f605dc46d899b077a01541d1861105ea1c044de867082ef17241d191fb16f20fdc0c186110cbe19c437b87a102ee01442bf81e3047e10ac1218a0d240110ae1fb806f23f205ac209801700ea209c4414177922a05dc28688ec83c718442bf81e3038230741218af115f229c42b9850d14150f561fc8988877f00b468092dc82e744f40b9802c876b09940a543a9973e47ac2ec924a82e705cc0b891ad1f450a4670092b90a3108362d48c84835b4ab4897820c83330c9401484cd072e0efc3fb412b8256115c0cd863116be06b40cc82910752328c13582ad123a170c47c429188ae2d7c14883f70986062c0c9843f18ae21645a34291835a118c5eb41ad82fe06662318bdc82ff14942df800d04ae2a6a095cb5f035a04ac1da8199095205fc22b857b08c62dc45878c4682570a442bd817f02563caa1dac17f08ae0a442bd83b50256328c59c43b582fe115c2bd8ca3033212a434e41998332115c0cd86190c6a1e843b6879f02fe128c308842b076a0f5441d442b88c62f220ccc17f0af606642318bc482ff05fc2548469086e0a4425184570c62))))) (q (q (q (ReplayFast.packedGroup 6 0x6491a811d034204dc8d7858902460d74017806f005a028c05841378346169440741239852081477c8eef1df63c046bf83af0b662e4a08ec5a50a5a028400585570cc61ed400c862f04c643341ae8c4081df097c13640a18652002c00c833b1ace09b2005c5a5001614b4084400b8b4a02842c48cd100161782050c0ef0b4a48d4296862f0b1e446c3f181a3235e02841b783691f1a400495987df25ae0a546c28ef113f502862d28f1f06ba14b42c79235235e04741b580a0823b169478d92350a5a4acc2ab8f19052a199c1d28ef1067e2e4a050c52d0b4a163c6718f8d070a0cec46181e519de028410d40ef8246047429685a501dd04762d2923506ba047478f812b0a723c841b58f1907360fcc78d41238a5a169491a85390c5e3c8c2c7911b06ba047478f83e302563c841b592b31e320a541cd8ef1119e3c6a08ec36f02563c82086c4d50c4612940d389a70e89042631791b31daa163207bcb9901e30424024895a81df3b548d940e5830e37ba06dd12b0359031616a82530c26189420584d52102116428a87668183265c0a989dc80f3084c57a4045876a36b2021c095168d010602081b3037a3ba2020ccbf1e1d00fe0db8e12807b0cdc20f82931a5201d44d284e11732056c61482491d0d004e18d804a800300f4000800d002622fa01ec8bf0002003401e8783212a143201ec001001a010c45c8041008a22cc28687a118da1d3406d865504be331c01f8001007a106c20c829c80870114021916280bb0a0494d403f9142123c44940138a1a2fcc60a4001909a004c00080c10592231c020803f029a01743f487590e021aec553810d0fea12ac25a87f319161fba02ec0c10002004c0a682c9118e010401f829f00ba1fd46de89cd0fde115c3f884b50152102c21786bd02190176000801301822a9c361876919921fc2009c0c10592010401f80430486017400981f10cb204343608707211501760a680c080270b9c382908a800300040098041008a017444b80790d721d2c247888680f3000402e80130182225c25588430592010401f814d02190176463867d0182004c0208045008601743c487870dea1b3c03c80c501ca12ac247883d0592315445940e5802601040228043107e226c1648c6118aa208c25184b70e3a21a2062c01311421734463867d00ba1e1c36787890dea01040228a1d10fa130c84180da80f30104022889d091e223a02ec45b117e231c022804322c60392000c0130002010402280790faa1f7462180c50eaa1f3437a805d147e231a03cc0130082011403c82c9107e310c3a886b3108e231c0228043182a458c42280e589ba22e203cc4b100260104022803f00f220fc62187550d86053c08640798026231c0208045154e054435c86c10e9606643838c43147e01e417840c180021f92009c8bf0026030406dc041008620ac630884c8183011402186f10d6630548b188b9118e1374459405d8002010402187d118c21f52009c84d002622fc02e886f118e03040008009008a010c3f288ad059212dc25d8c55219222ca060c67d1159017600081ed00ba1f94022804305922a9c35f86c30d66030202ec5c110dd004e42688c7097e00242e78c7f0026106c20c80e4802703dc07788c7007a010401f8027002600a413380f114d23b4c648805d01b503be46384bf0012173c63f80e5097e0e5c0778dd481ef231c25f80090b9e31fc8d88393072e03964638001007a011402187e5115a22fc19182c909621afc62a86b31166458c0c880e4818f11b4655400398d60a640e8893d024500064638001000503161698041008a310c84b91e480f30b4c40640038006052c03c40c18b72179c32f40b38c56455a03cc041008601e4426882b19d2188c4494079915a13544494003818e01e45dc803f008a010c6bb8003016636247fb88308167011403c803f018e02cc0608d9a8167031c01f804500f2000c5dc87471b12047409e8d470166365c0b6844f089236346ca89e11b1603dc0628be10b9a43d207bc03f008a010c07b8d76818b00fc02280431aee16242bc8d691b3214f46b28cfb036a3602060c0b3035d01e60598003023a031c03c80c11436031401f80430e8e35cc09f905b216604da09fc043007e286c09e8d411af63e7c625844f02d904de7f980291f0a32dc1cc40c5810635ba060c0c7143600fc0218c270006047406086ed05be04fc82d862d1b4d030606380b303ed01e6001811d230a031461980c10166031c020803f1ab601e46ae40db853e3552062c003023a45c2059c11d09c1000e06381f50006010401f804300ee038c6a88e5319be449a001c0c703ea1334001811a80f319cc6ab400383ea1df4063803f0086000c15b905b1ae241fc05986451abe35040628d788007099400180790a65000e07380c7023a07d43be807101b635141ed800281b704dc1dd80da826f01c401e8045007e010c8098d77177207440e780e3026e178411b8d891b363e040d741f5823a0ba40fa41f7807e010c6be8d7b0ce635ca0fac0c7007e01145dc80431aee0adc6c480e3023a00fc02280431aee32842728d9b035f19cc6cb411d818e316c26080c7008200fc021884d023a35448d08d5705a220aa0b6c83d05a22072063c16d018e010402288ad109a22840d78c4309a61d4436786b30f9231a440a825f21860afc16681fd08b6) (ReplayFast.packedGroup 6 0x97c5e0819b0a1a1e843cf8a930f023d6c06e924f059a327c15c87bd03820e1c8b141c3a3fa1eba0d7cc09177a01ce03985fd010101ce1ef879104be19540398cc68343061c760415f9e2e3c542418e6482b30df4040414f801e01b2094c293010103de5288bda81e7003c04040718c262cba029d1db1201003e539800f001a254c094807118c601e400783310992256401e89a501e60abc23082af00a616f42e7850312a203da029c40f029e0e1c1e883f100a6298a0a7c3470496053c4784129801e167c14984c90662110c20b844508ae003c0388c6300f21fdc032800d130603cc0948a4914ba284c4be86130586075a094c98302522f6454a89db0c260b0c0f441298eae2aba079caa114aa23545e9407198c603cc094833100e2132427e925300ca052a094c00f0b3d03ce4a9800f001a03cc2e785cb0b7a318c4ac89a5181a184c45880f708ae075207bc6710ec204a2079c4c90cfe420a02bc761199225aa007c33100ea38b40d08c9b01ee0fe40ad800f02b20cc42648057088a110c1b7837b0c1203cc0848dce801f03dc19884c90fb6003c0af41a18526056407b83f9066213247168a8b088619fc1a986050efa1e5c1e687f682bf0cc4628837b25a503de07b81598b9e132419891e1048d04a66ee8c0481ef318c27e84c901ee3e4401c40f789fa3e4407b833109920f4409486630cce05640af84c9038606840d741c3845a39320d7c6090c5e0dcc0ea415f8662442a0acc33109fa29cc2d581f906fd03de19884c901ee1ba4238862d0c0a18348e883d10cce15dc2ef40f792a60cc426484430bfe181430691d10252326c86981e1005e2c940af8d3d00cd03ce055863100ea443427080f704463a9206bc4bf00f103160e480788183090c4df4093a3ee1dba021c60d008501e657a807901262fba04cc62b0cfa145a049c1e70126035c0d78099018a0b4c312806d09ba03cc06089dc81e7088c57940d794a203ca049c093149e2fd406b89e5047617545fb40d783ce035c2ba808081af01e45f740c58126293a03cc079012738b40f34079949e031404981fb03ce0b4c1398539035e17440ac82df049201e46668bed13ca184c0c2897306c6215c0e181f6818b024c4f2861303ce024c0d780c503f60b4c5798973099e01b45378080818b035c1954093835e079c16981d916fa07fc5f380c501262eac0a984ed179503160d781e703b22df40ff8be7153a0b04040821300da2eac0628bca83ff133433e80091f0d07661d181d9095e079c0d7853117ce084c1a441d9835e079c0ec8213010107660ec8bab063e2fdc83987730d8a007c5e541d9835e079c169859903b202040ff821388e20ee420b84f683ff079c315928517ce2eac5e59081194a15f20e5c59d0505035e53980d6818313ac4e881cb018211843a241fb8b8e27920fbc14b14fd07d632e82eb22c1079e5fd81f504d62fbc0fb8bf717f6003428687a10eda066c0f3883a83ef2fec30c81f5001a14343d087810eda066c0d7851317ed07d69268bfb001a14343d586f70f421b5c57a89e5058e01e480d828b059a2a7419783f683e30b0415840c79b3a031a0f3c183035e2df412b8081151615645d541cd831e3d240f385cd04b23e640408ba5039a074492d853701b507b62d4862d2509079618f88eb086507662ce8bf4835f076404081af14a207b44ab8a4f15ea2f9c3bf8bca835f2bd40f681af17ea293c2ce81e483db38b40ec41af835e2fba0f2c28317ed06be0d7827b035e07642aa895717562f2c527816d15e907660ec8bfa835f07645fd8081035e16a42fe81e5246a3794926806d17562f2c5fb8bf5044618543118a0e83cb02042fe81af12ae491c5d5823117950766006850d0f561bdc0ec8a9d15ea1c9c4ab41db8b7e0bfa0ecc1d9001a14343d0876d01562fdc357883a83b32fbc040825904d6066c31b879f1eb61e843c081af249a255c5fb8a43249e34c491a8bf4836f011c0f141af92ae0b2457a41ad91a224da0bbc1771e8105c60b883f6834f00f404041a38baa302201ac0650b9e0fe44cf803483330b041c441918982173c0328397064a0f620c4c0a918cd05b60a6903921361d620acc65517da052a046c52305aa094c310819d0b3a023413c86e30dce161c358844d0add05461698406827f04ac0e94025898a00941fc83b0825f148c2ce812e8077041c05f803b09fd04f614b8465250504de255867082530cc41e941239206170c465411d8fd633fa080c47f0aca339a037c06f05ad03ce33e80d7067d03be79e84f11d3d028e295834080f703ac35b84c107d901ce63b81891bdd011e296862f0156011c1fb808124c248d42d292130cc6095c4bf818b049e08147458cc7071a01cc03d87d7204e1f4c111815f09d20bb2023c0a30a5a18bc055863107ee020412b826b03160bdc2d2800b08ee09146fb80471a1e0e04016828f01e5028e05182cd0a5a18bc05580810b4a002c14290230b1d028e004826b07ee0474040800b246a0bdc0c582570a5a18bc07780a318561bbc039807b02b20402051c2570c620a6c64c80a30ae104760409235244d03be12b8cc7010248d42638c1b1f6e02946388c4121fe0c4c09b40a3a53639d2037c1d900dd0006000812881430004817406f8002424a005c7b50a5a169405092b301de076c2ab8667067e19ac331800b0156)) (q (ReplayFast.packedGroup 6 0x18c1fb81830a8e0c6c7c4815b0a82149c2948521195e095c3cf87431eb609cc544807508823a64332807908ae183c317828d07c22f6c1108e7d247a089c228406389962a245454025804a05fc5c84003801a00940558539224a14343d0876d00c601ec001854103060fda001c06b004a14e4892850d0f4200442928a8310d62b3412f8cbb1272000c04d807903922dc2001c00313a901ee031850d212a009429c8611224a01ac5c8807b09720b04567407b815614343d0876d20e60c7441d86190f3e0094211816704aa2b3c28687ab0dee1e7c7ad87ff1ffe42c41eb83ef024e0874050406b8a1a1e843b680ab0c62040c0ec4063804a2d9c012850d0022018c035825f00f601e429881c9174101ee3c8800280d73d6412b80630022025401289d30a1a1e843c0876d212a02ac30882dd0ce201e45f28bbd20e620ec1d6818314da12344f781c1152606041a54063804a274c28687a10eda02ac30883f7030620ec031893f0ce1018e65880ab004a274c28687a10eda0fdc0c185410a4232bc41d9095002218440c6818703c618bc377807923e625141648adc804b00340128081001e18c400880ab009214343d0876d04ae03642e7806307f226d403c80dd12d1018e008800d015614343d0876d04ae0204007802501b218c4024861100da01ec03540498052173c266806515ce064471f86550fed009600682570a1a1e843b680ab01b2009201ac5cf098a0fe41e88be90385009600680250102003c12b80110a1a1e7c7ad8631006a0684024807b00c601e406e8945094e07244a640dd8c3245a45de407b8102003c00886310cfe2cd403c8a991805018e25f8063005a296462991b0809318c4008800d0a1a1e840408025006a003c3d586f70c2229d4035865912d24b2c024406b94ea1eac37b90950a7212e45d189690e4e2aaa024ca8f0e4e2b7201ac25700ca0254024803520f22ffa02dc097004200b2024c009059d0096040800f002214343d0876d0156173c29c87910bde00940c1883b105222a42c08848802b0e4c03c4011801a14343d0876d002a1684024801101e24b8c5554049802a003428687a10eda16849718b0c802b004400a85390c22020402d84eb001a14343d087ab17661bdc0248137001e01b490f86708093016c27585a10102005429c8a1f0092053c390405b934201ac4f68133002a059416885a10c6e1eac37b82ef0102003c4e78539001a037410e8ccf1c0a0fbc09384cf0f3e1e843b681490c3201ec1fc906d0e42016c333807915ae00944da8b55005a058c4fc907308460c7412a80a082cb00444c5413f899614ec649826e809300540068049133214344c88bb30f4104ce035800d026614343d586f70f42168412b813f15be1564567413f8b42004409f855919d904fe6758a84826f260416881e68267004429c80810127400c0eb407b8a72487a035c093001a0054040806b001e11b41fb818300f6341428687a10eda02ac30885470636323c060c13700f101ee040806b001e14e403d85c5035901ee3088015001a02ac28690950f421db40358081001e04cc1fb81830022151c03d80c105a223da099c8cd1632242c03d8e3c81e314341ac87aa812700340558011002a14e40248999154203c46674011801a02ac29c80150022487c39040118022052c03680f3001a14343d0876d01560fdc24f855a802304fc03580110826130c00686550a720fdc0c180930c5e14343d0876d015602040f185431f1100460358539002205c460e407b863647cc040913500f101ae035800d0a1a1eac37b807b026612d446f413395be0594469407b801a14343d586f7002a04cc03d8adf02cb03b451c4133801a02ac563872080f714343d0908d136501ae006850d0f4200548f3800d0a1a1e84846876d015611ac971896920722ef202dc4a71931005653b801506a202ac28687a104ae1db41378183107624ca00ac65506a214343d0876d04ae02ac00a865b0a7218c464d818306a6005c2cd854103c61484317860f083a016c03d40158cba196c29c8081001e04cc0068049015614343d0876d0e9a05dc5458169099605940c18a891b921be43a7843900f200541a98195183630ec340884b01a6038c8318489208a0eac26989b8802b0054013928d029601aa099c619010214e423680110b4231d40994011810211b42af8011032a0fda099c0810cb614e400a86350f421db40b283f7223230742b840c18636168429c8a31018226f409981e918f6079a0f4c08115be20d47c4872103ae104c23c4133946201244dc8991130204cc64184f11c09030651885a10a7226f456780c103ce1a3c2138d3683cf030417741d98b8a09320ebc46d00fd07561638983135506be3d28fa0821b118408640d1815240e422e80d0800713040758c6b0ff6325c0e78003184a01645a74125804e38d2056d0cb00f101fe623807f09ee0ecc3b88f471be501ce0cd8b3280df06bc0398bb701022f5c151800f224a2e2c7168c0d0336143409587a10e9a01bc261846d18de1eb403c406f97ae2ff4257845f17fa14343d486db17ae09cc44f8d0d18b208a40fa85d7024a01ba039c1af04be01cc04081d517622e945dd852b0aaa2f040cd850d0c361e843d3879f15261e043588f5b01ba48bc927856b10220b342e0838f015a0ae20eac07303da2f0402380731776) (ReplayFast.packedGroup 6 0x10211bc025046307dc21f415181020dd419b82312592166494285fb02a208dc2ce8b08846f166494285fb02a208dc164800f0a9e16744b342378b324a142fd815105a6184c2cc92850c2e19f400784c30b3a16bc5c7854f187212dc4b341518cfa003c2618b8b17ae2c0c2a782d318fe25942de82c9055217ac0a8423181020cdc116c59925924a143168a5f0453167452d4227868634ca111c13b09c501ce25284a900e5088623e841c843f11f41744079873e01e210ec39d00f1086e1ca807881d703ac03c4217883201e20ffc41b00f107ee260807883ef12f403c41f5897601e20f8c65300f107a6311821680ff328c03f4093807a024a0f2c5c503c907361ad81cc83cf11b42af403d8bfa00f20f1c4a509f507663038f5483af32ec3808a3883ab075c07981d483af01d425b806e83ab012425a806e8393436c22784471c2d06ee4408927019206ec5b541c39d12499473b856717b505762ce815c836f115c95740e981d201e20d6c01d0101069e09591ce833705341874003800607520c9c0031819064600181a680af000c02b403d800600f20c5c0031545060600183a882ff000c256417780062e720b9c003182105c60018d2c82d3000c1624167800622c20b2c003130d058e0018a1882c3000c535414f800629120a0c003125104f60018ac2826f000c614413380062702095c0030da104a6001887e8247000c2f440ff8006258a078c003173d037e001887081bb000c46440d980062f7a062c003152903060018bd28157000c53c40a780062c42050c00316d1026e0018b7480f7000c568407580062e52039c003170d01be001896a80d7000c47040678006304a031c0031809016e0018a8680a7000c4c6404d80062aba024c0031781011e00183e52466303201cc00314c500be00189fc8053068c6034025882601e200bc65504be183a008c36704dd00364fb82431611000e0088003001a16f42e5802903361c8403681291709003600b800300220094251826b001a489c64c8029800600441358b73000609ac3864025894609ac040800d0a1a1e84308800f099a12fc03c8f29027a0a5c4ca9283168200944d48122802f004431883048023066c30c8011008e005c01492271d9a0132014c01700f2011c00182490022172c26283f7010248d4199816107f200e4007802f1bc6019c1c3807700923e4426c802901f602d45c1401787ee12ec02380110006014c2a88553010216941f4870d00b6005c8f0836d0e1a066c31b87ab0dee1e7c7ad87a10f0201ac39092cb00c609045dd406b932a4a0c34883571471018e5de869117b9016e0cd8ce080a7011c008800301021cb430c819b1bca30f4913804d8e1a344a023c26b00050046001826b01fa000c0cd863707ee062c094801113f22ef40239227172212cc39082c3155609645ee86a30189011e00180110252020400b87bd246a01e41c389df0091004600181290102066c31b87a10f02004403c80470f7a48d41c3804909b22f6c80889d88093066c31b87a10e9a01cc2a58a92808f000c094819b244e14c43908003033618dc3cf8f5b0f421e040068a7704ae493c0db4011800604a41fb818b0022066c31b879f1eb61e843c08c6d0c32005c913800d04ae011c3518a771a262cdc02484cf1a9213d41b680d30c722c248ae89f68093476c3ff8b08802f003404083f900060ccc91a87bd254a0dfc00180810f7a01341cb85cb066605841fb802f1ace48d40cd86370f561bdc2a48c41002e2ccc2678a2516aa237c48d828b1209005e0018c410ca6066c31b87ab0dee1e7c7ad8049051e1204053801680932814001401791be25a400b891b051619cc02940179236066c31b87ab0dee406c46f4003800601244b2808100d6018c02d8049001e0fdc00b807500de037a03ac0030336003c4de85950e4101be0cd812b00b6018c02483f706a601bc26792bb0282346c37c91f90c2e44643198c190f3e0b347f1406f80b6018c00783f7002e26f4035800d0a1a1e84037839b144101be30880c080d7016c024800316f1018e02d804900062de490f812b0336402c0018063096a2eda031c00312c9016e024805b00062594006806f0d222f5a02dc0490336000c035812b00b60b44153896480b7000c58140498006012402a800d04ae487c28687ab0dee1e7c7ad87a10f021b5c0018b03181227cc85882c7203601ac166924f07ce1fec15d8c072536038c317821e80930034001819b0c62018c2e78065099a187c0408257012a2c0c0f8806b0092016a031d1250006066c040806317ca0ee404d806b1606000c160872115d22eda031c00d04ae449428690950006184403c8075170212e4006850d0f3e3d6c0cd807b00c6134c8b5806b0ffe0a944f88aea80f7000c5fe40758102131c03a80210772000c5b18079001a143412b81c900062f5a03ac081224a00342869095000618440498b630972000c03582c1160501ae0018aa480c7425400181c923ea2dbc1c58bd4804b119461a87a90db61e843a6908d01fd004e0fe826e8023064c1fb4003801a02ac28687a10eda004c1fb8183107642540018063082601e420b84150c1a00940088611012a05cc53a82dc8027004c0c1806a80270094006850d000600443d0876d01561714009854680d73934031c00d1f96000c01285c5015614343d0876d0102))) (q (q (ReplayFast.packedGroup 6 0x326c0c78193063e079421280cb085900ae0a681988043197c36e86710e020614145904f13560142002c1cd01e2019c0c98613000a075403780a7059217e433786710972197c3598f5b0e761b0c01581db02e6097c06e8067000a02040728021012a1f3c06c805700c50086040825f000a01bc164861303aa0124054802100c600b418d8165126200d402781fd240e043a016c04915b610d2015c1cd01e200140ea81930c26029c03782c900720b4c0cd402781d601e2010c2591862313c085401f978e1c6200bc12901bd004e0a982d11465002e00280130006052c010825906b6007c09b82490016017400b80eb224e1c7c16c8289010a055c0f083710256009a00bc003002600141ad801f026e0924005803d04b24a9c023866b005a449c058920f051230b40158221002d00b6001803d02460d6c12c92a701ce30b40698013003e011c32a802d198e18bc2d28109062a0882016c06702e604ac0518074803f096400180050026092457e80610aa20a84668400b8016069a009cb3d04be019415f81c105760b3402c8049000a004c001802d01fa0a8c03d865b058e04dc20684a70a722bac56484d90c4625d45b0867919ba1f0c35a86d7211a1d34388801f074e468c17d832103060ebc0f7407b8302016402486150026129c12f806505760b3400280a7026e3df2032c01300b201242538615000600b403d806501020ca42ae8183014e0b1c0c089aa80f7039c12f835b0422000a032c0e704be0d6c0018c4104dd01660c88003800a000c0a5402182aa038c83440038042011c0014021800603cc0538005002600b402484a700410046075825900220afa001c005000617440094003832600140e9845700ce00b42e3861306b6000c03d82c704b206144d584a70142345419581e7188e09bc04d84f7054205bc18d862309b217fc73a8c73059a1a52001c0590952064c309802d000a000c575405980ce0e2c25481930a4a184c0f491a304a21d4435985090382071a023c667000a011a016c005005d00860c98aad00070614001401381d60d6c32a81fb0cda004c010860d05760afc11a8ec6804307ec01040279a3e3ad2010c0790a0a045a009c14b000b004c166800501d6034c032835b005a03641ff8074802700140738187000a03ac069806506b607340c982590572019c0e08525024600b408c87870d9e3d9403a4005a24e01940028013090a1414729401380ca001401381cd0326019c29284cf00b20d6c009860d057e07040e88119168e1e1c02486cf078601d2009c065000a009c26380210025009e0a3835b098e017c1f681170236055c5a78c90802707340028147099e0b340c98cb300ce097c1af82bf038204ac37e400580ca0d6c0e68013000a369404b8027077e00ac06380808237097c1598cdb0415009e2638027018e049204bc4c710e50016032835b005a07340c98165039a01640c9800504be0afc0e080670a4a04643c186fb0d5e31ca002c0650236055c04b805906b6131c0e6819319220b9415082510c02182c002823900ce087c0af929d069a0c2451d81230b2e4b2417e411b84c2019208cc50900e9025e032815505b60194263811904b20afc0fe8afc8027183403282bf00261ca202cc06506b6131c12c91270532008415f83bf039e085c03c8147184a016465640659b8201940fd80eb0cfe420c89381cd0326058c03281fb01d61954166811b04020acc08c9165027204c427380968263019c1c391ed02e618bc8e1411b859a019c0fd80eb057e1834300860b04be086c03c8387235e046c39291ed0472165c0b94065839a064c033806500e604c403180750716063401c825f057e070453687870d9e05420c6c075071607340c985250c2606342fb825120ba0aec36782cd0f924792098c13100c5063603a838b03d20362098c4d301ce04c43a68761030e029c3a980488263063425280d30262019a0c6cdc100e9061e1dc808082630e2c62191a30181046e15f82bd028e1e4a04bc0eb03f60872032c35b04b2173c26680650532423c04b8d4501020fec299811b010a3354117905a8237038c4448cdf1ca502762ec81930c26173c053804d02c202740318e3f02a607c47ff80f1094a1d2204ec04d02fe058403284cd0b9e04c483281ab031a061c65b8155041e002428582ab1a8a046c04e80688357071443d91451ca500b603284cd0b9e008414c8097005a3c7404041318dfe029c0268fff029232da048c31f040d0146029805100b500660408375003202442bb866906d2003c2cc862b1f5a1ec42f08d1722f1006600c8339044d006600c8337010102de01383b8803334cc0d580b70032007205bc00f00ea0da41ba819301220fc418d802f030a02dc098806e816f02dc39586dd037a25020d5c2411a660fc418d800f00c601d406c81ab09a207cc03341ab804a0dd4118415180c63d1406c4131803216646558a8b026214fc36640918122020419b92c88203118426a82d30a5d024604081510482024413983610b32003c20287b10bc60b941228c0716060b4c0d58100848b09cc20287b105ca09cc3d981ab0b3a100c1698b0884830cdc19e409181220544040800f06ea0cdc2ce840514f62f5c5fe8b0308c2054c2738c211d41024652f81510b322f6c048821588e20202048c62d0c9e3004584815308c2085455485370122) (ReplayFast.packedGroup 6 0x6840d281dd200a371c02a8430808300bc0ad918100ee18341348bb50082360c186805e8083004c0208592812b01dc1cd83110b26429a045c009104901561e981be809b00cc04c91810102004c29680770bc20dcc04f913906d60c5a020c35d010100ce0098077012602148c0803303420694186815b05c2013406586610cce17842c881d90b1e025418a826f093a0114088885e806701dc04980850082056c33480f3006500e656f803917410136042815b0cd2371a020c04d15be01dc0498081010a056c17080a5011646046848013019626845138b0308ce06140208d2313fe44e475c404d80ee024c040808502b60b84052806d029201544e782c7009a2eda02ac07701260204042815b0116004c036814900aa460468480cb08ce0b1c160804101d225b4781404180c2010202ac0770126021417080a500aa25ec43389d880ab090c17a870123ce308402a40a58cd219843338077016214b407285071882029460d408b80ee024c042801300da05245d886150116294c4f680770126021414b89b6811701dc049808515fd00ce045843f253e044401940e98486262a072c06f1a75038e017815900d60dfa02fc05f02f9038657592a31291015602a8a5b21ca2c0a06fcb910baa2e3a06ec4cf09b207d4042851881b3001439740cb89b62002052c0a51f850226044802e818f00140fc8765082a10f2001c1ed0005026604c8002818b084c00140b38166000a060c2f90005006e00d8002817303e400140338066000a01bc0370005022e0458002816f22f400140b1a562000a055d2850005029e5f680028147294400140a1a382000a04fd17b000502768bc800281371264001409788e6000a049c649000502263218002810b19f4001407b8c7e000a03cc63d000501de315800280eb11c400140738b4e000a037c5a9000501ae323800280cf1914001406588de000a031c0f70005017626c823280a7014c4a3405b80260182003c0070229016610a800280af04ec3e0405395be2e84009805317621dfc51e4053802628f40018ba1010211cc5288adf05a619f4164814d015e31243ac851b099e136438181f50dca311428c8277027204d40ce91271519014600185cd0cfa02040c784730419013e1fa8f84809b479c320402783f6009a025c1bd1bd5012607582ba8073040451e402f800638b4024802f0071011e00b82de805f004c83b8365005e0b4c691402fa0ee00bc43a8a270a9a2842021c003002e16a4015402fa0ee000c0408043005e2944895804712de04b40ce80b9144d011e0218047009341dc16f40478072010e001867d1fbe11cc040403984da0f74446402f800619f404084730b6900ae4a1814a802f0ff4001400b800a2d0c21f4005800619a426484c3099607dc00b86510c9218ac3168087001600ac1f88005137a09d4017815b0e1a136401c8c8d03c62bfa01cc4d9191a31240f18a52805f2bac5ed8bd1148e0b4c08e402b800619a400b86490c561d6c0404017800619a400b877a804303ec0ad827504b6007623084d11d41005e0018017217a19a4040857703f2132c261815b002e13240ac84050606282200bc0030c7a132c26180810bfa199421d800b13ce09bc0ad809f1411002e33584c9001631c4830809f0026405c0d0808300ee42cc26b83c6802738b4001400b89860222002c0030bfa1002001c02b000600f4040400380860084001814101e2001405380810092002c0c986130056024c03980ff076619bc22b81b70e86114406040058092053c002801302ce064c30981d50cbe1bdc00e806b00a2029a009c005002e00e405380490326184c0bb8063002600ba01cc02b0102000c0248092802f000c0264005800a058401c81d5005600940408049002e012c02380c6809701240bb40478072075401580b7010100e60238063005600e40404047800a013405382d1014e064c309886c803b059c024814f009e064a005c057004200740058043808e00ac01090030006132c0c981a10096010c18d8081001e2a2c04980a707723d1c0c182c101c249540748067029e01cc24b404780ae008401590030006064c0298047035a00ac80181a100860512023c02b00960c6c80181a10086132c0078a8b01260ee47a3805b0306062c070925501a603a42458066803b00ac01090030006064c0b98059018a02ac029808100960074007831b1542062c230804700b6054c2e28fd109f101660b9802b0042064c0408a8b014e060c168815d00cd015e02c805702e5016601081df00170204001802b001e2a2c08f83530c5e002a02bc02b0042064c2e38003027a077c2918081001e2a2c049818306a6002c2ff87370636151439f8775008e1bdc14580a68043008402480a7000a01bc0268169029e064c30981d50cbe1bdc3934021809200bc053813302ce07540c9806f0c260082028c1371471013e30981d50bf20b9c03a80a71a4a01ba024c0f30055011e55084af00b5002e015803d001e002c54583b91a3209a409f403988da08da01ac45d1bbe16da016cdfb09aa431a015c181005a075402480a700de185401a80050056013201ac181005a012403780a702e2075a016c049014e0604040800b009a00b403a809d005e00d40c1818504fe064a01ac1b900cd00b6005804d02fe0584053861509660ad434192e503321a9436281710206)) (q (ReplayFast.packedGroup 6 0x54c0098003001e096402d814309fe2e0c91d815b0196342c02484d31da1003e000806d01da092456f801314060b7c1718f0319963df4741804d0b7a4a447bb815a800b000456f845d15d5000e001801300b6041c0cf81148007004c16f8019003a0004859823f0102004c00c8005000600240078149006641fc02782f3225e3e0c00d8097006e014426380a70e021d6c2ff8205211a18a41db834f002a2a4c06f80910051003e009801905be370c0078097202e033a007c0130032054c5298aa10582094c0d78bd0800b00040098a2715be020457580af006a11740078085000a025c0fa82df00320a44719400f80022b7c205806d005a2bfa001c001001e03b4009802104b2000c0028a2715fe03ec6d98189006a0b34024891a800700040078021000603b412189d9002625ec1698ca702da00d44f688df03ea0042007c249001e376a010c0130041003e0008003001e008c5818bfd176e054c41b8bd68047000c00780130492008412c81431b56008c01d8a268047000403680230002054c03889cf106e2762011c00100da27144f68a5315b20b1c8f8400f8492000c0408099012e08b4011800f15d5008e057802308ba3762011c0010492004c6d5828700d6280c6eb40038026000c01082490056056c13a8be280430b7c00c8249003b012c6eb401995da0352001c0130002000c0028019147a25ec52380810816117416380b9146a2eb4250401980060204005c001000a025c051824900b601ac00780af001611747a680ed17760114918400f93b2018c022823a8017391471181b51c2d00160008adf15d6004c040809900b601ac22e8a27012e3fc458440038002020404b80a300060b7c0028adf144e2bac58486df1a46067422e8f3b25423b7a002c08100062bb400080810006092416f800501da375a002c081012e000c12482df1bce375c1218056800302040008075000a10fa000c021000217fc02c8092800301540028081087e105c0108445064e0ce4007803d0002420c1ad8bff0ba10006009800109d6002c02c8081005e311c0ad400b810201d400084eb00be020403a800500020b7c005801d09de006469c84d300490076005800109aa0d92005c08100ea08dc040807505be002c067808100ea002c000800f06ca118400e8e4302a608ac018807e803313bc00280210126008c2ff8019087900c67b98818804703bc79c40018102000443a80b7000221d426180310046019403c4031800221d403284c3010200bc2224001810200c45758021007a026c0078bdb008201dc0118aa1179e29045b682c10c261714312800108aa1efa03bc07717a1010603a8005008201e61bb8444808301d40028021012617fc7554031804200c40408075000a111421f8377014100c6020803100ef019401980c7010200bc071403180820b7c02c80d9006200bc0404031800a00cc21e8025010e00c2020c02300b2010402fc087046d010601080810136016400582df0063031c01840238042130c032851e804319a4026844501020ce403c804d005e004c005805f001e00f43348089010a08dc21f80870c1a09bc0ca816b0d9a008c010814b00fd008612480210082038403b4079810219a4333804d0c3e01e419c81a11c3501e6334804d088901de0e18e8480bf01340638033002601340058a08804f01142e9805f04b2005c02d8a5f144e296c05180b30c262ebc5298609148e13540a98461024204344eb802711dd017e0228a5f144e284404080a314a61534523405d8026296a022c0010baa004c530400180021b7a01dc0af15d5000600082c705a6175412182ef033a1c0c3728044800317544fc85d50002067404082c1059215844b48aab17ba02bc062805b00d604045de83a108ba025c70b40018baa27e402e859d0c26000416985d50ac200ec2de85cf17220aa440b896915260314040403b833a0b4c139856101b63b8c03e87350075017600081a30baa250c4fc405788ba2762000c00100de0202000c1a3033a0b4c2ea8001008b09dc0578bdc8003184c2918001008a094c0ce82d30c421b9c34986e50d621f2c381823d05e205242ea856100ae2f746348055242a136406e821703fe2a844f688af118a317202bc14918d2133c02f805504e62f7490a84d901ba07c4550817b00d60722022c6210f321b8c5bf400185a6176c31085f7033a2dfc13c858b0dce1b9409386b10e0608f41778301089a00048238354805f0ce41938033005e03d40ad8bb5001e015c09c804500fd015e002843f02b62ed4655800f082e00cc05a805701be08dc2549181140e00140ad803300ba49546fe80d312f20ed202ecbdb0baa2f7202bc2370446017410c402f800a10fc2ff8237010a02ac02b83788037006c017406b909e00ba033c179005d018603d802e80bf01e4017405580d600ba026c067005d011e0098046806700cc0398080808311d40f58175105d00ce00980410066143c8bf836f230201340d285e10a6a0272020c0130081013603b90e6808302648c08041034a44e47604041813246040208d091c0200fe083803b017e06f401f4041813246040ad80770082004c1ad806104b20a648b28d3501ce0cd2020c02f0066030401780330132056c03380090082013465e8112809b00bc019809923020c340ad80770026032c033808b0012010402688c1012a) (q (ReplayFast.packedGroup 5 0xc02a80170036003412482df12de3c0a002c0070002004c5ed8101004e0cb2000c001000e004c3108045045200142918ba9001e002c2a081b30d41003e0038013001e289c1148009030a06c44bd856d0ef21db465d85e511de005c51a400b800e004c51380050a4608a431080450dc2150416680190ed61dd48938f5b0dee19d451c88ef01d613645234005800e0172000c007000a2c0c00280010006166402280090e32007c3bc876d0bca26845678037002e002c06b8aff0412246a002c19d008a462416980050f8a1f2c0de86e50dee09dc06182f2800f001c040400b80163e1a00dc00b12ed005e00588248003000456f401580022eea007c0011479002e0448002800f01bc0014005808a067416991890f1a1f142fa85828007004c001807d050e003c589400380063174003801304b2050c02d803e8007000c00980188007002c0018013002a006c002806100d238040648e9a802b004c00a9017010642cc6548430802b000c010801500220c342014015817e38da007c0110026011c16f80cb04b2050c00740118066004c033912b04dd002e00980030016004400c8017047e0074186801b1c0201842fd8601002a09ba00ec013000609240d0849b21660b7c65b801d040631f4010c0c91635007600981bb20be02ea00bc01300320b7c00b8431044a004c0018ff9202e02f40de8344802f004c00c82df0066089489584308023000400580130caa005c12c805b18ba050c003800f002200cc0658533020a023c026806100861df44608e6901c5004662e801304b2050c0038b12801f025c082400b8006003c054801311de008400b805b18ba001c008801d0015001e009800680430084001800f0152004c47782d3120a3d3c12981af129d0086001800f0152004c47782d30c4a08fc12188df1286259400e89051e9e094c01082750022065c2c540218006003c054801311de185404c894f011a259a00ec003001e02a44a189650caa016c0088099006e253c4b3893b08ba04ba008c15b04ea42da007c001002208fc001800f1286004c51e8bb7003a0b7c54880c90002094c56f82c105a61894585858b008a065c5dd803304f900760008013147a2b7c00b8bbd03962eec0518039176100460008013147a000400e801115be2ec40a98003001e068400982d305e61bfc7ad91e503f600840118033019606a42184023815a0b7c74140219b8e01f41868b1a803b0004001801b00c217ec300801d04de014c00ac0a7040a0052007c001000609240768081001e025c00a801d800202140098291098e014a00ac0cd247500460008052801f000c066800101da09240048adf1762) (ReplayFast.packedGroup 2 0x204000807300050006000801500022f6c0408005012e0004009800d1446001c48b80d11b6a052406e4007800e00040068b010012000c009840b08ba16640058acb13c62c1a006c40b08ba02040028013012e000452f88bb05a62ddc06e8e01002217c46268068800b000400a8001180200040028b088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32301 : (runProg 6 (evenMask 217) (s32301,get4 s32301 0) p32301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h103 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32301 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4319 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,Z5420,Z1112,Z1112⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5844 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2957 121),Z7179,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4590 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z5535,Z1369,Z1369⟩,⟨Z2304,Z6308,Z2304,Z2304⟩,⟨Z3318,Z7428,Z3318,Z3318⟩⟩,⟨⟨Z654,Z4974,Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5638 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z6652,Z2487,Z2487⟩,⟨Z3615,(R Z7696 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z859,Z5224,Z859,Z859⟩,⟨(R Z1868 u68 68),Z5732,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2649,Z6986,Z2649,Z2649⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z5437 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2138,(R Z6032 u74 74),Z2138,Z2138⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7241,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4639 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5569 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2347,Z6400,Z2347,Z2347⟩,⟨Z3385,Z7483,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),(R Z4992 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1735 u2 2) u36 36),(R (R (R Z5660 u36 36) u56 56) u120 120),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨Z2507,(R Z6887 u74 74),Z2507,Z2507⟩,⟨Z3665,(R Z7764 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z958,(R (R (R Z5244 u56 56) u96 96) u120 120),Z958,Z958⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u20 Z2681 20),Z7035,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5474 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z6132 u28 28) u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3114,Z7284,Z3114,Z3114⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u62 Z1504 62),(R (R Z5596 u36 36) u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z7566,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5680 u36 36),Z1757,Z1757⟩,⟨Z2582,Z6905,Z2582,Z2582⟩,⟨Z3715,Z7843,Z3715,Z3715⟩⟩,⟨⟨Z1023,Z5266,Z1023,Z1023⟩,⟨Z1956,(R (R Z5786 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u62 Z2780 62),(R (R Z7072 u28 28) u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3881⟩⟩,⟨⟨⟨Z291,(R (R (R Z4503 u36 36) u56 56) u120 120),Z291,Z291⟩,⟨(R u121 Z1276 121),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2249 12),Z6232,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3195 126),Z7339,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z626,Z4935,Z626,Z626⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5615 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z6560 u28 28),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3572,Z7602,Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5039 u56 56) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1814 u103 103),Z5710,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2613,Z6937,Z2613,Z2613⟩,Z3759⟩,⟨⟨Z1077,Z5287,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R Z7134 u28 28) u74 74),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,Z5424,Z1121,Z1121⟩,⟨Z2083,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7192 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4596 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,Z5543,Z1374,Z1374⟩,⟨(R Z2318 u61 61),Z6328,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,Z7442,Z3326,Z3326⟩⟩,⟨⟨Z667,(R (R Z4979 u36 36) u96 96),Z667,Z667⟩,⟨(R u65 Z1689 65),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6672,Z2493,Z2493⟩,⟨Z3619,Z7714,Z3619,Z3619⟩⟩,⟨⟨Z897,(R Z5231 u117 117),Z897,Z897⟩,⟨Z1876,(R Z5739 u117 117),Z1876,Z1876⟩,⟨Z2658,Z7003,Z2658,Z2658⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5443 u36 36),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R Z7248 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4660 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R (R Z5578 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2356 62),Z6416,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z7497,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4996 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5665 u36 36),Z1741,Z1741⟩,⟨(R u57 Z2516 57),(R (R Z6891 u28 28) u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3675,Z7778,Z3675,Z3675⟩⟩,⟨⟨(R Z967 u84 84),(R Z5250 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,(R Z5764 u117 117),Z1927,Z1927⟩,⟨Z2706,(R Z7040 u74 74),Z2706,Z2706⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4456 u96 96) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5479 u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2196,Z6172,Z2196,Z2196⟩,⟨(R Z3118 u122 122),Z7291,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z4724 u56 56) u120 120),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u62 Z1516 62),(R Z5601 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2391 126),(R Z6496 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z758,(R Z5022 u107 107),Z758,Z758⟩,⟨Z1761,(R Z5687 u36 36),Z1761,Z1761⟩,⟨Z2590,Z6912,Z2590,Z2590⟩,Z3722⟩,⟨⟨Z1046,Z5271,Z1046,Z1046⟩,⟨Z1962,(R (R Z5792 u107 107) u117 117),Z1962,Z1962⟩,⟨(R u62 Z2792 62),(R Z7080 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3885⟩⟩,⟨⟨⟨Z295,Z4523,Z295,Z295⟩,⟨(R u90 Z1316 90),(R Z5511 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u12 Z2258 12),Z6248,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3202 126),Z7367,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,Z4955,Z632,Z632⟩,⟨Z1608,(R (R (R Z5621 u96 96) u107 107) u117 117),Z1608,Z1608⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6576,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3579,Z7628,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z5715,Z1845,Z1845⟩,⟨Z2632,Z6965,Z2632,Z2632⟩,Z3764⟩,⟨⟨Z1082,Z5292,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),(R Z7142 u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4342,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R (R Z5428 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2105,(R (R Z5866 u56 56) u120 120),Z2105,Z2105⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7200,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,(R (R Z5548 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2332,Z6348,Z2332,Z2332⟩,⟨Z3337,(R Z7448 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z680,(R Z4983 u96 96),Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R (R Z5650 u56 56) u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2499,Z6700,Z2499,Z2499⟩,⟨Z3635,Z7730,Z3635,Z3635⟩⟩,⟨⟨Z909,(R Z5236 u96 96),Z909,Z909⟩,⟨Z1894,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨Z2662,Z7019,Z2662,Z2662⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4422 u36 36) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z5457,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,Z6092,Z2160,Z2160⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4682 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1471 u61 61),(R (R Z5587 u36 36) u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2364 62),Z6440,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z5003 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R (R Z5669 u36 36) u56 56) u120 120),Z1749,Z1749⟩,⟨(R u121 Z2542 121),(R Z6895 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7787,Z3691,Z3691⟩⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z5256 u36 36),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1937,(R (R Z5771 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7049 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨Z267,(R Z4463 u96 96),Z267,Z267⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨Z2210,Z6188,Z2210,Z2210⟩,⟨(R Z3123 u122 122),Z7320,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4926,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u63 Z1557 63),(R Z5606 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2402,Z6509,Z2402,Z2402⟩,⟨Z3522,Z7585,Z3522,Z3522⟩⟩,⟨⟨Z774,(R Z5027 u107 107),Z774,Z774⟩,⟨Z1765,(R (R (R Z5695 u36 36) u56 56) u120 120),Z1765,Z1765⟩,⟨Z2599,Z6920,Z2599,Z2599⟩,Z3738⟩,⟨⟨Z1054,(R Z5277 u107 107),Z1054,Z1054⟩,⟨Z1971,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1971,Z1971⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7105 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4067⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z4548,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5515 u96 96),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2282,Z6268,Z2282,Z2282⟩,⟨(R u63 Z3229 63),Z7402,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z644,Z4964,Z644,Z644⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5626 u96 96),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2461,Z6596,Z2461,Z2461⟩,⟨Z3594,(R Z7650 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),Z5211,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,(R (R Z5721 u107 107) u117 117),Z1850,Z1850⟩,⟨Z2640,(R Z6972 u28 28),Z2640,Z2640⟩,Z3780⟩,⟨⟨Z1100,(R Z5299 u117 117),Z1100,Z1100⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R Z7147 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4372 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1135 7),(R Z5433 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5910,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7224,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5561,Z1390,Z1390⟩,⟨Z2342,(R Z6364 u28 28),Z2342,Z2342⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4987 u96 96) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5656 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,Z6712,Z2503,Z2503⟩,⟨Z3647,(R Z7746 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z919 20),(R Z5240 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1919 u103 103),(R Z5754 u107 107),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2666,Z7025,Z2666,Z2666⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4431 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z5466,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z6112 u74 74),Z2164,Z2164⟩,⟨(R (R Z3097 u28 28) u64 64),Z7264,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4699 u56 56) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1495 u94 94),(R (R Z5591 u36 36) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2370,(R Z6456 u28 28),Z2370,Z2370⟩,⟨Z3451,Z7535,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R Z5008 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,(R (R Z5674 u36 36) u107 107),Z1753,Z1753⟩,⟨Z2560,(R Z6899 u74 74),Z2560,Z2560⟩,⟨Z3708,Z7792,Z3708,Z3708⟩⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z5261,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1950,Z5777,Z1950,Z1950⟩,⟨(R Z2744 u61 61),(R Z7059 u74 74),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨Z287,(R (R Z4480 u36 36) u107 107),Z287,Z287⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5495 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2243,Z6208,Z2243,Z2243⟩,⟨(R u62 Z3191 62),Z7329,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z620,Z4930,Z620,Z620⟩,⟨Z1590,(R Z5611 u96 96),Z1590,Z1590⟩,⟨(R u63 Z2413 63),Z6528,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3530,(R Z7593 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5034,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5703 u36 36) u117 117),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R Z2608 u122 122),Z6926,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3752⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1975,(R Z5805 u107 107),Z1975,Z1975⟩,⟨(R u63 Z2840 63),(R Z7124 u74 74),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5519 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6292,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7413 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z650,Z4969,Z650,Z650⟩,⟨(R u1 Z1663 1),(R Z5632 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z6628,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3610,(R Z7689 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R Z5218 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,Z5726,Z1858,Z1858⟩,⟨Z2645,Z6978,Z2645,Z2645⟩,Z3786⟩,⟨⟨Z1105,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨Z2067,(R Z5833 u117 117),Z2067,Z2067⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7171 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4320 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z5421,Z1114,Z1114⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2958 121),Z7185,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4592 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R Z5538 u117 117),Z1370,Z1370⟩,⟨Z2310,(R Z6312 u28 28),Z2310,Z2310⟩,⟨Z3319,Z7435,Z3319,Z3319⟩⟩,⟨⟨Z656,(R Z4975 u117 117),Z656,Z656⟩,⟨(R u1 Z1675 1),(R (R (R Z5640 u56 56) u96 96) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,Z6656,Z2489,Z2489⟩,⟨Z3616,Z7701,Z3616,Z3616⟩⟩,⟨⟨Z864,Z5225,Z864,Z864⟩,⟨(R Z1869 u68 68),(R Z5734 u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2652,Z6990,Z2652,Z2652⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4391,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),(R Z5438 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,Z6048,Z2141,Z2141⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7244,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4640 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3386,Z7484,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4993 u36 36) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1736 u2 2) u36 36),(R Z5661 u36 36),(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨(R u57 Z2509 57),(R Z6888 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,(R Z7768 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z961,(R Z5245 u96 96),Z961,Z961⟩,⟨Z1924,(R Z5759 u107 107),Z1924,Z1924⟩,⟨Z2694,(R Z7037 u74 74),Z2694,Z2694⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5475 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6136 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3115,Z7287,Z3115,Z3115⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4716 u117 117),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u62 Z1509 62),(R Z5598 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),Z6476,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7569,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R (R Z5683 u36 36) u117 117),Z1758,Z1758⟩,⟨Z2584,Z6909,Z2584,Z2584⟩,⟨Z3716,Z7850,Z3716,Z3716⟩⟩,⟨⟨Z1032,(R Z5268 u107 107),Z1032,Z1032⟩,⟨Z1957,(R Z5789 u107 107),Z1957,Z1957⟩,⟨(R u62 Z2781 62),(R Z7073 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3882⟩⟩,⟨⟨⟨Z292,(R (R (R Z4504 u36 36) u56 56) u120 120),Z292,Z292⟩,⟨(R u121 Z1277 121),(R (R Z5506 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),Z6236,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3197 126),Z7342,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z628,Z4952,Z628,Z628⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5617 u96 96) u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6564 u28 28),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3574,Z7603,Z3574,Z3574⟩⟩,⟨⟨Z811,Z5040,Z811,Z811⟩,⟨(R Z1815 u107 107),Z5711,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2619,Z6940,Z2619,Z2619⟩,Z3760⟩,⟨⟨Z1078,(R Z5288 u117 117),Z1078,Z1078⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R Z7135 u28 28) u74 74),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4334 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u94 94),Z5425,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5858 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7193,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4599 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z5544,Z1375,Z1375⟩,⟨(R Z2319 u61 61),Z6332,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3327,(R Z7444 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z675,(R Z4980 u96 96),Z675,Z675⟩,⟨(R u65 Z1692 65),(R Z5645 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6680,Z2495,Z2495⟩,⟨Z3620,Z7715,Z3620,Z3620⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5232 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R (R Z5740 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2659,Z7010,Z2659,Z2659⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4411 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z5448 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,Z6068,Z2154,Z2154⟩,⟨(R u121 Z3046 121),(R Z7253 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R Z4662 u56 56) u120 120),Z493,Z493⟩,⟨Z1464,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1464,Z1464⟩,⟨(R u62 Z2358 62),Z6424,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z7499,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4998 u36 36) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5666 u36 36),Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z6892 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3679,Z7779,Z3679,Z3679⟩⟩,⟨⟨(R Z968 u84 84),(R Z5251 u36 36),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R (R Z5765 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7042 u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4458 u56 56) u96 96) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5481,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2198,Z6176,Z2198,Z2198⟩,⟨(R Z3119 u122 122),Z7294,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z559 12),Z4923,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 Z1520 62),(R Z5603 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),Z6497,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3510,Z7579,Z3510,Z3510⟩⟩,⟨⟨(R u12 Z765 12),(R Z5023 u107 107),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1762,(R (R Z5689 u36 36) u117 117),Z1762,Z1762⟩,⟨Z2593,Z6916,Z2593,Z2593⟩,Z3733⟩,⟨⟨Z1047,Z5272,Z1047,Z1047⟩,⟨Z1963,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z7096 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3886⟩⟩,⟨⟨⟨Z296,(R Z4540 u117 117),Z296,Z296⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5512 u96 96) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u12 Z2261 12),Z6252,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3207 126),Z7384,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,Z4959,Z635,Z635⟩,⟨Z1609,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),Z1609,Z1609⟩,⟨Z2454,Z6580,Z2454,Z2454⟩,⟨Z3589,Z7630,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5054 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1846,(R Z5717 u107 107),Z1846,Z1846⟩,⟨Z2634,Z6967,Z2634,Z2634⟩,Z3775⟩,⟨⟨Z1088,(R Z5294 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2937 57),(R Z7143 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4358 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),Z5429,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7216,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R (R (R Z4611 u56 56) u107 107) u120 120),Z387,Z387⟩,⟨Z1384,(R Z5552 u107 107),Z1384,Z1384⟩,⟨Z2334,Z6352,Z2334,Z2334⟩,⟨Z3339,(R Z7449 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z693,(R Z4984 u96 96),Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5653 u36 36),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,Z6704,Z2500,Z2500⟩,⟨Z3642,Z7732,Z3642,Z3642⟩⟩,⟨⟨(R u90 Z910 90),(R Z5237 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1895,(R Z5748 u117 117),Z1895,Z1895⟩,⟨Z2663,Z7021,Z2663,Z2663⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4423 u36 36) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z5458,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z6100,Z2161,Z2161⟩,⟨(R Z3092 u64 64),Z7261,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4683 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1484,(R (R Z5588 u36 36) u96 96),Z1484,Z1484⟩,⟨(R u62 Z2365 62),Z6444,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,Z7520,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z5004,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z5670 u36 36),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R Z6896 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7788,Z3696,Z3696⟩⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z5258,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1942,Z5772,Z1942,Z1942⟩,⟨Z2735,(R Z7051 u74 74),Z2735,Z2735⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z4471 u36 36),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R u57 Z1248 57),(R (R Z5491 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7323,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R u63 Z1560 63),(R (R Z5608 u96 96) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2404 63),Z6512,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3524,Z7586,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z777 12),Z5030,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1779,(R (R (R Z5699 u36 36) u56 56) u120 120),Z1779,Z1779⟩,⟨Z2602,Z6921,Z2602,Z2602⟩,Z3739⟩,⟨⟨Z1060,(R Z5278 u107 107),Z1060,Z1060⟩,⟨Z1972,(R Z5800 u107 107),Z1972,Z1972⟩,⟨Z2825,(R Z7112 u74 74),Z2825,Z2825⟩,Z4068⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4554 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5516 u96 96),Z1341,Z1341⟩,⟨Z2285,Z6272,Z2285,Z2285⟩,⟨(R u63 Z3231 63),Z7408,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z646,(R Z4966 u96 96),Z646,Z646⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5628 u96 96) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6597,Z2463,Z2463⟩,⟨Z3595,Z7674,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),Z5214,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1852,Z1852⟩,⟨Z2642,Z6973,Z2642,Z2642⟩,Z3782⟩,⟨⟨Z1101,(R (R Z5300 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5828 u117 117),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u57 Z2945 57),(R Z7158 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5434 u96 96) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5918,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7225,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4627,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1391,(R Z5562 u117 117),Z1391,Z1391⟩,⟨Z2344,Z6368,Z2344,Z2344⟩,⟨Z3378,Z7457,Z3378,Z3378⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z4988 u56 56) u96 96) u120 120),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1712,(R Z5657 u36 36),Z1712,Z1712⟩,⟨Z2504,(R Z6884 u74 74),Z2504,Z2504⟩,⟨Z3649,(R Z7757 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z921 20),(R Z5241 u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5755 u107 107),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2668,Z7026,Z2668,Z2668⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4434 u96 96) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R Z6120 u74 74),Z2167,Z2167⟩,⟨Z3104,Z7266,Z3104,Z3104⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4700 u56 56) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1496 u94 94),(R (R Z5592 u36 36) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2377 126),Z6460,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7536,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5009 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,(R (R Z5675 u36 36) u107 107),Z1754,Z1754⟩,⟨Z2566,(R Z6900 u74 74),Z2566,Z2566⟩,⟨Z3710,Z7793,Z3710,Z3710⟩⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z5262,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1951,(R (R Z5780 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2745 u61 61),(R Z7062 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨Z288,(R Z4486 u36 36),Z288,Z288⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5496 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨(R u62 Z3192 62),Z7335,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨Z1591,(R Z5612 u96 96),Z1591,Z1591⟩,⟨(R u63 Z2415 63),Z6532,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3531,(R Z7595 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5036,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1791 u3 3),(R (R (R Z5705 u36 36) u56 56) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2610 u122 122),Z6929,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3754⟩,⟨⟨(R Z1074 u117 117),(R Z5283 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1976,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1976,Z1976⟩,⟨(R u63 Z2842 63),(R Z7126 u74 74),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4578 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R Z5524 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6296,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7414,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z651,(R Z4970 u107 107),Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z5633 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2478 u64 64),Z6632,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3611,(R Z7691 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5219 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1861,(R Z5728 u117 117),Z1861,Z1861⟩,⟨Z2646,Z6979,Z2646,Z2646⟩,Z3787⟩,⟨⟨Z1106,(R Z5308 u117 117),Z1106,Z1106⟩,⟨Z2069,(R (R Z5835 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u121 Z2954 121),Z7173,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1115,(R Z5422 u107 107),Z1115,Z1115⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5850 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2959 121),Z7189,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4594 u107 107),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1372,(R (R Z5539 u56 56) u120 120),Z1372,Z1372⟩,⟨Z2313,Z6316,Z2313,Z2313⟩,⟨Z3320,Z7437,Z3320,Z3320⟩⟩,⟨⟨Z657,(R (R Z4976 u56 56) u120 120),Z657,Z657⟩,⟨(R u1 Z1677 1),(R Z5641 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2490,Z6661,Z2490,Z2490⟩,⟨Z3617,Z7703,Z3617,Z3617⟩⟩,⟨⟨(R u20 Z877 20),(R Z5226 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1870 u68 68),(R (R Z5735 u56 56) u120 120),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2655,(R Z6999 u28 28),Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4392,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R (R Z5439 u96 96) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7245,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,(R (R Z5574 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u62 Z2351 62),Z6408,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z7486,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R Z4994 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R (R Z5663 u36 36) u107 107),Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z6889 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,Z7773,Z3670,Z3670⟩⟩,⟨⟨(R Z964 u84 84),(R Z5247 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,Z5761,Z1925,Z1925⟩,⟨Z2695,(R Z7038 u74 74),Z2695,Z2695⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5477 u107 107) u117 117),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6148 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3116,Z7288,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4722 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1510 62),(R (R Z5599 u96 96) u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2388 126),Z6484,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z7572,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),(R Z5017 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,(R (R (R Z5684 u36 36) u56 56) u120 120),Z1759,Z1759⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,Z3718⟩,⟨⟨Z1041,Z5269,Z1041,Z1041⟩,⟨Z1960,(R Z5790 u107 107),Z1960,Z1960⟩,⟨(R u62 Z2789 62),(R Z7076 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3883⟩⟩,⟨⟨⟨Z293,(R Z4519 u107 107),Z293,Z293⟩,⟨(R u121 Z1279 121),(R (R Z5509 u36 36) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6240,Z2254,Z2254⟩,⟨(R u126 Z3198 126),(R Z7354 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z629,(R Z4953 u96 96),Z629,Z629⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5618 u96 96) u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6568 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3575,Z7604,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5044 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5713 u117 117),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2620,Z6953,Z2620,Z2620⟩,Z3762⟩,⟨⟨Z1079,(R (R Z5289 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5819 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7137 u74 74),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4339,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z1124 u94 94),Z5426,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4604 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,Z5546,Z1376,Z1376⟩,⟨(R Z2320 u61 61),Z6337,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3328,(R Z7445 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z676,(R Z4981 u96 96),Z676,Z676⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,Z6688,Z2497,Z2497⟩,⟨Z3632,Z7727,Z3632,Z3632⟩⟩,⟨⟨(R u90 Z907 90),Z5233,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1888,Z5741,Z1888,Z1888⟩,⟨Z2660,Z7016,Z2660,Z2660⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4412 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5451 u36 36) u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z6076,Z2157,Z2157⟩,⟨(R u121 Z3048 121),(R Z7254 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4663 u56 56) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1469 u61 61),(R Z5582 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2360 62),Z6428,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z7500,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4999 u36 36) u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5667 u36 36),Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z6893 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z7780,Z3689,Z3689⟩⟩,⟨⟨Z969,(R (R Z5254 u36 36) u117 117),Z969,Z969⟩,⟨Z1929,Z5766,Z1929,Z1929⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7043 u28 28) u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5482,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2200,Z6180,Z2200,Z2200⟩,⟨(R Z3120 u122 122),Z7295,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4924 u96 96),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1553,(R (R Z5604 u96 96) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6500,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3512,Z7581,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5025 u107 107) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1763,(R (R (R Z5690 u36 36) u56 56) u120 120),Z1763,Z1763⟩,⟨Z2596,Z6918,Z2596,Z2596⟩,Z3735⟩,⟨⟨Z1049,(R Z5273 u117 117),Z1049,Z1049⟩,⟨Z1966,(R Z5794 u107 107),Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R (R Z7097 u28 28) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4063⟩⟩,⟨⟨⟨Z297,(R (R Z4542 u56 56) u120 120),Z297,Z297⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5513 u96 96),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2279,(R Z6256 u28 28),Z2279,Z2279⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7393,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z637,Z4960,Z637,Z637⟩,⟨Z1614,(R (R Z5623 u96 96) u107 107),Z1614,Z1614⟩,⟨Z2458,Z6584,Z2458,Z2458⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),Z5208,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1847,(R Z5718 u107 107),Z1847,Z1847⟩,⟨Z2635,Z6968,Z2635,Z2635⟩,Z3776⟩,⟨⟨Z1098,(R (R Z5295 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u7 Z1996 7),(R Z5824 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z7144 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4207 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4359 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z5431 u36 36) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5878,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5557 u107 107),Z1387,Z1387⟩,⟨Z2336,Z6356,Z2336,Z2336⟩,⟨Z3341,(R Z7451 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4985 u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5654 u36 36) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2501,Z6705,Z2501,Z2501⟩,⟨Z3644,(R Z7742 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5238 u96 96) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R (R Z5750 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2664,Z7023,Z2664,Z2664⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4428 u96 96),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u71 Z1169 71),(R (R Z5461 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,(R Z6104 u74 74),Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),Z7262,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4684 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1485,(R (R (R Z5589 u36 36) u96 96) u107 107),Z1485,Z1485⟩,⟨(R u62 Z2367 62),Z6448,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,Z7521,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),Z5005,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R (R Z5672 u36 36) u107 107),Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R Z6897 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3706,Z7790,Z3706,Z3706⟩⟩,⟨⟨(R u20 Z977 20),(R Z5259 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1945,(R Z5775 u117 117),Z1945,Z1945⟩,⟨(R Z2740 u61 61),(R Z7055 u74 74),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z4475 u36 36),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨(R u57 Z1254 57),Z5492,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R Z6196 u28 28),Z2213,Z2213⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7325,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z606,(R Z4928 u107 107),Z606,Z606⟩,⟨(R u63 Z1566 63),(R Z5609 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),Z6516,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3525,Z7587,Z3525,Z3525⟩⟩,⟨⟨Z788,(R Z5032 u117 117),Z788,Z788⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5700 u36 36),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2605,(R Z6922 u28 28),Z2605,Z2605⟩,Z3741⟩,⟨⟨Z1070,(R Z5279 u107 107),Z1070,Z1070⟩,⟨Z1973,(R (R Z5803 u107 107) u117 117),Z1973,Z1973⟩,⟨(R u63 Z2836 63),(R (R Z7118 u28 28) u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4556 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5517 u96 96) u117 117),Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u107 107),Z6276,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7409,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z4967 u36 36),Z647,Z647⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5629 u56 56) u96 96) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2472,Z6600,Z2472,Z2472⟩,⟨Z3596,Z7683,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),Z5215,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1855,(R Z5723 u107 107),Z1855,Z1855⟩,⟨Z2643,Z6975,Z2643,Z2643⟩,Z3783⟩,⟨⟨Z1102,Z5301,Z1102,Z1102⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z5829 u56 56) u120 120),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2946 57),(R Z7167 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4387 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R Z5435 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),Z5942,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),(R Z7238 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4635 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5563 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2345,Z6380,Z2345,Z2345⟩,⟨Z3382,Z7458,Z3382,Z3382⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4989 u96 96),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1720,(R Z5658 u36 36),Z1720,Z1720⟩,⟨Z2505,(R Z6885 u74 74),Z2505,Z2505⟩,⟨Z3651,(R Z7760 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z926 20),(R Z5242 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5756 u107 107),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u20 Z2670 20),Z7032,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R (R Z4435 u96 96) u107 107),Z194,Z194⟩,⟨(R u71 Z1175 71),(R (R Z5470 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u122 122),(R Z6124 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3106,Z7267,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1497 u94 94),(R (R (R Z5594 u36 36) u96 96) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2380 126),Z6464,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7537,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z5010,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R (R (R Z5676 u36 36) u107 107) u117 117),Z1755,Z1755⟩,⟨Z2576,Z6901,Z2576,Z2576⟩,⟨Z3712,Z7794,Z3712,Z3712⟩⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R Z5264 u117 117),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1953,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1953,Z1953⟩,⟨Z2772,(R Z7070 u74 74),Z2772,Z2772⟩,Z3879⟩⟩,⟨⟨⟨Z289,(R Z4491 u36 36),Z289,Z289⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5497,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u12 Z2246 12),Z6216,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3193 62),Z7336,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z623,Z4932,Z623,Z623⟩,⟨(R Z1600 u96 96),(R (R Z5613 u96 96) u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2423,(R Z6536 u28 28),Z2423,Z2423⟩,⟨Z3534,Z7598,Z3534,Z3534⟩⟩,⟨⟨(R Z808 u96 96),Z5037,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1794,(R Z5708 u107 107),Z1794,Z1794⟩,⟨(R Z2611 u122 122),Z6931,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩,⟨⟨(R Z1075 u117 117),Z5285,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),(R (R Z7128 u28 28) u74 74),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4579 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5529 u36 36) u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z7420,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,Z4971,Z652,Z652⟩,⟨(R u1 Z1668 1),(R (R Z5634 u96 96) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2480 u64 64),Z6636,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3613,(R Z7693 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),Z5220,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u68 68),(R (R Z5729 u56 56) u120 120),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2647,Z6981,Z2647,Z2647⟩,Z3789⟩,⟨⟨Z1108,(R (R Z5310 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2071,(R (R Z5840 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7175,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4330,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,Z5423,Z1118,Z1118⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5854 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2960 121),Z7191,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4595 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,Z5540,Z1373,Z1373⟩,⟨(R Z2316 u61 61),Z6324,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3322,Z7441,Z3322,Z3322⟩⟩,⟨⟨Z663,Z4977,Z663,Z663⟩,⟨(R u1 Z1678 1),(R (R Z5643 u96 96) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2491,Z6664,Z2491,Z2491⟩,⟨Z3618,Z7704,Z3618,Z3618⟩⟩,⟨⟨(R u90 Z895 90),Z5229,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨Z2657,Z7002,Z2657,Z2657⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4402,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5440 u56 56) u96 96) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,Z6056,Z2147,Z2147⟩,⟨(R u57 Z3033 57),Z7246,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4656,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1455,(R Z5577 u117 117),Z1455,Z1455⟩,⟨(R u62 Z2354 62),(R Z6412 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R Z4995 u36 36),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5664 u36 36),Z1740,Z1740⟩,⟨(R u57 Z2515 57),(R Z6890 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3671,Z7775,Z3671,Z3671⟩⟩,⟨⟨(R Z966 u84 84),(R Z5248 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1926,Z5762,Z1926,Z1926⟩,⟨Z2700,(R Z7039 u74 74),Z2700,Z2700⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4455 u96 96) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5478 u56 56) u107 107) u120 120),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2194,(R Z6168 u74 74),Z2194,Z2194⟩,⟨Z3117,Z7290,Z3117,Z3117⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z4723 u56 56) u120 120),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u62 Z1515 62),(R Z5600 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),Z6492,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z7575,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5018 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R Z5685 u36 36),Z1760,Z1760⟩,⟨Z2586,Z6911,Z2586,Z2586⟩,Z3719⟩,⟨⟨Z1044,Z5270,Z1044,Z1044⟩,⟨Z1961,(R Z5791 u107 107),Z1961,Z1961⟩,⟨(R u62 Z2790 62),(R Z7078 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3884⟩⟩,⟨⟨⟨Z294,Z4522,Z294,Z294⟩,⟨(R u121 Z1280 121),(R Z5510 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2255 12),Z6244,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3201 126),Z7363,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,(R Z4954 u36 36),Z631,Z631⟩,⟨(R Z1605 u127 127),(R (R Z5619 u96 96) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6572,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3577,Z7627,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5048 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5714 u56 56) u120 120),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2623,Z6960,Z2623,Z2623⟩,Z3763⟩,⟨⟨Z1080,Z5290,Z1080,Z1080⟩,⟨(R u7 Z1992 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),(R Z7141 u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),(R Z5427 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7199,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4607 u107 107) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,(R Z5547 u117 117),Z1377,Z1377⟩,⟨(R Z2321 u61 61),Z6340,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,(R Z7446 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z677,(R (R Z4982 u96 96) u107 107),Z677,Z677⟩,⟨(R u65 Z1695 65),(R (R Z5648 u96 96) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z6696,Z2498,Z2498⟩,⟨Z3633,Z7728,Z3633,Z3633⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5235 u36 36) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1893,(R (R Z5744 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2661,Z7018,Z2661,Z2661⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4414,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z5456,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨(R u121 Z3059 121),(R Z7255 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4664 u56 56) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1470 u61 61),(R (R Z5584 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2362 62),Z6432,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,Z7513,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),Z5002,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5668 u36 36) u117 117),Z1746,Z1746⟩,⟨(R u121 Z2541 121),(R Z6894 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7781,Z3690,Z3690⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5255 u36 36) u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1931,Z5769,Z1931,Z1931⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7044 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨Z247,(R (R (R Z4460 u56 56) u96 96) u120 120),Z247,Z247⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5485 u56 56) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2207,Z6184,Z2207,Z2207⟩,⟨(R Z3121 u122 122),Z7298,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4925 u36 36),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1554,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1554,Z1554⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3519,Z7584,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1764,(R (R Z5694 u36 36) u117 117),Z1764,Z1764⟩,⟨Z2598,Z6919,Z2598,Z2598⟩,Z3737⟩,⟨⟨Z1051,(R (R Z5274 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1969,(R Z5796 u107 107),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z7103 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4064⟩⟩,⟨⟨⟨Z298,(R (R Z4543 u56 56) u120 120),Z298,Z298⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5514 u96 96),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2280,Z6260,Z2280,Z2280⟩,⟨(R u63 Z3228 63),Z7398,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z641,(R (R Z4963 u56 56) u120 120),Z641,Z641⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5625 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2459,Z6592,Z2459,Z2459⟩,⟨Z3593,(R Z7633 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5209 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R Z5719 u107 107),Z1849,Z1849⟩,⟨Z2637,Z6969,Z2637,Z2637⟩,Z3778⟩,⟨⟨Z1099,Z5296,Z1099,Z1099⟩,⟨(R u7 Z1997 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7146 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5432 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5886,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7223,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4623,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z5559,Z1389,Z1389⟩,⟨Z2339,Z6360,Z2339,Z2339⟩,⟨Z3372,Z7453,Z3372,Z3372⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4986 u96 96),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5655 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2502,Z6708,Z2502,Z2502⟩,⟨Z3645,(R Z7745 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5239 u96 96),Z917,Z917⟩,⟨Z1902,(R Z5753 u107 107),Z1902,Z1902⟩,⟨Z2665,Z7024,Z2665,Z2665⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4430 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),Z5465,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2163,(R Z6108 u74 74),Z2163,Z2163⟩,⟨(R (R Z3094 u28 28) u64 64),Z7263,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4698 u56 56) u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1487,(R (R Z5590 u36 36) u96 96),Z1487,Z1487⟩,⟨(R u62 Z2368 62),Z6452,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z5006,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R (R Z5673 u36 36) u107 107),Z1752,Z1752⟩,⟨(R Z2556 u117 117),(R Z6898 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3707,Z7791,Z3707,Z3707⟩⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z5260,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1949,(R (R Z5776 u56 56) u120 120),Z1949,Z1949⟩,⟨(R Z2741 u61 61),(R Z7056 u74 74),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z4478 u36 36) u107 107),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5494,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,⟨(R u62 Z3189 62),Z7326,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨Z1574,(R Z5610 u96 96),Z1574,Z1574⟩,⟨Z2408,Z6524,Z2408,Z2408⟩,⟨Z3528,(R Z7588 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z799,(R (R Z5033 u56 56) u120 120),Z799,Z799⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R Z2607 u122 122),Z6923,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3742⟩,⟨⟨(R Z1072 u117 117),(R (R Z5281 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1974,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1974,Z1974⟩,⟨(R u63 Z2839 63),(R Z7119 u74 74),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4558,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5518 u56 56) u96 96) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6284,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7412,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z649,Z4968,Z649,Z649⟩,⟨Z1659,(R Z5630 u96 96),Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z6620,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,(R Z7688 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),Z5216,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,Z5725,Z1856,Z1856⟩,⟨Z2644,Z6976,Z2644,Z2644⟩,Z3784⟩,⟨⟨Z1103,(R (R Z5304 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2947 57),(R Z7168 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4242 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4388 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5436 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z6029 u74 74),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7239,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4636 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),Z5566,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2346,Z6392,Z2346,Z2346⟩,⟨Z3384,Z7459,Z3384,Z3384⟩⟩,⟨⟨Z705,(R Z4991 u36 36),Z705,Z705⟩,⟨Z1729,(R (R Z5659 u36 36) u117 117),Z1729,Z1729⟩,⟨Z2506,(R Z6886 u74 74),Z2506,Z2506⟩,⟨Z3663,(R Z7761 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5243 u96 96) u117 117),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1922 u117 117),(R (R Z5757 u107 107) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u20 Z2675 20),Z7033,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4439 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5473 u107 107),Z1182,Z1182⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6128 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3107,Z7278,Z3107,Z3107⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R Z1498 u94 94),(R (R (R (R Z5595 u36 36) u56 56) u96 96) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2382 126),Z6468,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3455,Z7538,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),Z5013,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R (R (R (R Z5677 u36 36) u56 56) u107 107) u120 120),Z1756,Z1756⟩,⟨Z2581,Z6904,Z2581,Z2581⟩,⟨Z3713,Z7796,Z3713,Z3713⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5265 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1954,(R Z5784 u117 117),Z1954,Z1954⟩,⟨(R u62 Z2777 62),(R Z7071 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3880⟩⟩,⟨⟨⟨Z290,(R (R (R Z4502 u36 36) u56 56) u120 120),Z290,Z290⟩,⟨(R u121 Z1274 121),(R (R Z5500 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7337,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4934 u56 56) u120 120),Z625,Z625⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z5614 u56 56) u96 96) u120 120),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2431,(R Z6552 u28 28),Z2431,Z2431⟩,⟨Z3550,Z7601,Z3550,Z3550⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5038 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5709,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2612 u122 122),Z6934,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3758⟩,⟨⟨Z1076,Z5286,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z7133 u28 28) u74 74),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4584,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,Z5534,Z1368,Z1368⟩,⟨Z2302,Z6304,Z2302,Z2302⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7421,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z653,Z4972,Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R (R Z5635 u56 56) u96 96) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6644,Z2485,Z2485⟩,⟨Z3614,(R Z7695 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R Z5222 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u68 68),Z5730,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,(R Z6982 u28 28),Z2648,Z2648⟩,Z3801⟩,⟨⟨Z1109,(R Z5419 u36 36),Z1109,Z1109⟩,⟨Z2074,Z5841,Z2074,Z2074⟩,⟨(R u121 Z2956 121),Z7176,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4318 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32301 ok32301)
