import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38389 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 127558248431710) (lf 155653)) (node (lf 15369347237) (lf 918828887755554860) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 1130512368456482842) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 7305766414088694906892) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 94563771711499) (lf 8191327257303536304202) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8486529194683838267446) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 122058139672670) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 6272586621870053474326) (lf 811059) (lf 811059))) (node (node (lf 1286293) (lf 119855827861590) (lf 1286293) (lf 1286293)) (node (lf 499757) (lf 112157300277324) (lf 499757) (lf 499757)) (node (lf 12765570287405265141786) (lf 999881586956746760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986733119) (lf 936849887898239002) (lf 7986733119) (lf 7986733119))) (node (node (lf 121506840682645) (lf 837755298369716252) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 137999715434504) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 909834881834975240) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 7969885242734605287460) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3187075) (lf 972886383511928902) (lf 1335435)) (node (lf 1035927981531652230) (lf 981879283881033772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1130517866417356832) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 981884783653765174) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 9150503897146556252218) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832836819) (lf 1130517868967493702) (lf 14832836819) (lf 14832836819)) (node (lf 974951) (lf 101166882144278) (lf 974951) (lf 974951))) (node (node (lf 5972959255) (lf 1035947767908483083) (lf 5972959255) (lf 5972959255)) (node (lf 105015575691422) (lf 1008926169741606998) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241755165) (lf 891800691847462920) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 7453250305681208459296) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 8265060165114212745244) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 138004682096648) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181492323) (lf 999917870841004040) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 909828290939273254) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 109960223064075) (lf 7969876249829001691198) (lf 11074117765)) (node (lf 783720904639398026) (lf 8412553067204515938358) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 1130512369261789222) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 7674584206371291693076) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 1035930175722176523) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 1035930175990972474) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 720652908340805640) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956299993) (lf 8191210135125922136086) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 87421711769747) (lf 1117018060974129252) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 891803990382395400) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 7674701306558673305632) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 8412724189696705167388) (lf 270365) (lf 270365)) (node (lf 128107132035271) (lf 1130488178797658132) (lf 128107132035271) (lf 128107132035271)) (node (lf 125909316706469) (lf 6272586616372495335436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 972874287944499242) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899086345) (lf 1008892084880637963) (lf 1044943978355015748) (lf 4899086345)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 138001461411902) (lf 14966972615) (lf 14966972615)) (node (lf 16040902830) (lf 8191210134026410508308) (lf 16040902830) (lf 16040902830))) (node (node (lf 5570224147) (lf 109958276907019) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 981894677043822664) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498056) (lf 972858889278226440) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 958573) (lf 1044953870872805398) (lf 958573) (lf 958573))) (node (node (lf 33537319477275) (lf 8043555121041219354652) (lf 33537319477275) (lf 33537319477275)) (node (lf 13490495683) (lf 1117018059967381604) (lf 13490495683) (lf 13490495683)) (node (lf 53332287299617) (lf 130853695766536) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 1044953871543894048) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 8412535047308448284716) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 138001058545686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400242012121219110) (lf 8191102043237306908684) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391845) (lf 130854233178222) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 909831590682116158) (lf 548899)) (node (lf 1368103) (lf 8486421102795223040044) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 138004279803930) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 8191246158425383026700) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 1035922479140667403) (lf 1044957173300052048) (lf 95118293049477)) (node (lf 11879702695) (lf 900822185827434554) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 1130511271360757822) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 7010483406417541988374) (lf 2023635) (lf 2023635))) (node (node (lf 3691241495) (lf 126452897726550) (lf 3691241495) (lf 3691241495)) (node (lf 4228341815) (lf 8486484170782192386124) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 765696601867108360) (lf 120410684874907) (lf 120410684874907)) (node (lf 210014640521278) (lf 8781505947684724785178) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 990879889489084564) (lf 837755299711893532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 16845832200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 127556502716424) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522881) (lf 8781650068370359042084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3416479) (lf 127556906319946) (lf 1597603)) (node (lf 19864518664) (lf 9150593961442522431532) (lf 19864518664) (lf 19864518664)) (node (lf 130306155323589) (lf 138000521789476) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535279146) (lf 7674521155976508391444) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1302667) (lf 1035927976698888203) (lf 1302667) (lf 1302667)) (node (lf 12416491669) (lf 1116994970223034426) (lf 12416491669) (lf 12416491669)) (node (lf 14832787605) (lf 1130517869235929162) (lf 14832787605) (lf 14832787605)) (node (lf 7986798647) (lf 999895884366594070) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972860937) (lf 1117012562409111563) (lf 5972860937) (lf 5972860937)) (node (lf 175926021685280) (lf 1117012562409111638) (lf 175926021685280) (lf 175926021685280)) (node (lf 14832853149) (lf 999887084514967560) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 999895885037682720) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 9150503880653881835548) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 1130496974353940492) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 1071978764487606280) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 127555698212902) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 819740897712504843) (lf 1044943977952362558) (lf 13221798021)) (node (lf 1417261) (lf 7527172402059630149686) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1071947978631921702) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 7674593213570546450452) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 1116994971229945914) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 8265060189303468556360) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 909804095508938760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 7674728322658879438870) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407060603027) (lf 126450951569419) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1026940568922259546) (lf 13624729795) (lf 13624729795)) (node (lf 123160269373598) (lf 101166478606344) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391773) (lf 7305793446681575456800) (lf 3391773) (lf 3391773))) (node (node (lf 794657) (lf 8486529180390187106332) (lf 794657) (lf 794657)) (node (lf 128107668906181) (lf 1130507970007253012) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497435301) (lf 7453178237092054122508) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 127555698245674) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 85769020735499) (lf 1044949475913236548) (lf 106507)) (node (lf 130304007577765) (lf 1035927976699150390) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 138002266718282) (lf 1712209) (lf 1712209)) (node (lf 202317522370640) (lf 7674728321559367811092) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10403094675) (lf 112159246434380) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 1008916274808094792) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930377) (lf 693636807732150280) (lf 136904298930377) (lf 136904298930377)) (node (lf 892989) (lf 6272613645666841002010) (lf 892989) (lf 892989))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 137998776573974) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738332016672) (lf 114361557975048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 101166882258980) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 8264979109117012951084) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 1130514567211335702) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777095) (lf 7305676342096147333132) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539301) (lf 891820490170613828) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 127556101013566) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1008900880974135340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344237589254090412032012) (lf 1130496975696117792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 1044946173620207628) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6346382602072256233604) (lf 1116987273641295883) (lf 1071984269562069086) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8486403096093294919738) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1130525565012131902) (lf 1728595) (lf 1728595)) (node (lf 137455464104146) (lf 8191075027137100775446) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 86871553228934) (lf 9329000534) (lf 86871553228934) (lf 86871553228934)) (node (lf 516127) (lf 1008918473831350348) (lf 516127) (lf 516127)) (node (lf 9224362949183415074970) (lf 891797393312530440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 1044949473094664218) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 138001997414408) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397716005126304) (lf 999907975236206600) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342661) (lf 891809494383247398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 1071971072872398928) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1035922479409578028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 1130525563267301412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893035) (lf 792721505279803412) (lf 893035) (lf 893035))) (node (node (lf 1433735) (lf 918836583665713163) (lf 1433735) (lf 1433735)) (node (lf 1343636) (lf 981886980462428218) (lf 1343636) (lf 1343636)) (node (lf 14564237461) (lf 1130525566220091472) (lf 14564237461) (lf 14564237461)) (node (lf 16577781943) (lf 891813891356016662) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1117015860944044118) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 882795691481792520) (lf 1810637) (lf 1810637)) (node (lf 3162383) (lf 882806692772347936) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1035913683047989276) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1130511268005314572) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930162274341) (lf 7674512144379207122956) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457357) (lf 7674737338654227218470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 900805696441352220) (lf 1044949475510583358) (lf 319495)) (node (lf 33538124849165) (lf 8412616117599299239990) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 1130507971483648042) (lf 7449862223) (lf 7449862223)) (node (lf 909419) (lf 972874286468104212) (lf 909419) (lf 909419))) (node (node (lf 11879587985) (lf 109960223178824) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 981894675970048072) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 693635708220506120) (lf 6510288983) (lf 6510288983)) (node (lf 136904835801273) (lf 8191246163922941165590) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6862900449933387776138) (lf 136348502524010) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 1117012562409242714) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 12349472776) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 1044942876427452448) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 9150620974244193681436) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044949476249747652) (lf 1130517865612050452) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1062975421309026468) (lf 828750301761896460) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 7969903260431649685546) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155211) (lf 819749693805658123) (lf 1044946177512521798) (lf 1155211)) (node (lf 1062946280693907620) (lf 8412697182392592056374) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223437) (lf 138003608895582) (lf 6510223437) (lf 6510223437)) (node (lf 974965) (lf 8191246162823429537812) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1008918475777507404) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 9150611991234194735176) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189211) (lf 96767089754120) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056429) (lf 7010510430214329516058) (lf 2056429) (lf 2056429))) (node (node (lf 85837127663781805736280084) (lf 7527091322972686172188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369576645) (lf 138002668888144) (lf 15369576645) (lf 15369576645)) (node (lf 123710025179345) (lf 130854232637448) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 972874287541846052) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 7527172396562072010796) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1130491477735243802) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143526599) (lf 8781415867995595816972) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 972886382975057990) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 972885284000301124) (lf 1204359)) (node (lf 127005875364007) (lf 1116987273641639980) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 1130507970812559392) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 5903633724897170210836) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980775231620) (lf 900819990092513334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 8265060181606887161914) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1130522266879852612) (lf 1728707) (lf 1728707)) (node (lf 991351) (lf 792724803948953622) (lf 991351) (lf 991351))) (node (node (lf 2214780949) (lf 1008926169741606923) (lf 2214780949) (lf 2214780949)) (node (lf 860289795624386718) (lf 9150611993433217990732) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869901) (lf 96767760924680) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 792724804620042272) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 900805694495195164) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 138003608223752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6913040483) (lf 127556905418760) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 1071953479478394918) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 127558248497246) (lf 2483200005)) (node (lf 102816082665643) (lf 7527109351664846848054) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 138000521805862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893029) (lf 7969714097152671875092) (lf 893029) (lf 893029))) (node (node (lf 1695919) (lf 981886979388424203) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1008908578226700346) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761350267028) (lf 1130534363252768862) (lf 118761350267028) (lf 118761350267028)) (node (lf 206716307161204) (lf 127555698081814) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 126450951569494) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034775) (lf 127554354970632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 999900283084193824) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 8412697168098940895260) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614661) (lf 1130525561656688652) (lf 114912455614661) (lf 114912455614661)) (node (lf 107598678076771388835266596) (lf 7231799293808627335180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 1044957170481479718) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 85767678558219) (lf 1071984267414585406) (lf 1630343)) (node (lf 11068532865973856010252) (lf 918834385313693750) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040730831) (lf 1130525563669954602) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 891813891221798932) (lf 7449960551) (lf 7449960551))) (node (node (lf 1543675923) (lf 1026930675263766600) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685179542) (lf 109958277021768) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526963769417) (lf 101165002031112) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531562716496056) (lf 7969930271034297679894) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953832472922519257092) (lf 9150621011627589025888) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 114361021104136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424553) (lf 7969903254934091546656) (lf 3424553) (lf 3424553))) (node (node (lf 123156108116112) (lf 7527091331768779194412) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 1130493676490096662) (lf 1663051) (lf 1663051)) (node (lf 56631493189671) (lf 1044925282898968588) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 114361558761552) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155085) (lf 900814488306286599) (lf 8191327255104513048646) (lf 1155085)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 138004682637422) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7969930269934786052116) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 112157300195339) (lf 10537312403) (lf 10537312403)) (node (lf 137451504222362) (lf 981896874993303628) (lf 137451504222362) (lf 137451504222362)) (node (lf 12765570287955625001034) (lf 891795194289242120) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1941725) (lf 7674611231267590848538) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 819740901202378780) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931077) (lf 137998641561608) (lf 13758931077) (lf 13758931077)) (node (lf 123710025113761) (lf 972881979022753800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 972878685588357156) (lf 3473723) (lf 3473723))) (node (node (lf 11611185315) (lf 8412616112101741101100) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 138000521707546) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 1071953477733564428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 972891880533196880) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 130857454403694) (lf 548869)) (node (lf 125905692565637) (lf 8043699245025388494892) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458688581) (lf 1130514567479771162) (lf 51132458688581) (lf 51132458688581)) (node (lf 8781695141208057757862) (lf 7453340366678639755276) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293082253) (lf 981879282806915083) (lf 8781650089261079969866) (lf 95118293082253)) (node (lf 7449468967) (lf 1026920777712959542) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 138003608961118) (lf 123709085524113) (lf 123709085524113)) (node (lf 13651122103079349665842) (lf 6125039690877872898070) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220741) (lf 123154362794070) (lf 1220741) (lf 1220741)) (node (lf 499741) (lf 1117004865827684428) (lf 499741) (lf 499741)) (node (lf 122610379350171) (lf 127553415331848) (lf 122610379350171) (lf 122610379350171)) (node (lf 7449862207) (lf 972878684917268506) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506840682637) (lf 8043618171436002656284) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687899719) (lf 137999849668616) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345441489) (lf 936856480001851400) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440961) (lf 7969930278730879074340) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3219847) (lf 999907981276201030) (lf 1597579)) (node (lf 2617548809) (lf 9150566939844758159404) (lf 2617548809) (lf 2617548809)) (node (lf 121509793849485) (lf 999887086058979360) (lf 121509793849485) (lf 121509793849485)) (node (lf 58830516477995) (lf 7231799298206673846292) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 1302673) (lf 1302673)) (node (lf 11879694480) (lf 981886979388653626) (lf 11879694480) (lf 11879694480)) (node (lf 14564352197) (lf 1130522267014070342) (lf 14564352197) (lf 14564352197)) (node (lf 974935) (lf 891809493309505558) (lf 974935) (lf 974935))) (node (node (lf 5972877321) (lf 119853881704459) (lf 5972877321) (lf 5972877321)) (node (lf 860289795624386718) (lf 1026940568519524438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305051) (lf 909815090625380360) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 101166882226208) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1130491476795719692) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023779) (lf 127557845057544) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 936849888703545382) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 9060401163) (lf 7674737351848366751806) (lf 13221601413)) (node (lf 837765199746654346) (lf 8486340043499488362550) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 1130514568285077542) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 792724803814735892) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 102261695397895) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 9150620990736868098106) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106488855) (lf 96766418583560) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299961) (lf 1044939577221431318) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 102815008792731) (lf 1117018059967332363) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 1008926170412744794) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 936839987327189000) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 7969849211738563002400) (lf 3195163) (lf 3195163))) (node (node (lf 6509830173) (lf 8486511165991677591580) (lf 6509830173) (lf 6509830173)) (node (lf 128107668906183) (lf 1130491477332590612) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307766132933) (lf 792718206208000012) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490135) (lf 127555161374762) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899086345) (lf 1026906483658555403) (lf 1044946177378304068) (lf 4899086345)) (node (lf 130303739125925) (lf 981884780365398070) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 138001864065092) (lf 16040714439) (lf 16040714439)) (node (lf 16040706222) (lf 1044939577087213588) (lf 16040706222) (lf 16040706222))) (node (node (lf 3422773267) (lf 109960491778120) (lf 3422773267) (lf 3422773267)) (node (lf 33539064422427) (lf 9150566955237920948296) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272265) (lf 999880487445102600) (lf 15101272265) (lf 15101272265)) (node (lf 958557) (lf 1044957169407737878) (lf 958557) (lf 958557))) (node (node (lf 51129505521691) (lf 8264916049926136627228) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571876035) (lf 1117019159479009382) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517712) (lf 104465953177608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 1044957170078826528) (lf 3375405) (lf 3375405))) (node (node (lf 3422904355) (lf 819749697295401004) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 1130507970141470742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777123) (lf 1044926382410612748) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424613) (lf 909831590145245246) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 936853188446388286) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 918828889097732140) (lf 3691307043) (lf 3691307043)) (node (lf 44535388872717) (lf 1130534358689366042) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 8781541968785162420236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112710479093893) (lf 94565113888779) (lf 8781650092559614853200) (lf 112710479093893)) (node (lf 12819243183) (lf 8043681238323460374586) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1130512370872401982) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 7231844335302459260950) (lf 2056419) (lf 2056419))) (node (node (lf 5838921751) (lf 126450683002891) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 981896876067078220) (lf 516155) (lf 516155)) (node (lf 9224371956933029675210) (lf 96767358222344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 210014103650366) (lf 8191246166121964421146) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848774) (lf 138001460477960) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445746397716005191888) (lf 909835981346619400) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 1071984265669754916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 972891881070067792) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8486529189186280128556) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1130507971080994852) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355929156955920744490) (lf 7969669061156398088212) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433739) (lf 100062672109579) (lf 1433739) (lf 1433739)) (node (lf 1507492) (lf 8265123232001670463546) (lf 1507492) (lf 1507492)) (node (lf 14161584277) (lf 999910175803162698) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 127555161210902) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959241) (lf 1117012563684425818) (lf 5972959241) (lf 5972959241)) (node (lf 175926021685280) (lf 1026943867054456918) (lf 175926021685280) (lf 175926021685280)) (node (lf 1843421) (lf 127554086502408) (lf 1843421) (lf 1843421)) (node (lf 3244301) (lf 127555161292832) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 981870486714236956) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 96766419443724) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 130857453862920) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 1071957877524906022) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 8781541996272953114686) (lf 1105927)) (node (lf 33538124898341) (lf 900819986804178998) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (node (lf 130307430383788) (lf 101166882127892) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10805715085) (lf 1116994970222805003) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 8412634141893413404744) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 936825693675814920) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 7969876227838769135638) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120409073885339) (lf 1117019160485757030) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 882798990016725000) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 7674728328156437577760) (lf 3440925) (lf 3440925))) (node (node (lf 123705863954589) (lf 1026906484061798428) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668971721) (lf 1130512368053829652) (lf 128107668971721) (lf 128107668971721)) (node (lf 1062977070778040516) (lf 8191048000041778364428) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440987) (lf 7453340383171314171946) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 1116978478555529244) (lf 8191327254005001420868) (lf 221195)) (node (lf 130304007577741) (lf 100062672371766) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 138002669371472) (lf 53331750412365) (lf 53331750412365)) (node (lf 24696963180) (lf 7969876226739257507860) (lf 24696963180) (lf 24696963180))) (node (node (lf 14161191059) (lf 112155958018059) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455804051482) (lf 9150593976835685220424) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136354476007624) (lf 720658405899026440) (lf 136354476007624) (lf 136354476007624)) (node (lf 761917) (lf 8191075029336124031002) (lf 761917) (lf 761917))) (node (node (lf 51129505521677) (lf 9150359765465805717532) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758963909) (lf 137999716098084) (lf 13758963909) (lf 13758963909)) (node (lf 12986944727638820388896) (lf 118759604551688) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506477) (lf 855780697230000164) (lf 3506477) (lf 3506477))) (node (node (lf 15235063971) (lf 8412553061706957799468) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1130517865746268182) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 7453250294686092181516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 936856486444400708) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1071961177267748926) (lf 1335429)) (node (lf 100617059360931) (lf 1026915279752052780) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827885064449117683724) (lf 96767761621024) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117020816129425608) (lf 8781559983183671934988) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7526974222789667537028) (lf 1116987274916986924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 900822187169611834) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 138004280098878) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 1044923084546768918) (lf 991349) (lf 991349))) (node (node (lf 100065692762246) (lf 136348502523990) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228341815) (lf 9150593979034708475980) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 909811792090447880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 8781650062872800903194) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 8265042150715703230492) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 138002265882632) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397715736690848) (lf 127556636950536) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162439) (lf 909823892892762150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 999917876880851032) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 9150620983040286703660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 1071946879120293924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742821) (lf 828750302298767380) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 918836587893719098) (lf 1695879) (lf 1695879)) (node (lf 12349374612) (lf 9150566947541339553850) (lf 12349374612) (lf 12349374612)) (node (lf 14832672917) (lf 1130534362313244752) (lf 14832672917) (lf 14832672917)) (node (lf 136356019617974) (lf 936849887629803542) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50029725442067) (lf 123154362876000) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 1035953265466703958) (lf 4765294659) (lf 4765294659)) (node (lf 1810589) (lf 891802890870751240) (lf 1810589) (lf 1810589)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 85769021210652) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 1130512367516958732) (lf 48933703852041) (lf 48933703852041)) (node (lf 13134604257418382426180) (lf 5903633720499123699724) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490125) (lf 7969885243834116915238) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 900805696709787676) (lf 8191327250706466537534) (lf 581639)) (node (lf 11068532865973856059428) (lf 8486403093894271664182) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027448523) (lf 1130512369530224682) (lf 14027448523) (lf 14027448523)) (node (lf 909415) (lf 999895884232376340) (lf 909415) (lf 909415))) (node (node (lf 14027071633) (lf 109960491614280) (lf 14027071633) (lf 14027071633)) (node (lf 855785096552431766) (lf 1008916274136924232) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426882121) (lf 720657306387382280) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186392) (lf 1044943975268007958) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8043492070650799079562) (lf 136347495776267) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 1026943867457142880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 107763951239176) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211559) (lf 7969885240535582031904) (lf 3211559) (lf 3211559))) (node (node (lf 123156108132508) (lf 1116978477548781596) (lf 123156108132508) (lf 123156108132508)) (node (lf 1044953874296258756) (lf 1130534358286712852) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1062977070777794724) (lf 7305631306099873546252) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375457) (lf 104465954111550) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1269899) (lf 837764092583575559) (lf 7969930297422576746566) (lf 1269899)) (node (lf 1062946280693907596) (lf 8486484158687564480566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223433) (lf 15570698357) (lf 6510223433) (lf 6510223433)) (node (lf 958563) (lf 1044943975133790228) (lf 958563) (lf 958563))) (node (node (lf 945840594210685075) (lf 1008918473160097803) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 137451705688234) (lf 1035937872572366920) (lf 137451705688234) (lf 137451705688234)) (node (lf 51133398212635) (lf 101165136265224) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056413) (lf 8191102050933888303130) (lf 2056413) (lf 2056413))) (node (node (lf 85837127663781805736280076) (lf 819740899860201500) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495621) (lf 138003608412254) (lf 13490495621) (lf 13490495621)) (node (lf 141302345490649) (lf 882809985133166600) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424567) (lf 127555161325604) (lf 3424567) (lf 3424567))) (node (node (lf 1017906985415508131) (lf 900814489246040108) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 981897982156300426) (lf 1130493676758532122) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407143526567) (lf 909823891147931660) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359083) (lf 999907980739330118) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 999906881764573252) (lf 1335431)) (node (lf 819750800901554310) (lf 8265123224305089069100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 1130511269347491872) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355080093896) (lf 6051207677487115059220) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 100064618528822) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 8412634134196832010298) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 1130525565414785092) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675913) (lf 1008926172627337306) (lf 1543675913) (lf 1543675913)) (node (lf 105015844192430) (lf 1035940071595622476) (lf 105015844192430) (lf 105015844192430)) (node (lf 6241869853) (lf 101165807435784) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 828753601639006240) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 9150485866255372320796) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 15570214920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7181475939) (lf 972891874627551240) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 1071978769453793374) (lf 4630683653)) (node (lf 102815948431523) (lf 837769592020877366) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 138001058676774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893005) (lf 1044923084412551188) (lf 893005) (lf 893005))) (node (node (lf 7600842271574581133446) (lf 981886982677020730) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 9150593969139103825978) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960373522580) (lf 138004683096174) (lf 120960373522580) (lf 120960373522580)) (node (lf 1693419988264583256) (lf 1071957876451164182) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590831888008332066826) (lf 1035953265466703883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 1117019159478976598) (lf 6644359235) (lf 6644359235)) (node (lf 6510338139) (lf 96768163627016) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 127555698163744) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 8486484144393913319452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125765) (lf 1071933684980760588) (lf 119310502125765) (lf 119310502125765)) (node (lf 13134604257418382180388) (lf 7453160222693544607756) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342673) (lf 1071984265803972646) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73733) (lf 85771235803164) (lf 7674737355146901635140) (lf 73733)) (node (lf 97318390292645) (lf 8043699250522946633782) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1130534359763107882) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 936849887495585812) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 1026930675532202056) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 1117002666804428872) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288969) (lf 882786895388639240) (lf 6510288969) (lf 6510288969)) (node (lf 1153058409375531192) (lf 8191291199919214952470) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 7379472334386467536924) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1117015860944126048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 118759067680776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 7969930276531855818784) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 819749695953223724) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1130494776001740822) (lf 50032947060803) (lf 50032947060803)) (node (lf 65428391780423) (lf 828753600296828940) (lf 65428391780423) (lf 65428391780423)) (node (lf 3514795) (lf 118759605272664) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 900814492534374444) (lf 1044953874094030918) (lf 42334217805837)) (node (lf 3154468903) (lf 8486511180285328752694) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 138002266783818) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 1044949472692011028) (lf 974931) (lf 974931))) (node (node (lf 1220755) (lf 112159515033676) (lf 1220755) (lf 1220755)) (node (lf 499771) (lf 1008918473160179788) (lf 499771) (lf 499771)) (node (lf 12765570287955625000986) (lf 909809593067159560) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140754267504860) (lf 7969759136447480545306) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 88521223397517) (lf 9150404801462079504412) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 137998775795720) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490593) (lf 999903577189629960) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 8486403088396713525292) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 138001058578458) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 909828289194442764) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506539) (lf 127557308907600) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286739) (lf 3441009) (lf 882809992917844030) (lf 286739)) (node (lf 15369281669) (lf 8265060173910305767468) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1130517866014703642) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 8781505939988143390732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 8191327260602071187536) (lf 112710479126669)) (node (lf 7449600047) (lf 9150611981338590085174) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 16846225592) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056439) (lf 792721505414021142) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 123151745466379) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 8265123241897275113548) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 1071939182068416520) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014640652382) (lf 7305766421785276301338) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572181645) (lf 8264979100320919928860) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 138000118136840) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709622460577) (lf 972885277557686280) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473729) (lf 1044949473765752868) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3375485) (lf 127556637884486) (lf 1335443)) (node (lf 19864535076) (lf 8412724198492798189612) (lf 19864535076) (lf 19864535076)) (node (lf 130305886871693) (lf 1130525562998865952) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164705535475786) (lf 7305586274501646270484) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433745) (lf 1008906378532012043) (lf 1433745) (lf 1433745)) (node (lf 11879678096) (lf 1008908577555529786) (lf 11879678096) (lf 11879678096)) (node (lf 14564352149) (lf 1130525565549002822) (lf 14564352149) (lf 14564352149)) (node (lf 974903) (lf 936845489583292438) (lf 974903) (lf 974903))) (node (node (lf 2214764553) (lf 119856096428122) (lf 2214764553) (lf 2214764553)) (node (lf 4228358177) (lf 1035947767908483158) (lf 4228358177) (lf 4228358177)) (node (lf 1810651) (lf 936836688792256520) (lf 1810651) (lf 1810651)) (node (lf 3383707) (lf 891809493980594208) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1130493675819008012) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 1071975465952673800) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 972878685722574886) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 7969885257028256448574) (lf 11074183301)) (node (lf 837764100167843978) (lf 837769593363054646) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 1130517866820010022) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 828753600833699860) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 102261695397899) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 1116994970223198266) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 101164465094664) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456473) (lf 7305793441184017317910) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194837147) (lf 1117018061242564708) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373646) (lf 127554489204744) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277083) (lf 8191210140623480274976) (lf 3277083) (lf 3277083))) (node (node (lf 6509830173) (lf 1008892085552283676) (lf 6509830173) (lf 6509830173)) (node (lf 119311039013061) (lf 1130496974890811412) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307766132901) (lf 828747003226963980) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178841) (lf 855785095679164458) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598025) (lf 1026906486276390940) (lf 7969930296323065118788) (lf 598025)) (node (lf 130303739125901) (lf 1008906378532274230) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 108863463268422) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 7305793440084505690132) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 1117002667811340360) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 8412724213885960978504) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 127553281097736) (lf 16711950553) (lf 16711950553)) (node (lf 958525) (lf 8781650060673777647638) (lf 958525) (lf 958525))) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 16845283336) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738600517664) (lf 107764488110088) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 8781650066171335786528) (lf 3391789) (lf 3391789))) (node (node (lf 6644129827) (lf 7379535393577343860780) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385855918090) (lf 1130511268676403222) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608643271) (lf 828755799320117260) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457381) (lf 972881984928546878) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 972881985465417790) (lf 1106053)) (node (lf 3691372583) (lf 9150503889449974857772) (lf 3691372583) (lf 3691372583)) (node (lf 51132727140365) (lf 1130493677161185312) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608659657) (lf 7674755338759085572108) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 1071984268622544976) (lf 112711552835717)) (node (lf 16040468655) (lf 8265042167208377647162) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 1130514569895690302) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056403) (lf 7305631311597431685142) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279781031942) (lf 126453166162006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309023) (lf 9150566957436944203852) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 101165404733448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 7674755346455666966554) (lf 17249018081) (lf 17249018081))) (node (node (lf 990878240020267148) (lf 7527172387765978988572) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 138001863180296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8302034753247350751392) (lf 936857579513495560) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178821) (lf 828755801064947750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3473789) (lf 999913478834339920) (lf 872488965)) (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1130512369127571492) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164155175485482) (lf 1044917586854330388) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 1116992771199516683) (lf 1695883) (lf 1695883)) (node (lf 1507476) (lf 8412697184591615311930) (lf 1507476) (lf 1507476)) (node (lf 14832836805) (lf 1130525565817438282) (lf 14832836805) (lf 14832836805)) (node (lf 16712130791) (lf 1071953478404653078) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323024916) (lf 1026943869403299936) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 21475344416) (lf 1035951066443415638) (lf 21475344416) (lf 21475344416)) (node (lf 15101305037) (lf 96768029392904) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 1071953479075741728) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 1008892084881113116) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852101) (lf 138000521592844) (lf 48933703852101) (lf 48933703852101)) (node (lf 1035953273856082082) (lf 7231790286609372577804) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 1044939578295173158) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 7969930293024530235454) (lf 73735)) (node (lf 24741897609229) (lf 8043681236124437119030) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 138000521838634) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 891809493175287828) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1116994971498381370) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 918844282260521032) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 127552744161288) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185273) (lf 8191237156723686408214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073901723) (lf 1117019159478976523) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 1035947768177016922) (lf 15235342531) (lf 15235342531)) (node (lf 123160269275294) (lf 909820588183601160) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473693) (lf 7969876233336327274528) (lf 3473693) (lf 3473693))) (node (node (lf 123705863938193) (lf 9150611967044938924060) (lf 123705863938193) (lf 123705863938193)) (node (lf 8560262142083443769540) (lf 1130514567077117972) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062977070778040484) (lf 8781343810401557757964) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473755) (lf 1044942877098541098) (lf 3473755) (lf 3473755)))) (node (node (node (lf 352267) (lf 1116978477548142603) (lf 1044953873959813188) (lf 352267)) (node (lf 130303739076749) (lf 1116992771199778870) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 118759067918424) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317522370640) (lf 7674737328758622568468) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10403111059) (lf 981896874993221643) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455803985946) (lf 8486529204579442917448) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1794139) (lf 738672804676943880) (lf 1794139) (lf 1794139)) (node (lf 1711431637323710524) (lf 828752501724708890) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 51129237020685) (lf 6863008536317934354460) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840344261) (lf 137999850315814) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 122058139484168) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 891809494249029668) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 837764095804915756) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 1130525562327777302) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805324288199) (lf 7969759128750899150860) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408231) (lf 972885283463430212) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 891820490707484740) (lf 1597573)) (node (lf 127005338427555) (lf 1035922479141011500) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 138000521756704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093924) (lf 8191327223218675843084) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046280383705464964) (lf 837769590141796363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 9150485882748046737466) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1130534361105285182) (lf 5839151171) (lf 5839151171)) (node (lf 958565) (lf 792723704437309462) (lf 958565) (lf 958565))) (node (node (lf 100066162565254) (lf 136347495612427) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911309487) (lf 8486529206778466173004) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 936833390257324040) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 792723705108398112) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 8412616103305648078876) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 138002668584968) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9445746396616225063072) (lf 936859778536783880) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211591) (lf 972874287676063782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 127557845844056) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 1116987273641803820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707800064226900869260) (lf 1130534359360454692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 7231844334202947633172) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 102260353220619) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 8412724206189379584058) (lf 1499191) (lf 1499191)) (node (lf 120960776290500) (lf 1130534362850115672) (lf 120960776290500) (lf 120960776290500)) (node (lf 2039929) (lf 972878684648833046) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 123152416636939) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 125351439925334) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 936838887815544840) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 936849888300892192) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 1116978477548617756) (lf 12819095703) (lf 12819095703)) (node (lf 12101460469257547055112) (lf 1130514566540247052) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13134604257418382426148) (lf 6272568601973985820684) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178833) (lf 7969930279830390702118) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 918820090991050763) (lf 1044953873557159998) (lf 1237127)) (node (lf 11068532865973856059404) (lf 900819988146356278) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027448519) (lf 1130514568553513002) (lf 14027448519) (lf 14027448519)) (node (lf 909391) (lf 127555161194516) (lf 909391) (lf 909391))) (node (node (lf 14027202705) (lf 981894679258415176) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287311014) (lf 1026930672914841672) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 747678904554258440) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315186360) (lf 7674755344256643710998) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618172539944263818) (lf 136348770959466) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 53332690051153) (lf 108863462883336) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227943) (lf 8191246169420499304480) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837821505680) (lf 6863008545114027376684) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044953874766045382) (lf 1130488178931875862) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892455) (lf 7453205258689818394636) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 107764488994884) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1400971) (lf 837764097751072812) (lf 8191291226307494019142) (lf 1400971)) (node (lf 1062944631225090188) (lf 981884781439172662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 16846225584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 7674755343157132083220) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 1008918476045942860) (lf 1220629) (lf 1220629)) (node (lf 137451705688218) (lf 9150620998433449492552) (lf 137451705688218) (lf 137451705688218)) (node (lf 52232909840411) (lf 855766396733407240) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 792727003240677402) (lf 2105581) (lf 2105581))) (node (node (lf 85837127663780156267462668) (lf 8043600157037493141532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 138004682154094) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179297) (lf 891817184522125320) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 855785095276511268) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 8043681230626878980140) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 1130494776270176282) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 127008828350631) (lf 972874285931233292) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391851) (lf 127556637818950) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 127556503666756) (lf 1597575)) (node (lf 1035923583015338118) (lf 8412697176895033917484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1130512368859136032) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080077512) (lf 6124994653782087483412) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81605370723245044590002182) (lf 100061329932299) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879694508) (lf 8486421110491804434490) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 1130534361507938372) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1044926383081701398) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972877333) (lf 1026940568519524363) (lf 5972877333) (lf 5972877333)) (node (lf 105015844192414) (lf 9150621000632472748108) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321741) (lf 855771894291628040) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8191102054232423186464) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 918820091662532636) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 16846225416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778806339) (lf 999913472794427400) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 130857454469230) (lf 4630814725)) (node (lf 102816082649251) (lf 8043618185729653817398) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 1130507971215212582) (lf 1695823) (lf 1695823)) (node (lf 892973) (lf 792723704303091732) (lf 892973) (lf 892973))) (node (node (lf 1187857) (lf 1008908580441292858) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 1026922976736215098) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120960776175764) (lf 666609712007053320) (lf 120960776175764) (lf 120960776175764)) (node (lf 206716307144792) (lf 7305766419586253045782) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85232590957989897477251082) (lf 125351439925259) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570650179) (lf 136347495776342) (lf 5570650179) (lf 5570650179)) (node (lf 6510338135) (lf 101166210138120) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 1071957877122252832) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 981870487788011548) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 1130534357749841932) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474425541) (lf 7674521151578461880332) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359063) (lf 101166882308138) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4899020805) (lf 981870486713761803) (lf 7969885260326791331908) (lf 4899020805)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 12349472885) (lf 14966972619) (lf 14966972619)) (node (lf 7449960495) (lf 972878684514615316) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812127763) (lf 1035937874518523976) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 8265123239698251857992) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 891794094777597960) (lf 8120967257) (lf 8120967257)) (node (lf 2056411) (lf 1044949472826228758) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 7527046286976412385308) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 1035953265735155812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332689952801) (lf 122057602613256) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 1044949473497317408) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1130496975025029142) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 7010510422517748121612) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539297) (lf 122058140155998) (lf 3539297) (lf 3539297)))) (node (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 1044957172628963398) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1008906379203444790) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 138002669437008) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 1044953870738587668) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 1117004865827602443) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 1026932871938097228) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955624935450) (lf 936831191234035720) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 7986864223) (lf 855785094605422618) (lf 7986864223) (lf 7986864223))) (node (node (lf 86322065875085) (lf 7379535384781250838556) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 137999044263944) (lf 15369543813) (lf 15369543813)) (node (lf 123709890961617) (lf 127556100014088) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))) (node (node (lf 15369281699) (lf 900814490588217388) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140427) (lf 1130507970409906202) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805189808295) (lf 972878683977744396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539307) (lf 999917876343980120) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548883) (lf 3457393) (lf 891817192172601406) (lf 548883)) (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 1130525562596212762) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266164902) (lf 7453376395475658784780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 1026915279751708683) (lf 1044953874765119568) (lf 112711552868493)) (node (lf 11879702699) (lf 1116992771199942710) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 138004682702958) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 828750302432985110) (lf 2023651) (lf 2023651))) (node (node (lf 5838659603) (lf 125351037157387) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 8412697194487219961932) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 720660604922314760) (lf 122610245001371) (lf 122610245001371)) (node (lf 210014640652350) (lf 7674701303260138422298) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 720662262378037388) (lf 8412553052910864777244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 16845766664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345441441) (lf 999906875724562440) (lf 141302345441441) (lf 141302345441441)) (node (lf 3506497) (lf 1044957170347261988) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3391869) (lf 999910180299456586) (lf 1597587)) (node (lf 19864535048) (lf 1008900881645305900) (lf 19864535048) (lf 19864535048)) (node (lf 121510062301381) (lf 1130534359092019232) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535475754) (lf 7453160227091591118868) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1035930175722405946) (lf 3959873587) (lf 3959873587)) (node (lf 14832787653) (lf 1130534361642156102) (lf 14832787653) (lf 14832787653)) (node (lf 7986798679) (lf 972874286602321942) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959253) (lf 1117012563415990362) (lf 5972959253) (lf 5972959253)) (node (lf 21475344444) (lf 119853881704534) (lf 21475344444) (lf 21475344444)) (node (lf 14832853197) (lf 972865486348091400) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 972874287273410592) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 918820093004709916) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789603) (lf 127558247759880) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 999900283486847014) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 819740903148535836) (lf 8191246185913173721150) (lf 13221666949)) (node (lf 837765199679471754) (lf 9150422830154240180278) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 7305658332095684329492) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 102263910383674) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 918844280918343752) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 882782497342062600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 7453367393773962166294) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102814874558611) (lf 126452897759334) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 8486529214475047567450) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 96768432095240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375389) (lf 1044939577892519968) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 9150593952646429409308) (lf 270353) (lf 270353)) (node (lf 128107132035269) (lf 138000521658388) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474179749) (lf 7010456379322219577356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359067) (lf 972878685991010346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 1035913683047514123) (lf 8191291225207982391364) (lf 1138699)) (node (lf 97318390243469) (lf 1026920777310191670) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 138001998282822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407076245678) (lf 7453367392674450538516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134659219) (lf 1117002668079775816) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 8486511190180933402696) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1071938082556772360) (lf 16711885001) (lf 16711885001)) (node (lf 893021) (lf 1071984264730230806) (lf 893021) (lf 893021))) (node (node (lf 51129237069837) (lf 8486276978811053899804) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840311491) (lf 137998105485324) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600452128) (lf 108863999754248) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440941) (lf 1071984265401319456) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 7527109346167288709164) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1130512368188047382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643239) (lf 7010528436916257636364) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506533) (lf 127556100948030) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 999903583229689918) (lf 1138821)) (node (lf 6912663591) (lf 981879282807259180) (lf 6912663591) (lf 6912663591)) (node (lf 51132458639373) (lf 1130494776672829472) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915977) (lf 8191264172823892541452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552966797) (lf 1116987274648551468) (lf 8781650096957661364312) (lf 112711552966797)) (node (lf 11745452199) (lf 8412616119798322495546) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 1130517868430622782) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 7114244107) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516151) (lf 8412724216084984234060) (lf 516151) (lf 516151)) (node (lf 9224371956933029609626) (lf 882790193923571720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249009888) (lf 7969903251635556663322) (lf 17249009888) (lf 17249009888))) (node (node (lf 990879889489035404) (lf 900805693153017884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113812943986883) (lf 108859503460360) (lf 113812943986883) (lf 113812943986883)) (node (lf 9445746397716005191840) (lf 972886377069330440) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227973) (lf 101166882275366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 127557308973136) (lf 2483101701)) (node (lf 58827831894059) (lf 9150611975841031946284) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1130514568150859812) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 7453178241490100633620) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 900822189384204346) (lf 1302663) (lf 1302663)) (node (lf 12349374612) (lf 8486484160886587736122) (lf 12349374612) (lf 12349374612)) (node (lf 14832836757) (lf 1130534361910591562) (lf 14832836757) (lf 14832836757)) (node (lf 16712130743) (lf 855785094336987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056276323008520) (lf 1035951068658057312) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 21475328032) (lf 123152416637014) (lf 21475328032) (lf 21475328032)) (node (lf 15101304989) (lf 101166075904008) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 855785095008075808) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1130507969470382092) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 7674728331454972461094) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 837755301926486044) (lf 8191291221909447508030) (lf 188423)) (node (lf 33538124898317) (lf 8265042165009354391606) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 138001058709546) (lf 7449731143) (lf 7449731143)) (node (lf 7449960551) (lf 936845489449074708) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 918844284475113544) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 9150503904843137646664) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 675621309442588680) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 7674737329858134196246) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 122610177917086) (lf 127554757672968) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490077) (lf 8191237162221244547104) (lf 3490077) (lf 3490077))) (node (node (lf 88521290514576) (lf 1035913683316555804) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211819716) (lf 936830094205911060) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1044961022799544484) (lf 6272613637970259607564) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490139) (lf 1044943976610185258) (lf 3490139) (lf 3490139)))) (node (node (node (lf 614411) (lf 1116978478823964700) (lf 1071984267817238596) (lf 614411)) (node (lf 792728653582860428) (lf 8265123229802647207990) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448841) (lf 122057602801758) (lf 5436448841) (lf 5436448841)) (node (lf 24696946768) (lf 7969885233938512265236) (lf 24696946768) (lf 24696946768))) (node (node (lf 14161207443) (lf 981896878281670732) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 1026930673317609544) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52233044189259) (lf 747680004065902600) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105595) (lf 828753601236353050) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 7379517370382741323804) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 112713432342661) (lf 138001460928574) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212113) (lf 15570763784) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 909823892758544420) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 9150422824656682041388) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 1130534358420930582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608413863) (lf 8191120057635816423436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 936857585956028486) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 936856486981271620) (lf 1138823)) (node (lf 127005875298467) (lf 94565114232876) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 138001058627616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 8781650055176219508748) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980976582794) (lf 837769595577647158) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8043699252721969889338) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 1130512371275055172) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 7969732112650693017622) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 136348770959446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 1026932872340865100) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321755) (lf 747685501624123400) (lf 6510321755) (lf 6510321755)) (node (lf 3252619) (lf 1044925284241145888) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 8486403079600620503068) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 138003205521416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859683) (lf 972888576092618760) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 127555161341990) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 1071975470918910040) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 7379535399074901999670) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132620) (lf 1130496976098770982) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 7305631310497920057364) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 981886982408585274) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 8486511182484352008250) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960776290452) (lf 1071978764957499486) (lf 120960776290452) (lf 120960776290452)) (node (lf 1693419988264583256) (lf 999900282413105174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738740763) (lf 1117015861950873696) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 1117018059967332438) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 972867685371379720) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 972878685319921696) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 8265123215508996046876) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039078920) (lf 1130517865075179532) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13134604253569890156580) (lf 792716007184711692) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211601) (lf 1044949473899970598) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 85770967367708) (lf 1044957172092092478) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 9150485880549023481910) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 1130517867088445482) (lf 14966989007) (lf 14966989007)) (node (lf 909359) (lf 855785094202769428) (lf 909359) (lf 909359))) (node (node (lf 1204243) (lf 1008916276754251848) (lf 1204243) (lf 1204243)) (node (lf 1107989974287310998) (lf 1035937872303800392) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901719) (lf 96766955520008) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 7969903249436533407766) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043618171440365453450) (lf 6715389547731715719196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 1035951066711900256) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051105) (lf 111062486171656) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 1044943975939096608) (lf 3309863) (lf 3309863))) (node (node (lf 123156108132496) (lf 7379517379178834346028) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044953874766045380) (lf 1130491477466808342) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61029808365607) (lf 8191075021639542636556) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 108864000622662) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1663115) (lf 837764092583575563) (lf 1044949476047454278) (lf 1663115)) (node (lf 1062946280693858444) (lf 9150566945342316298294) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 130853695823982) (lf 114912858317001) (lf 114912858317001)) (node (lf 958515) (lf 7969903248337021779988) (lf 958515) (lf 958515))) (node (node (lf 10537312403) (lf 1035940071326973963) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998013082) (lf 1117002666804592712) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 50033349713947) (lf 882787994900283400) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105565) (lf 7453250302382673575962) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663781805736230924) (lf 8264961085922410414108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369609413) (lf 137998104625160) (lf 15369609413) (lf 15369609413)) (node (lf 141302345490641) (lf 936853181466918920) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 891813892295540772) (lf 3391803) (lf 3391803))) (node (node (lf 6778363941) (lf 8265042159511796252716) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 1130496975293464602) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135805726941383) (lf 127555161128972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441003) (lf 1071965574777389126) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 936857586492899398) (lf 1204363)) (node (lf 1035927981061849222) (lf 8486484153190006341676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 1130514567882424352) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564976683) (lf 792716007721582612) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187979) (lf 981884780365135883) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 918836585679126586) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 1130514570432561222) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 792727002972241942) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780937) (lf 1026940571136852058) (lf 2214780937) (lf 2214780937)) (node (lf 105015844126878) (lf 1117004865827848268) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321693) (lf 882793492458504200) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 1044926383752790048) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 8043699236229295472668) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 130849736343560) (lf 1646665) (lf 1646665)) (node (lf 6778806307) (lf 127557308121096) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 891813892429758502) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 7305793463174249873470) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 8264979114614571089974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 1130511269750145062) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 7305649324896429572116) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140957193) (lf 1035930177937129530) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 9150611983537613340730) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 693631310173929480) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956300009) (lf 7969849206241004863510) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85232590957989897410068490) (lf 125353654567012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 8412724223781565628506) (lf 6644392003) (lf 6644392003)) (node (lf 6376087639) (lf 882796790993436680) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 7305766425083811184672) (lf 3326231) (lf 3326231))) (node (node (lf 270367) (lf 9150566931048665137180) (lf 270367) (lf 270367)) (node (lf 119311039013063) (lf 1130485979774369812) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108474425509) (lf 8781325796003048243212) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408215) (lf 855780697632653354) (lf 3408215) (lf 3408215)))) (node (node (node (lf 139273) (lf 981870490002604060) (lf 8191246189211708604484) (lf 139273)) (node (lf 130304007577771) (lf 8412634131997808754742) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 16845832368) (lf 16040714443) (lf 16040714443)) (node (lf 16040902862) (lf 999900282278887444) (lf 16040902862) (lf 16040902862))) (node (node (lf 3422740499) (lf 1035937872303685643) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 8412697192288196706376) (lf 16644513974) (lf 16644513974)) (node (lf 8120901705) (lf 936830091722391560) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 8191327228716233981974) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 774704903586414620) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 9150621013826612281444) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332555735073) (lf 15570698248) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195179) (lf 8191327234213792120864) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 8264961094718503436332) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 138000521674774) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208400242012121219142) (lf 7453232280287582666764) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375461) (lf 15570763952) (lf 3375461) (lf 3375461)))) (node (node (node (lf 81000833945388945089052676) (lf 94567060389932) (lf 1071984267951456326) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 9150593966940080570422) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 118759604789336) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 8781650059574266019860) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 1035940071327055948) (lf 4094124061) (lf 4094124061)) (node (lf 12765561280206010400794) (lf 972859988789870600) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986864191) (lf 909828290133966874) (lf 7986864191) (lf 7986864191))) (node (node (lf 88521223348365) (lf 7527109337371195686940) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 137999446966280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 891820483057057800) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375425) (lf 7674737337554715590692) (lf 3375425) (lf 3375425))) (node (node (lf 11611185285) (lf 9150485875051465343020) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162635) (lf 1130511268944838682) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266394310) (lf 999900281742016524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3285391) (lf 127557845778520) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p38389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c054915aa2cf01540da9166a3db02dc33151d3a3a62f540c98bd6a3d706446088193032a2fdc8af8bdca2ff08cc04e917f0ebd47a605b80b9063d479e36e8c5521f2314a8f2c6dd07e647541fc802d00fd478e0f085dd042147864088754a3bf06d416391dd80aa04528edc6dd172643e45c851a1809e02748d0810ca3b320d43ba51d781a616140eb51d58dba01dc87c83f31766107465051d3832a066c5f851d19886177464f51cf90461ca28e6c6dd17ea300c2ee90f91801430e34186ed218620328e5c70910671bb486188328e4b1f7c39288330e11472685387dea38f32848e08cb0a38b010404851c390461d7a8e0c461235546fe0c9815f013a01fc8dec73110421c9a8ddc6df0ca22b02873c45321cd46e6225844f193d1c763ce809d0e3a1cda38bc717236f1cd404e51b5813a0e2439a91b390221e5a8d8c05100a631028d7c1db048d439e03886dd21cd46b619b84c5071946ae36e854ea35317741c451a7804a091a8d2c6dd0896113c8d1cc6921f2319a8afc07322bd467e87c8ca48fff035c06e916f17ed1ea63d487ff18bd463e03b916d88a602ea3ffd18b22da0a5402b86f30dbe1b7416291730646086c05480b7037206c401481e703160fdc60a8bf9175a30a46268c7118d2057c27a824d12c11ea614a80570f52079c3ff918f036a06ac8cf51a18e76204439a519f97c22e2460bc11f182d463e14a918ea33b066c0cf8beca33701ac0368bf6a32f01c40bf915a8f531ea414a8057232e086a8ccc4c502191ffe162821a8f531bc414a8071232a09c464386dd002600a48cd80a3016e06440dc809501220fdc1fc815b189a00948b7806d23322fe46388c6901ba114427a862107ca1ea409d47458ffe1d128cdc2950dbe0c8c1628c5ea3330a5436f919906460b141688be0a33306d45ef5197858a0aaa8cac6df03da091a643c31d190e464636f82c506350c7618e8c351896088c5d0431da3220c741338c78a32705ec8bb5191863a462c8be8c27232206d45f7811f1741464618e917b2315463e36f831ea31b208c3a1518b8de21b7c139827700ea0a448c4514d814645328c4c1e9048d461e1fc86dd21f2108420e8ca7193a32cc19983a10e2232e48c2c45d0a9d460e41087928e231104029819f013a1cc439a87110e2e1ed43cb84750a720e1a8c0c74322ff208c399517d835645ee36f917985160c7a3d4c7450ffe1ea28bbc6df0dba45d60398154a2bb45740af8071177945ce36f917183560c7a8b7c1b1228d043e073810e863b0c7436f831f01460a6c63c516d8dbe458e03a9162a1cf10741f9475780ee439a38cc7190ead45ae41b916990521fd28b3c2c7021d4596066829ea2bf1b7c36e915ea2c70a44121516180e6457e0768158a2bb056c0ae815f17a62ef48adc03f0121456636e844d0892455e65390f9195d455636f831aa2a7015c14a81e70435454602b829503ce08728a7c83b100f19ac390c721100d4536052831ea1531a6438390a90d6d452e1838706a29314fc50c51478dbe1b748a2c07302b1450e230854ea1571a64855431d851631e218dc31d016a0c6a8a0c36b227f14c425a513d83de1a4289dc4e72273183c36951378a3e070c2b251358efe0ca2899c085087544c6409912f8e4a20cc896c6990e111c7e40b871f0f060c9a88dc1b922360c7a895c6af05ba1b5a894c6a10e11449e875802aa24b1c943bf51238efe448639288332239447e0f48041040d447635287088edf20d43b7511b8172153288cc1b90641445e05c8320a22b042c160474185ba0ab2391c7230e81444e02282068f8f20d43e351118e3e1dcc16047bd906a1ef217ac6df05e9443e29a8085039a062a886c6ab09a2042c264510b838e0cba884c28f0481441e298864506ee10c2882c4e50e1a1b4a881c7050cd220cc41a8800891f205c40c87d6890b1214053848ea203172c37c84b4a1ff07a417c50fd85ea0be403a81e90522090287dc52d03a516261a48588a1f301dc22d834907ed43de386861c85f31b7c17c50f5814e02dc0e84799874e364a1cac05907291cf63cc87ff0e7943ce2f285ed0d2143c605680b3005543be34a85bb21db1bb43f18819105543ae0f58690a1d3016422d8394a1cf11741fb50e580b21b4c356839ca1c714b421b46d98d5a1b62870c53b0acd0766296843a83a7076405181d2a1bf13a436d50dd8c921bea86dc61d0c2e1ab436b86ef0d21436606882a2a1af0a34332458980ee116c1f745818b12160437d50d58aee15bc37d50d388ae1234051854aa1a32e4c27a8b98a19b01dc1a190cc8a93115402c83b906820e5a2a2c549016e1512867c1ad0af2115c2a550cd8832114c1f750cb8dda0c9c41388290f01432610281fd0055431e29a86faa18b13e437687c7218720d441250c18526090a85fc1ed047d42f634986b90b6a42ee40a87e190521f8285cc5190c86094c85bc6ed0ed2202441650b58c9242ce29686faa16314641ee84fea15f145c27d448381d603c40c4447b88f6120c05d50ad8d261a64304864d21571ae438390a99026429e41a88328d771a4c34e84d70d7542960788152a1471a3c34486050bfe0a5c10d50a18d261a7c35d509f8932126c015509d8c7a19ba84dc2a706120bec17450998a2e14e424984f8a12f18f41295095841e089235bc6930d6d424e23784731625) (ReplayFast.packedGroup 6 0x1b7408281b5035211440c8804d00d6027439988230e861d7c3d2816307ee0cc487c873510221e5c3c68c0f184230741d491a88f1b04140d480a90dba02dc0da845103220134035809d0e66208c3a1875f0f4a058c1f983f921f21cc441087b50e06323c645855d075211d20b1c06b08a2064436e86df0f1a1c0c61e921116de323427a8621156208cc1f283e705c60b9c37e81628f1b1b7436f878d18312da63108ab08f2704140d481b5250e47f405a86dd0dbe031405f80c717e230646128c27182a2e8c610924b21ce30443c6cc1f05ca188427a8ab0820b041405a80a90dbe2f6c3c68bdd048e07a41118bd88f1b041405b80b522aa04145ed827b250e2fb492d927123fa2f540358b69032202d402686dd0dbe1e345f484f50c422ac437e870305c60b9c5f1917317ae031404e873310461d0c3af87a504660f941f381638c86001c19e833f2186058c09d478d816e02a402686dd21f20fcc1fb8be707f20cc41a185dd17ca00c41d283890f2620843c68358a50f04148fe86850dbe06e40db82db17c62f545ed822317be2f649208bdd05ca49fc5f79287041e19645225287820a06dc5ed8bdf24fe47f45ea81b917c6088c5ec924117ba0b94938806b050206b45eb80c5032201349438bef0dba1a2c34286df046e2b043af8609104643e43998be908960272943c1b7020a49fc3288beea4e302d405486df03b607841238bdca4cb18846284105820a047c05180b524e245cc9325271814602d41518c609477040425d480f9052203c3414105a4e2047c0828685060e0b6c51d9287014602d41518c70a5130784172824904614a1e0d680a3016a49961518c1494770ae4932830b0dbe14fc51d5285861e28ea941c30f24c949c605a80b724e2047c60781ad188e02d48b992818e0630f293fc0b7016a198a908c0b501521b7c0ed81e1242149f62a88544a4f700b40af807ca4f3316c9208c34a4ef1bcc377806d00d201bc6088ba918aa479c87384c50b22315c2ae8904a4eb09f463045fb8bf6199a939c621195949c63318c4aa4df0a1462d526d874a0e22935c5d5043949a605b80b50bd6199a8fed1fd24be069c08f8c14a4cf11448ac52658dba1b7c1858a3ca4c7028c15152618e06316a606cc112482303292fc0a3016a0a8a8fed15f03622f8c05a91fca4bb092414d525b8dba11242268be921f22f9a92cc0e7055930a636f8c29189a462603a9188a4a34944605524183d2490292bc0b909194956381866aa4a701540db8110a4a30b9462d478f90221e3a927c77d0f39493606682a2a49701c436f825d048549261468662a37b46f404e52478e6602728c0c2e5013a460409c5245989a0b94630524380ea4652920c6df00ea096c122523f8a2e124c29c84faa31703448c5523d8dbe48ee0d89178a317457c342917d24660b6a5dfc06d04611d6e89a8bc10eb6462c5df5235a43e089490c881aa317457c03986850de2069c8c9918b05b64654139922981a248ca90fc693243d055603986f30dba1b7c144829b014603340aa920ba28e03a40c7475ba4162f048af8073226a1b7436f875b177e06f40d3815502f20ab416e8a35245a1e0c40c8759245148b6180832e8eb71a4c9058bc122be01cc89a86dd0dbe2efc0d3815502f2487c40d88090eb648a6342822504120b6c8be8bc7978e046c5ef521585f60c2c193520b83ea2f0403986dd0dbe2efc0d3815502f20ac2904c287048d465636f922897f720dc3bbc8290eed2efe5e0915f226a1a1436f8bbf05ae0b640d88bc3852a0c7a5dfcbc1226a457c03986dd0d0a1bc436f8bc3024a047c5df921517f62f7a5e1d15f00e61b7434286f10dbe30545eb811b178647bc5fdd1ff01d20b6c0ac82890146465414d82a904e92f065fc8b7d245a2f0489a923524162fec342920897f744d41658bfaa41748d45ea920b023e0a2486c8bf0a4731eec91bc77d0e5d48d636f917d05162fc418f81b5023e2f52904c2d517ea088c904523385120a8a917c0cd04ce0a6a8e2c071019a099c8e2522d96fa48b49178bf2a463205c3c1522f81ea1bcc08d812517aa2fc40d48bf901a2073c0c68267054948b607a922b83ea0ac2914c1ed051e091a8fed15f23f9489e5f6870317dd4896144821aa4471ae4910c6ed102a20a4413521990121d6a904c2a917e547f605b81b317da1c0c8aac66317dd44d6904913522aa485c5fe92190dbe231c8fe521f8d321ae290ec60b0c01486e41b87c990521f228fec6dd0dbe03a48f78157242e05e460c811f171544d68fe86df06362ff403992170dba44d464881b302b203a490ccbc902362e2a89ac6dd14ea14fc53547758eea20d489a48179032205a90bcbfd22be2f8a8c5d17d231548565ea91ef177d484e3e187db107948461238c50a4131b7c1859208a41f302c906c703180d482e5fa8bfd0d0a1b7c5ea82db05720c2c52251fd85f647f4892c327224a1dd2904c30f1489481e351853d0e114816646844b1929480e03986df048a090c01280b5228d48060d39192a2bf06bc8af51ff80e61b7436f80e902fa055a8fec2a706260baa8cbc0cb232d47ee22c8662a3f32fdc3108c02a1a343445be5149a292288a8fbc4650cc5466622c80ba8fff013c62c8c530ffe068c8cc51eda3da0c8a8fac6df036a0b1c19151f383620c7a8f8c2990cc547be074916ea2b7)) (q (ReplayFast.packedGroup 6 0xb44612811f250d4aae00b8463194a0ea419b80ad087e031c035804d033a114462c827d013a1cd4408879724df0e24388c5d50cc1114636f919508a1005e3888017051a09e405c80ab09ea067c03586dd24de43e41f990e708320fdc198929f0cbe175463392a9809a113438b929ca53f02fc5d6529d809a1e5c1c483a518c549be1468c688e23005c1468279017202ac27a86dd18d243e41f983f707f20cc4635871118cd005e8fd8663002e49bc27a86f30dde1b7c231845f193e323494e9287098a14ec552859122fa31a2937d1fb24dd4a6636f8075048e006c954526fa54a49bc13e92ab09ea067c00b806b009a4a1c65480dd018e110c04e87310e661cd4410882310221ed43a1875f0f2e04e43318ca90886031c05680b3014e118c64f83a924d64a7c118526f89ea1b74937929900ee117c00e83f6a55747ec95552a98de21b7c03a8243048e02ec0f492a8a557015400b929904fa4a94331806b09ea32a4063819f009a110c04e873510221e5c39988230ebe1d0c39888210f6a015400080ad014e118c64f83a924d608c494f813901ae0442935c04d03b600240f0838924d6310a94fc15b0de61bc4124929f0122025c0218430a53f32a42218bb500f614ec23a529989ea49bc953929f23cd49be36f8c5500ea465494c4017802e49bc14c92ab192149be00086df25560c7c6484017802e49bc14692b385323182958d1bd00f94abe00e80baa4df4a9400b84f500021b7c6468c1b85320c7a00bc4f50dba1b7c172926f0036005c00e80b10166091c60d52ada3ea320a955c6df05ca316403a9195052611461238451188d4a9622f8662a53b323414c91f518f549be27a86df05ca4a749378075232a0a4c12381e9254e4a92954c0cf04ed4a9e36f80750526091c01486dd08be0fda952d29718854a7617284f5026a04dc0358001009a1b7422692a5253a11a4069845925463154946807707e602fc01680bb07f201fc13c91bca53b13d400086f30dba1bc494d807708be0fcc1fb83f900520cc41a1843b253a032c38880bb0526315a952c44d09ea01ac02686dd253e11a422c92a318aa3044946807707e6031401683f9237e09e433152a388b24a861498662a53f13d400086f30dba1bc436f929b00ee117c1f983f707f200a41988343087601e494e8711251a0a4c123471180d6031c1d48710a53b1b7c13c80bb048e0334626529b8dbe315403a919505264a661238c4303d24a5e1118c2ea52b32e42628beea5272ee48738cb0a5232ef48738cb2a51f47346574bb19922323c5d784f517614a3662c8ba918ae13d48738c54a3ab329c60e8be5088a057c8ea528ba322313a939c70324e545766138c9522ba0b94124813f000a08c239bc737013947363818cac96e7146c172862109ea13dc1ef8235046e0f8c5b986ff060a4732943cbed09ea2fa2940cca70e06329293dd27b04fa09fc64585fb192949ee9218c5118a617ec8aa5227a2aa489a8abc6dd22ad49c636e8c8b192243e427a8c8ca4df479c27a8c58a44f314413f8c9499370fdc64d834319112fce8cd8bf3027e03749134bf3a4a20b945f9526d97e6316a934cc1102ba2f1292ec3f908e9000692f8000a4b7028c908c0b5053547f6026809d0e6a20443cb873310461d7c1d283330712175410e81db24ba08c28f2c013043947360f281e30c86430a8dcc4c517d146a63ad919fa3f2302a8acc62107cd455613e926e99371cd44088797066200a402683a524d60e2260dc3f718a900060008c1b18c21ea49348c74987f057c4be4c31860a430a1efc27d05ca001c004813f07be08da60dcc75000249a463c8c1b182a1c0c63881b7023e2f7a60dc1ad17ff1c0c6384bf38e0631625f8d0f919592f968dc8ca7088e32ba5ebc73101392ec68738c8c800302dc05a866300011e4e63a85e918cd06461728aaa820b43e46454001820a06d4000805d80ba0a0c1428c3c80bb312c1408c9480031e4c08281a9036a4a1c05a80a90dbe01746258c27192a32e40008c5b048e07a41118c34800347f4605806b032201348ac809d0e66208c3af8743016e028c05486dd05ca0784118824922ba04e409e8007000213d465790f907e60fdc65383f9068646fc64e8bbd074a439c3888cb280bb1e4c08281b5250e47f436e805d188e32446038bb118b20b945eb844b089e2f8e8cf8cac97af2ec462c81e123fa301c0358191016e02a402686dd013a1ccc39a882310221d7c3cb82370c4232b487c83f7194a0cc41a185dd24da326a5d8c0b501521b7c123845183d2088c618405d820a06d4228805d250202d43c6c2231851017622891fd00ba2fe2228c4510f2647f40c880b70152013436e878d0eb62fd45d8919b17ee47e404e862121f20fdc39a91cd18020cc41a1881117fe1e5c9364bb1a3fa49041118bf28f1b04140d481b50f1a1c0c60c478d88a21e4c0c8804d00d6027402e873110421c9c08281b50e0601ac05a80a90dbe3144121924b049249ec5d741638e06314202ec4510f260644026806b013a1cd440887970e66208c3d2875f0e861cc44108727020a06a40da80b701521b740b190f907e60fdc1fc83310f1a0d0c23490e717ae2ec402e8bb302be47925d8c06b187e2e9c018815f00fd0176035804d0bba0e2402e83a5237e2ec25ebc04d181e307460d8bd58bba49b23c6c0a9016e) (q (ReplayFast.packedGroup 6 0x8dc2a781e108ca312a963c0010dba153c93ec45708ca32ca93cc6dd075249f423a4ba5802e49e45d252b587b2479c2278c5b254a0a3462652798dba00048c24ba5802e00049498ba523822f925d2d279050a067400b806b0002013436e809d0e6a20443cb8ba52486315495a92c1a5824b1600091aaa583490c22b8c57185f194c9434ba5a4f20a140ce8017257200bc5d2801700021b748a18c66974b0a140ce813398d201ac0998c3887b702e42a74133809a027439a88110f2e000436e85dd250e153c22b8c6a805f01d4035804d013a005c00086df050e490463e8243048e09240ed81332382327c39988230e261cc4410872700d601346168bb3005e0f6a099c06b009a027439988230e261cc44108727174a00bc1118c43174e0cdc0994ba58e66208c389873110421c9c035804d185e2e9419b802d026704cc03e52b9850a01ac0ce804d013a1cd4408879700021b7462a8c37255e4ad68a18c52a55f000436e85dd250e315c954c4570a9d49e600b929318f2465662d8075232a312c1119278a53b0a5c331529388ca22fc9508c4ca497309464f8c53087e4a8c6504c25888e110462a92a319512dce1408c38917f1194924471781ba0ae48d04017802e1c5c5b98c25022a2f546484115917e01ac0ce82e5022922fe05f80c72525045663886dd21f232e4652844f04fe013404e873510221e5c3aa811500ae1ccc411875f00020a248c38cb1117e4aac2ea821d03b6196411b48bf84fe00243288236822b32e413f8ca50002013434586850dbe311c30481e10bba084445f82b5057204545f64c258e2e2dcc62c8c7100ee0a1c2284b73802e1c5c65c8cad16e6031405f8c2518e22ee48be8c9118fa316431082e52452031c6588cb92496194c34586850dbe2b04031860107822a4a925cc4719721a2c34286df194a47d6304917b8bba2b0263ec28724952dce38b8cad16e6324438b8bd598e22ec6000917a96e7005c38b8cb9089601ac026819d050a027439988230e861d7c3d28bb12486316431082e516e608dc00281389763005c38b8cb9089601ac0ce804d050a027439988230ebe311c5d88c590c420b940f0823697631c5c00b8cb9089601ac0ce804d050a027463880750e66208c389873110421c9c38b806b009a1b7c143924b0486091c5dc824903b600b41edd2b700fa0f6c099c13300151c5e00b8001256a1c5c5ea91f518fa031405f80c717620a5494e87a898fb1c5c00b92b517aa47d463e929f8f52318263ec01724ce01ac0cf8717256a2f548fa8c4f04fe013404e873510221e5c39888210f6a00041449187258a323c8c88c7ca3eb067c03591f505124ae2946d25d07e930d605382a297ab4ad400b8c35251a2f5405f80c717620a2c94f4bd5802e4ad461a928d189e01dc36e80b907ee0d0c198827921f2499c0cf806b009a027439a88110f2e2f541458c67255249c62ee8c3897ab005c627804d24e230f45ea8c88a51b01dc36e80b907ee0d0c198827921f2499c0cf806b009a4a3404e80bf018e1c0c948528d8e061cd4408879724ce01346538c9d074a14fc1c34c35a56a00049468c35018a02fc0638bb1253e4a768c3917d184130d638b8017251a313c13f86dd256a43e4933819f00d6013404e87310e6a208440887b52582319c3aa879700ee1b7461a92af219a114c1fb83310ca64a72960c01724ce01ac0cf8717251a313c13f804d013a1cd440887550f2e1cc441087b50dba4ad487c8001230e4b04962c6dd21f2000436f8c3525870c7c64552c1a55e328295fc0010dbe4af618f8c3ca5770ad4191518780ee1b748c352af84fe000402686df188a323c0f085dd06460ad4108528d802e4ad438b819f00d647d638191f4a4c30d0c066843aa3eb47d405f80c7252147d613e9267009a02743988735104220443da879718f21b7487c8ca700ee499c0008c351966461e22980d5192b4abc1fb4c35809a0ea403b86dd0a7e14ec1c3847506620fe41fa471780021b7c61a871724862f0c6284717986a1c5c64a8291050e318264ac717002e30d462792b500021b7c9468c95063e017264ac6dd00ee1b7c123802907ea0fe40f4824304921a1487c868b0c12499c0cf806b009a027439888210e4e4adc8c3808f0ca2194c8dd8135139d313e6438c948e2f30d436e92b521f2005c933819f00d6013462d8c3718a20a0c8fa928d0e2e313a8facc3518a20a2c6264c4f8e76000436f8323056a1ffc5ee91f5189d30d661a9261050e4aea94fd29f21ce31aa95dc01725731c0c63c5261802e498261ad2b5002e4a3461a924324c14a3603b80010dbe02f405f80c7251a091c00d80bb08a631ac9258bb6986b005c183805d256a499c0cf806b009a027439888210e4e1c0c61a52b7805a02028c3cba704462e9261ac07700d6000436e86df18b6090c1238249005207a41fa8c3507f2461c017808117794ad627a92b5256e32341458c68a56f13d400b926ea56b005c27a80010dbe49bc956c31f191949be3818cae802f005c93792ad254949be00b92ad23f6005c93792ad851a31c2937d26f0cc54a1e21f804d066e4a1a955c04d250f0ea41c4526f802e32b465880ad08c632949558c9108a2316493792ad233949be36f800106460ea400b8cad066e10fc026926f195a10fc063806b009a1e5c4088735013a09ec6388c4722fa) (ReplayFast.packedGroup 6 0x15740c84385802e01ac36e8007066e0e1409d8c1f03862d02233c381070e0e2c1988337046a474465740638702005c36e868b0d0a018c6488c3d033e119c607cc4f17b718245ecc5dd0ca22d32233c0b90882005c035804d08be323419b84670f3b1c4494344678f2a1e5c41188110f4a1cd41f0809d080209ec5d78c7d18a1018e1d48441070211a40358001009a06743ce805d08ce027439887331042208c3da8743181e2f6403180b3015a1b740888c15004e154494640638166005c000806297b301ac0ce804d013a1ccc4118743017202b400b813117e6114492084c517b2088c5ed4c0f8e6a20443cb873310461d0c39888210f6a067405380ad0752110400b806b0002013436e838707160cc400383f5027e04ec1fc82e502b611d48ca8551038617740e88c0e8f3b067405c80b3015a11040358001009a1b7c3ce8c11013a09f41408c47186e13141238bdb004a044260ac0a703ad1e7622f819d017202b41d4844100d6013436f8c15013a09f4140929b186e0cdc63e8243070e2e9c124879d080248dc95b4c15809a1ccc39a882310221d0c3cb802f070d304622f80b908821ccc39a882310221d0c3cb802f0e224aaa5d1c0b300c704440ce80b9015a01ac36f802501ae039c123813f02760b94934402f833a005c0358007066e04fc172929a802f000436f801700c600bc06280c7174645e46084ba5a3e2313a017c0170dba0004017854e97471b7464790cf18312db69598662958304c436f819323a6306454ec2d106451ca636e90cf22fa323a11ac6dd026701dc1fb402f800202e436f8063002e1184961800101721b7c031801708ae00bc18f8c8e805f018c00b8465005e4a7c09941378ca646ea017c063002e1174099802f191a464463d402f826e018c00b8465189e00bc13f80a7017201ac36f8621046a194c56042358baa4a1c3ca829f104609243af8234826f005c22e80b900c6000436f92ad087a01ac031801708ca313c017827f009a04dc04e873510221e5c617413380c6005c017845d0172000436f8133255a005c232868508c21a2c3048063189e02e400086df0c422b042ee92bc8267018c00b8465189e00bc13f845d087a02e40358001009a1b7c09b809d0e6a20443cb8755257e07842ee928704224aec646402f802e1194031802f0266490c3d48c508267005c232802f00c6313c22e8461087a1a2c3428609026604dc93891ba826704cc1edc283187100be031802f24864a2c628402f80c6005c2328c4f08ba118422b843d00d6013434586850c120f6c5b68729005e31f46288c3722fa0a0c95791eb0e3900be0318baf005e45f40c98ba28e531bcc3788079080210dc36f8a9f0cb22a721edc063002e10f405c806b00021b7c09b81350e520f6c0178c7d063e3142017c063002e1194627845d087a2ea40178ba68e53018c00b8465189e117421e8c55188600be141802e87b700b4200807f0e52208c3db927880c7005c00086dd07b603140638063174a433c8e08c1c975b0ae43108a44974b14dc8e34b6b88ae11846504063802e0f6c06280bf018e30540388c11175a0b9405e80010dba1a2c34286df0702018c2a58c3f24922e94948860921ce0fcc6108c45084215d42ee8b6b079e2a4261fc057051202ea031c01708ba018a60ac6dd176e433c5d14ba587021b7434586850dbe49243048ba5219e307c6138c0f0c4245ea5d2cca9196618845d24c118dba30548678c6a975b1b7404d90cf182231f45d1409b976e31f462b406387b6031c05f809b002e013422b927d195231ac5db833718fa315c0f188230f2a018c329838883c71d0c3af87a503c52e961c0868b0d0a1b7c8fa8c4496cf01dc36e845d07ee0d0c000854b07e60b949248c6b21ce433c23e8b6696d70eac1d28c9896cf1bcc098818b0dbe318c5d68c15074a30fa1edc6dd002e00048c283da8f270ebc23a45fb80ee1b741fb8343003a0fcc3788289230e02ec06681d887b7005c00086dd07b610f42a744f3852e17ea1edcba504fa067400b806b0002013436e809d0e66208c3a1875f0f4a0f6c27981e32286327a279c3db09e51c5e144866289e71b7400b800109e6153a2edc7930cbd13de0ce806b0e2d13ce2308465194d0f6e00b80010dba153c5d2827d00d60674026809d0e66208c3a1875f0f4a0f6c0f185db00ae1cd4408879705ca005c05c845719520ea49358231049231a40f2c0a701720a7a0f1c2e504fa067403586df09ee13cc1ef862107c608dc463823507f2190c00281df03ca078c12486ff0272056c182807b21862d9c5b580410131176e1ed864d07022e9413e806b033a013404e873310461e943af874305ca1a2c34286090bb62db68e891ba8bb7193434283810d161824172827d033a01ac36f84f709e60f7c31083e3046e2b0411a8643000a07840f281e30bb604e45b68c3087b7005c96383db195e119494e43db802e000436e83db23c94b1e96392c918d11fd63fa8829259720dc38252c7802e4b2c14491e523ee32ba8f2c057174a09f4035819d009a027439a88110f2e1ccc411875f0e6220843da82e5002e000436e86df258e4a1c93c85d507f20f7420091e5118e08d42a78249014e119404a8bbca597005c96488bf195d4b265d2827d00d60674026809d0e66208c3af873110421ed41728017258e000436e927907ba)))) (q (q (ReplayFast.packedGroup 6 0xb9e36e86df155614f455142e38c42304455883e5067a0cfc17382e30dfa0ff41ff90c2975f19445584ba7a486316422e873510221e5c9219195258231525d1c703232911461f08521000a03940718c310461059e0ce819f192104160539233000500be388873510221e5c39988230e864a1c955802f1919000e5d8800280c71a4c8554003802e1b740318003087a492490284510209000e0018063191e000436e8167255232420b3c00300c6323c06a8b6f187a005c0358001009a1b7436f819f02ce492402e8c4f013a1ccc41187430ebe1e942288c8b00b243e464685d901760a1c62881e10c424564558823307ca001c19e833f05ce0b8c37e86430276264629090c28bb31b7403a9265124911466278c3d0dba1a2c342838117b5059e0018063191e30f400b86dd0d161a1422a8459181e322a031c0010dba018c21e854f02cd0f7e36e843d0002152c00b81310de62f94650807707e6439c86690cf0ae211f40c58c9723aa328c1d8899082cf1b740b392671972113c2258bf12501059e21e924880c7018c00192c5002e1b74345868508ae1184232927d16d62f6c622406380c649245f9819d00d6013400180632492017404e80170dba1b7c0b3838121f20f7c22882e524e62ac2228c05900021c0c6588c5901aa0f9a1efc19d00d6013404e873310461e943af8743002e1b7436f8cb3232a455c06a82e503c20f7c1f088bb027a08c41fc807b02b6092404b8bbc82cf017400180170dba1a2c342860925022f6439988230ebe1d0c0ce801700d61b7436f8cb916ea32cc8ca80d505ca0784558813d027e08c4557870122ba036c07280e304920c1431b85d921862f4c0b391971779018e001806300ba1144940845519621c0c65944518d161a141c0860917e60674035804d013a1cd44088755017202b400b86dd0dbe11442ee8aaf05ca0c4c3818c59235e0842228c19d00d6013404e873310461e943af8743002e1b7436f8cb916ea32cc8ca845324de0b940f083df156204f409f823107c2187c31187010a4203940718c3080c702e40ce8003002e01ac000804d08be11642318ca9196231146508281013a1ccc39a882310221d0c3cb8711235a2fac86c8ba2800711440318c3d0006000436e854f002e01ac230846508ba322c6278c8d0bba0cdc9438c110f2a1cc641187a480c7018c228c43d0882111421f924922ad018e00180010dba018c2a743e780ea0a1c05d438580ee0fca031c19d0006005c035804d08c2119422e805d013a1cc4399882110461ed43d280631882310c6258337174e49e2031c06b033a013404e873310461e943af87430d0a119434584610c121174059801700c6327c1f3838507c1018e035819d009a027439988230e86005c00086dd0dbe018c172813f155e035c06e85dd02222fba031c06b033a013404e873510221e5c8ca92b90bba49049439296800711a400b806b009a1b74031800308ce11446488c3d1916067c87c8c8d24920174627809d0e66208c3a187a5181a3042233c6dd088610fc5f144518006018c924805d25022fcc035819d009a027436e90f90e66208c3d28743033a005c0358baf08ce0b9409e815b17720004228819088cf1b7487c873310461e9400b806b08ce46525d7c73310461d0c0ce801700d60004003813f0276088c172815b232a2ecc228c0d1039d000e031801700d6013436e80ad017210f42288c9116de322c0cf90f908c6323402e8c4f013a1cc4399882110461c9c3a1875f0f4a3044001800700120cf419f813f02760bfc5d78c5105ce188411983e50dfa190c1fe90c2975f1b7c63e8243175e09242008080982345641f08c51080231f45d74c0d8dba43e4646801700d61bcc3788331000e0cd409d8c890446056c6498c2b077a171c02491c5086e0dfa5dcd1592399119e3818cad18b20f8463e840117711146031804d002e119c21e806b033a017404e928108a22fce62387031895114636e90f90e66208c3d28bf308a21ccc41187a50e86067421e80a7015a005c0359157232a0f8417283f907f6100409e8c9d177a056c021809288a310f405c80ad002e01ac3818451195a456462c4bf38e66208c3a1819d014e005c0358001000e04fc09d822305ca056c8ca81cf176711a437986dd0dde164460681c30ca22d0a233c19d087a02e4056806b0dbe117c2318c9f18820a0404e87310e66208441187270e861d7c3d283e707c2000c1ef8c5318fa090c5d9824901010f9e14080a7015a01ac1fc83fb0802325c5d98c7d0086314c9448094870b067403583df18a6088c9208c2c80c7005c36e868b0d0a0e0403192490c120e1461e8bd9189d0e16031924900ba0ea4220801700d604c4000804d0dba067404e87330e6a208c40887430f2e119c1c280d107ce01dc1fb801d004e02ec143811117e50f9e39a88110f2e1ccc41187a50702110400b806b07ce4aac60891d10bba0f845d3d159080230dc63e8ba69823110400b83e70e66208c3d283a900d61b7436f8cb9195e465425f83e105ca32d41fd8cbb15160f2464e43e7866e4a3a1c2c04d08820ea41c092490e6a20443cb84670e66208c3d28743033a1a1434586090dba06441c2807707ee0cc432992aa870b11a437786f30b2211041c0801700d60e1495591d10c9e0f9a0c8c4690dde1bcc2c880170dba1b7c65c8c27232a) (q (ReplayFast.packedGroup 6 0x1c74943402f9016005e3c58789065d000e02f8003002e04fc0828017000604fc0018c61022a005c000802f18ce038c2248162805f005c0178003088e11346348b6718e1045600b8003022a04fa0c8c6dd17c504fe8d28c78822b005c08a813f23ce11249498c58827f4ad46124115887a4a82072d0f90c11005e0178003002e000436e8c6b01ca045463c813f18ce038c22a8191189a188463a83c100ca2b820c8c291253104fe3d48c3918f21b7434586850de21b7c1c085dd0c122d345578223027e08ac310822d18d2287c8738272827f31341488c28822b0394082c307005e000c635864d08b22e92072c00301ca00bc635810508ae4b12072c00318c206740178c6b25460394626402f800600bc220843f01c71b748d1402f805e000c07181150f520c74633819100d600040268c39027e02740cf8163a38231c209fc73310461e9409f8c4d05221e3209fc6dd21f231a400b806b0c4245641f2833508de318c63a83bd15c1045600180e3005e31846338c79022a4b145ff4115800611845ff40e3805e000c63384630bb500be00180170dba1a2c3428381005e038c3d4831d0c122f6461c40e3800600bc07180010dba153c082cc6117fe31e2017c0e323e2000c071929d005e06745b6402f805e0396035804d000649d404e873310461d0c115801700021b7436f9245116e04fc06b80dd02222f7a017c00318c231349538293005d038e001801701ca490c07187a90dba1b7c9228baf18f1038e07280b900021b7c23280e302ce2a748ce40e388be1194072924301720ea400180170002013436e86df01c60c8c15a82c505a2041408a8163164e08bc5514115875201ac026809d0e6a20443cb873b067e320c08a91b882c731c42628bde820b0e0462c8c5517ba0cdc3ff84c50e7e493c1c340e388be02e4001806b009a038c072924300063132072c3810006005c36e868b0d0a03943048163033a067c6278c3918e204142ee845d169a18846344163800603940c880b900d6000402686df013a058c39a88110eaa08c4191831d056a478c61c4231800603940b1822b002e0e04342868b0c121b7436f8c39248a31e42ee8aae832301741ed831c82c7000c08240e580061194072819f18e1039600080b90dbe0c7c072411580d6013404e873510221e5c3ce410581721e3461c40e588be02e40018c61005f000c035804d16e600ba071d275005f00bc04e4003802e000436e800300ae490c14480e3087a039408a866324ce058c627844b020a035405d865b1249058e933801700020b8c8e083de822b039421e82890702111c2268105230e49245f241058dba32c465485fb0a95039621e86dd0882111421f846722ae152c27985fb193d038e001828900020414071819d158245f4394816681c7000c14480010dbe0c7c071810500060a249218057002e0004072866303222da408a81628323323c62780d5230e176405d41158dba1b7c08a416382c6316a072cb6b01ca0644118870305c508c66478455191506460728cb308aa329a072c45908c63282071c0030512005c00086dd0dbe038c19182b501ca492464382e70322153c5ea40e581c6000c00082890dbe0c8c16882b522fa0414921801700d601340728c8705ce06445ea845708ba315c654827f04610b9e071800300020a2436f832305a20414921801700d601345f58bdd230e09fc5f48231813a0ffc3988732832301ac36e80dd098a2c9c32e91a081cb01ac37986dd0dde119422c813d0b22315c5f582e701ba1314593822f2341038e08280030512490c00b806b000201340718663244e027439988230f4a03945ed800305120414071866300ae005c00086dd0dbe2e8c08ac2e511761c0c05d80d51965038e0828003248601ac02680e3027a489c04e8115191e115c64841158e66208c3d28105027a000c921801700d62e9c08a845708ba49f41ff8ca8827b119422c8cb081c7041400182892486005c0358001009a0644913809d0e66208c3d280e301cb31446478c4f230e0ffc64640e380d6013404e873310461e943af8743014e0414001828900ae005c36e86df17460b9455891fd027e04f43818701193a001c00280e501c62dd465990cd046249bc18286370c4626441f0419180d61b7436f845f08b232a46478b7118ae0cdc13e82e5013a2ac4399861f0c461c0441187430ebe1e9409f845102790416001828900021b740828191033a2b048be854f02cd06460c8800300020a2436f832305a246448be86fc8323041400180010e2e064494e8b691922470464545d98bb232325b4d243002e000436e854f05c71b7436f8ca518b232e487c82e516d232b20c8c06b009a041400182890e2e49ec04e873310461e9492180170dba1b7c5d9819116de31446278c8b21f20b8c6464717820a000c921801700d6000402686dd17721c5c913809d0e66208c3d28bdb18a2313c64883ff0a9617ec6464bdb8e66208c3d280032486000436e854f022b005c0358cb918b204541ff8cac9773041400182892486015c00b806b009a1b745d99227013a1ccc41187a50322314462783ff191a01dc64d4191820a000c144924300ae005c09880010dba1b7c0c880d1017622ec3819250832314dc38181909767041438bc71700051bf660b8be087ff0cdc8ac433f870e001c19b810d17d10cf65a1853d164d) (ReplayFast.packedGroup 6 0x1bf600091da8cbb0d24874465b80022e62311c001172d187e0008b948bf700045c845db80022e322ecc001170515fe0008b8089e700045bf446780022dea228c00116f1112e0008b7687ff00045b243f78352043e02a810e87e7039c089c05502250f96404876887b710b42c0439d8196073a171c64904e108be324843083bf15fc0c8c5870df5056602c839c82ab06b42a7411581a61222082c53d141d02763be87aa8013000c36f828b24c60c7a001c05d020a015c00180730dba1b7c00481a702b200948c59224801304fc082828900ae000c0008b93022a2e84004819100e606cc11740098002490c5c28621089609f48af8b7b009e2dfc0cb806f05122e5404d809d0e66208c3af87a502aa0924119800903be0f8c5c08401245e2dda08ac3db067d041600180730dba1b7c08a81a702b2009408286df24110416001811522be1a1416d80011716069c8c98131226a457c082413780022e22082c0010de61bc45c18b9316f62e1415c862105c62e840828436822b04fc001915f0d0a0b6c098913522be01cc00086df17062e4c5bf8b7b0502065c15c8115174218845c28287048e00948a381b303210456037805100021b7c1468105172a026c21f809d0e6a20443aa81150422076c0f082471709045614687108007000c9218137022a0a5c33085eb181104de02e81372452000a1efc1a901750f6e14485eb0cc104de09b805c83c7079c103419f8146029c2a74137827e04dc0008b92826f000c921919b033e0f6c0ce9243244e0a2402b80010dba1b7c5d08b850896188417288c71562230c0f188230e661e5404e809b045e06dc5bd83df172200049218b8505ca04dc2f78b9c87bf112c19b86df1186000436e865307120e341cf84c321a615c45cb43db833e000c14491f6867f00045ce419f80022e2c0cf80032486041419f43bd88c613ca19fc001170a0b9419f432380ea430218ec2930ccd0b8e185832281af11843044003800601760008b868007059c09f800117260ef402e80030de61a1417182db063a06b406b924118fa062c03580010dba2e0c5bd8ba116fe2e045bb80510572112c01a815f018225e48df83dd12e9035e34282e305b6035c1ded27f00050cfe37786f30b22000436e86df21a22e645ca8b7f0aba2aaa191c6dd0dbe291451e83dd14710c7600180b72492067a06bc00101ae2e12173c00117410b8e00180b7249206dc0cf40038006059e0008b7c8007000c09fc0011715000e035813f0dbe000c03a8287048e006c121824918fa49040ce82e305ce00040b38b9285cf035422a80ba82cf00045d0844b170601440b342e38dbe000c03a8287048e006c9208c7d0486092409f806b033a2f948d880011726059c0cf822f81aa115c05d419f80022e840c8c703173104fe0008b7d000606442318001027e2e2a0c8c2870cc504fe035813f020a000c03a82870dbe090c1248c7d248208ac8d8924b00022e4c0b3c00117062e545c08b77050200d420080c302c746f4040413f827e2ff445f80e2827f22fc0b3413d861e25b206bc2e500021b7c5c18b7b175a2e82001c05f0006035c08ad19f1781035e00086dd0d161a1436f8b8317162e4c5d082e50c422ac486891c10c1245ec5c840038006492204dc00116fe03245ca405f80022e12001c0a7051a0a8a000c00300ee000436e86df0136056401383f7017204f2001c0030eb6045402f813d05220a6406b413d8dbe000418f805e8137026c08acbb100bf017c04d86dd0dbe01cc000815901d2457c5e340d798d231343108c788137000c5fc405f8006000436e86df00be2ff490b80730279017e02f80010de61b74378823101ae490c144809b045e0b8c234807707e60fdc9308c3e81af035c02f823100021b7409f809b0a9e0a1c0b181910dba1b7c039800102b203a48af80030eb6188408a41638dba1b7c039800102b203a48af819e827f000c0008c011816470490640d78462000436e854f00be08c400180010dba035c03b83f7004e451c90740d780be0e0402e823100061d6c0008be5027e026c143926d00da49cc36e86df00e600040ac80d722be000c0718bef252a312c15c91a1018a02fc0b1409b8de61b7436f809a85c7000c8d44231814e02e4151422f80061d6c0008c051816461c8fc41918e0606420cfcbef02362f4a0b1cc2723262ef209fc003241d045608a8bdc80bf017c001921717fa1b7436f8073000204f60ac80e902362f2204dc07322ee056400c80e9027e02ea02fc28d020a026c02f86628137000c00080c5017e031c6108bb72326301202fc00308ca038c231845f087a02b404d827d020a0a3400086dd0dbe04f402f8c0522be05645f580e902362f4209ec00300021b7436f8c0122be05645f380e902362f2a02fc00300021b7436f805f1806457c0ac8be901d2046c5e6409b820a026c921813c827f0334068818e827b000c5fb915f17ba1b7436f807300020564074811582362f12082c4592491026e924809b051a000c056845f08ca118c09f8105022a038c140813c813702fc063809a827b01bc21e828d0006013404e873510221e5c02f8c05027a1c448af91ad17d5041600180010dba1b7c600810518a504fe00180010dba1b7c5fa8105186d045600180010dba1b7c6018c55020b469c0ac40e3834206945f6915f180d017e388804d00de))) (q (ReplayFast.packedGroup 6 0x23dc31d841718cf1eb43b48c50915322a446f4c638e6a316e390866e98af033c04a4bd78c5e19245eb88890f3a0c0439a4c538e1a1bea628c06f00da3102454c06b00de01a4627892111521454298852b11ee24c42368c050f9a1e445f848a9989e24840378069097a12dc2488c4512161f2c3e486a30a7e1ecc3ea84d5099222a449885450a2e158c8408e1508da108447b48a98d121d2c4a6870d0dae1d2c4a6810b05ba22a2627c525092e12da3a5c74b189b205490f474b8e9624ec8b48949189718cc5e34c4782960be2622c06b00de124424b89211216310e29f85008e9701bc036874b102a45a4620c949184318c46104c25984a1bea61ec49709753096037806d0c5e309261cc20105612f2e035806917952ffe0a5818c882301ac037806918722ffc60289210a4a12ec1aa837106ee237c47b846d082130e628a85170a3a248447b849706ee12ea61bc06f00da18bc32288f7185b25245e88c1718411d2e3a5893117c71a6426e86b68e971d2c616852b17c630c61b884bc97c71a645f14c2d8d32237c61686b6985f1cd43ce862a985b134c4854c298ed21d8a3a5c69902021ae4433874b1029309e1bb85d08e971d2c375806901ea01ac3a481c102dd1d2e07a806b00d2309c3748c290e9630ae40b921e984f309c07a869300d601a43a1874f185305d46044c2786063022612c949184319443144c1f82960bd260ec30b05d930662948c0e982f1da43d64c118faa158a607c14b0a19123e24786b6981b0dc48804c098202219a603c5a70055301629d84fc97ff01ac0378491092e13fc4904bfd860e0bd25fcc291063d2fce2388bf18c7610525f7c0ff09752fb62d385a500552f3628f8bcc97d71da439d4be9892e142a5f3d23106512f960e681cb01752f8e26586b697c307d45efc10105612f6e91086b697b307a41204bd78c8a25245e3893a97a301bc0348bd0978f01bc0368bc697ab18bc037806900da1bac28e88f70c92191444489491276166c31587fd0eda095e0fb825697a7205c3fb4bd188e210525e6c06b00d20c0c5e5c1c502e52f2691f87cb102e1ada5e3c59b0c552f163c8874c978301c406580ba977b149c2884bb986820eec1ca4bb78086024a3cad1cf0f292ece297818e97632ebc7f883b11fd12ebe1d283ab1fd92eb670985dd1c0d2e9e0d780ed02a12e9632484388b27029c05286628b1b164c37b858c974703a40d3817902a12e860618037081602025cec15122ea03c42854b998352075a5cbc5830df52e560d581d6972706d40884b91837215325c6c3cb0fc92e2e06a829e8bef115c2a645f1804e03ac0ac85f10bee1a425c4c0e702212e1e276854e970b16b43484b839706046c0948ed69707389c0918e76970301c40c64b7f8a661bea5bec0e724a52dee14582a096f30d341a5869096ef01b413e918096eb16040e94b7381aa0a8a5b8c46102b12dbe02a81b501752db62bc81d687bf01541ef4b6b816a073a5b4c28b21b12d9e068848896cb03440e78ac1816a4362557c5310df52a7614582a2948b0ccc1c349918222009c1ca48c388c20e6a45fc461072922ee205807e916f14c425b483588aa0e521edc0cb07b520c62e3882f8da21872416c26d0df520ae014837e90531b442754827a1d6081a412c34102b1208e0d581ce904318e439f4819a1da16e2408c1b523b92036067842b0129202606981d08fff1bb43fcc78906511fce1a383450d211fc6020826d085e02523f7c29906411fae3a187ab0ac51f96368861a87b712341ed8488873b05fc1ce416380d2058a3c9c0c70f251f8e29b927689ef0a0427b47db80a6478a3ecc53521f51f3e36f90fc8f870004868479987661e622dbc6950b6d16e634a85b8827301ac09c408180d20202119c06d046504ee035813a8713014c1c4407d80d201f21f1c06f07c50e1e0298386871b014c1c6438b80a60e2a108c05104210436027810c87c301bc1f0407f80d201fa11bc06d046d1ae634986b88d7b1a4c35e47c18602425a2ddc6950b7516ce34a85b28b6b1a542da47bb90321fba3d9c8190f811dce40c87728eb320643ac47b190321f8a39fc8290e7d1ebe41487ae8ecb20a43b2474990521d2238ac8110e291e8e4108bd68f1720843d147898f161e223bdc78b0ef51db63c5876c8ebb1e2c3ae47518f161d423d5c7db0fb11ea63ed87ce8f4b1f6c3e147a18fb61eca3cfc7db0f411d3e3ed874e8f3b20243fc479790121fc23c8c8090f611e36404879e8efb20243f24683906a1a0a3b4c8350fe51d7e41a87ea8eb71df43dd47558efa1e42389c8230e251bb641886ec8e8720bc376473f904e1bb239dc8250dd91cd641686ec8e3720ac3764683901a1a0a005c71b00151c5638a800a8e271c4c005473380ae4892394c6ad22751c5e03a910887df01dc1f7409980e2026204ac0710129086e02b821a87e301dc1f843f580ee0fd210fc057043d087602b821c8443015c110424780ea091a11fc075047d090603a8240848701d4121471180ea42fa122c0750489143636e850c8a1f1b7428745118dba1442285c6dd0a150e5e02c8396822f015408b409380e2024a048c0710121025e03880968223015408842f78dbe0bda179c6df05e51c0603990a482a701cc0a9415180e605420abc07302ad144e36e8512873301641cc439b80b20e6a071c19d01c5) (q (ReplayFast.packedGroup 6 0x34a2935c0af24d302840eb4ce38232338a933c0af0166153493380551dc602bc059854d24ce369c05780a1023e075c7b150919f7241f42ee9090a4cf1b441e5902ca4cb483c8165263a046177481d494d929a1f4a930c30f223a494e19392518f1220fa925c1c9114549260e488d6a48b0724481524181620284151523784b60a6a919c5290df548be02c80551d62359c08f8f32a453088c7b4522784020aaa912c05700aa0b62911c2231b3d48862d18604a42f01647eb520f81660284246520d8d1e07ca904c1af0221481629984b4a3fb005400e80230052427c25c51f9887e0fec1f083590f4f1e3c3d34c15816e3052333c0a7014a199a8fbc34307dd47d689e821aa3d70d4434851e784f608428f2c04706fe12c41ea51e397ce1af28edc18b176603a48a251d5896210ea8e8c79d0f99473e08882daa39b015c10e80210175471e40a91c18fc216ca8dfc6df0df546be31f91aea37b12641bf51bb89ce45028dcc59b0b6546c62978590a35f0d5c2d951ad835631d233dc6310a7646b433f867b0fea1892643cc87053219828d6c53b0c62302427c51938b46464a8d4c6f70dea07642c184b498e318e4328859b18e218928d3c0fb056113e628b853b09f1469632785a10c49468e324808f04e50d8e1b183750055467e320830103ee0962648c30f192146760218098a33703d415951958f6220128c9c60d0b95462e0fb85baa30f11bc3344dbd80ee01cc294850e9b73461c6de83fb1b71461e20084051d914616056809f09194606010821aa2fb31ec2b24eed9b8a0934776517b88fa16528bbd0a70e0d457629a8436a2b31a6488a515780e201d4855c647215544ee27184b4a26b01c403985330202063288ac6932445444638d88170d7944261ee84f8a203134429c8edea1fb01dc039852521f51aae3559114a1f7125c28850e98df2062a868c59b0b69430e3ce8778900f201c39a50c184e642fe055809f054542ae1008274a14b20cc38350978e6a4206390866c9fdb18c431e888c9cef444441c4e27803e02a408b4e158d262f6a6d6c28f03da087265dc289195932e60218094996b1bbc659c1f10d2132c634881f105f132be3e487d50ac932b60f3821c99531534051848a871717741c54ca78ab615846ce4ca583620bc40a84ca38d421c1a650c52d083e1bea64fc0d1035a02ea64ec463073508fe143825b03d208fa64dd09f18cd326631c8948992f16ec649d0bb0d7132461808328991f166c2dc4c8d88020fec6d64c8b8602432a644c66b05871c8440d409da43613ea005c09d00150af615e867d058504e60cd80dd0271320e145832098fb1e243e84c7b8f561d0a63ac075052202ea635c295043531a6024802a98cf16a4628c6b10d2131162e886450c8e0262620c1af01da045a20ac45b082930de3138c25860e304611582f298131ea441e87cd0f3a194431286790e0909ae13580cd01290a962ba850c853b0a94052829c979714d4047818e929b429c38249498b3216d249dc5e112631d7c3ef49218f5620f2485c70d10cf14ac37d47a18a5612d2208c0e902a1095e20888670606095a3a5c6510e0d095e62887fb0e9631443fd87fd0ea201ac034841110ce095c0ba80f50f42242c498852b18211d2e12b874f00d21044433806b02e61d2c0e1893092171d3c485474b8e9613944a6490b84ae10445e5886691ef0c1c903450186d612f212bc41110ce1d2c4a685210a3e146c47b89311242139424b914104ad1046208893b186e24c42978c0900de01b431c89491842166c3fb87fb0f621ea42d98355188a12d2208cc37126214bc3a5894d0e1a302412b8411124201ac03786110da6242c34284930a7e140461287cc986f1044490806b00de01b428b8c0518d21f32616c4b5183b1a3c2e54c1184ae01bc03484bd18620d541b5893b11ee18fc20b4c09882224843a5894d181213944984c09899601ac03785170a7630143e487d5039215925ebc2fb06160bb43bb878103920ca25eac4972281237e14883209183125c25a441182021d2c4a684110dce2f544988c4f09ce237c48584730d4614f488186511291104629486dd00d601b45eb86fb082206340c7814b037a23043bac2fb06161dd41764bd78c5e319c5ea8931186e2f4449d88f70d2a2f5a5eac74b129a22262728c4e88231d2c4a6806f00da1c3449884111112023c47b863b18592f1e17d8c1c88231d2c4a6870d126201a4036863d060209543b1876b0eda1f1c3d086ed0d2a104449d48a9819e122a20ac349072d095e46f874b129a095c386893108e61bdc5e384b5092e3114490890b0f92145c29d84cd1821095e45480f511be01ac0378069181224c412b85150a6214cc29288f710ce24842368c050f9a1f443c88751082a1ba40ba4257978e1d2c4a68257111212d4344868d0da61bec323861684af0c046048931178e12d412b868d12761bec5ea8c36984b1e746124c09988222241808c08988314ac5e38c6b1276191c62086fa98d7237c295806f00d231d437d862f0c9223dc4a4835718d5095e25a8c450f9a0f9412b4c75978e310634684b4981301bc034806d0c7a09543b1876918812f1e1aa8c0906ee24ec4a486330b362f1c638c5b30f621fda634c79d1881095e320806900da095a604c8a911ee31a42908c0898d711bc5e38c17082531a61aa806900de) (ReplayFast.packedGroup 6 0xaa40498d35199600f40ee800b07e23652005c0690666012c223840511d20f84083800a81c336542028cca800b0aec02c8d8d000a0aec02c8d9101bf02cc057854e800b0aec02c8d671b261b440b48d910aea3484064805519f2065402b8d41171e012c668849512261a6490f88151026429c384870505020ae422291a1236e001406f80e123c2203c2eb8210892b0aec02c83391ace05a46c885751a42364c368849503821c56080886a892b0aec02c84cb067205a46c885751a4212c46bf869d0d6e204c85387bd098e125402c80571a821c5414187048e2b016402a8cf9020e0ce402c8d9119a2032438284450e29334602c806f00d6362c2838d108e2b016402a8cf9032a015c6a08d67009646dc1548d33007a077438a42bb82d20ce415d83a5075e0d5402c805519a215c42c28ed1023e3d52668c05900ae33447d88f4b8552088c7bf42bb86720aec0b44ecd891232fe322861c857712c402c805505760ea482f8ec50aea32fa15dc2bb20ce3b242ba811f1e950aee2b885851d9a047c7a7416982d20aea303c39f09d50aee303839f016602bc15d83a90a9a49e215dc0b3015e0aec2a68da08c0f019419c8faf0c0e04247da80591b26405e1cf861c9f6b01641cf8d671b2602cc050848d1b1a11bc47886451f670aa47204faf867201647d9846909623e0415d8fae9f670ce47be8fb28577181c08482ba9f67016402b901f1f6236342588e3e9f5f363c8108e3f8552088c71f4f8180b2015c7d992891f6138fe7c083b31efd1a0e83b83b320f50cee2e382231c7d0ce603282b68577137c49b42b7816202841518cd6800f177414191b723660e34003833b0672468415d82b70d6e1a0c4094edb99c20e9c66f46078aa211cc3038edb19be3df61cf920e9db715447be84730c0e3b6c1cf80b3014212341548d349f07166c31985b49efb02cc050839f0c0e11cc2468d689db7181c1cf80b30142123476d4f498b46173276dc4731db6136c6cd4edb88e607d41cf81090962367c6ac8cef1c83187430d85a30ba133be05880a10c3a191c14f460788e60e7c3038e4119de3b6c1d284b10166028402b848d04463eba76dc0b30142016402b848d04463ec2677c607073e33bc2398edb074a0aa405980a100b212347bf4edb8c0e39041cf84b108e63b6c30382a919dd3b6e05980a1091a3df2748c5990b65390672083ab0c0e33bc239839f0166028402b848d1d1b3ed415482231f05390626d8473073e02cc0508059091a41ca303c473073e02cc0508e41091a39ea301c6070d0e180a720c473073e02cc05080591c8212347364e4188e60e7c08483a5241e39a430e80571c92171c1118e4099df11cc1cf80b3014233bc2468e5a99df11cc7468473073e02cc0508cef00b211cc1cf80b301420eac246901e9d1b0e7c02c84b1241e3342677c48d2055334680f8cc1874a405a65fc11f1e9132f62e186fa91a3016402a8e8d023638da451c6990e092106283854a82d30e7c0b447ef8c92023c21d4169821213aa0b2c30b225905760ae8cd3197a057c668415d82ba33040b28d0682bb05a40ae8cbe8e3b02bc05081d724d9042676d8cef11a21b4408480b101421c7415192168e3b02c405083a9054635421c5d28d1acd042674180af0142075c67788d10da202c4084860f05460e2c9258f22871702bc05081d700ae01541c592450392042c4518e9a8717015c02a8f1b1d0e042c93a4109815e02840eb8cef11a21b4476d805900ae01540258841249222647998f1b1a363a1c22082b9018e04240858f2f0fde3cf4141871d0715234667792671d22234408584e7252523469338cef09ce2342748d267015e02840eb8cef1d22139c9244e91816602bc02a854d1d21499e0578edb01661534933529780aa340a8c5c64123154a561d78ec4a5273a0c44c4e6580b24a4c1d483af1cc94a4e02c929199ba0e8466d526d80aa49b2947c10b19e54a361d483af202949ce31c917ca4cf016483e8edf8752369a68bc6470df533be93380af0142075c68b8cef00aa3b7c08f8f5e9a2f33bc9338da099df33bc09581231a2d3a0e35782dd2449345e05780a103ae02c402a82a31d0933be6778edb08d202bc050805900aa49cc16e81d71a2e33e467583a70ac24924451860f07a9345e05780a103ae02c409082a31a3133be05780a100ae01540eb8e8319de048468b4e8380ae0154091812b1d054a2e02c80571f214a2602c8057074e0ecc6a052878446356a76dd2671db54a0618382da9c3b33c408e8cd699ab015c02a8cd519de04a470e4cd580ae048c08e8cd49dc73b8c48184db11a13b8e26884d511ad3b6e7718edb210a02c493dcb731ff93b6e02a927b1db601540588b731d51228e451820f125d49ee02c927b098641d402c80b124fb2dcc7f9527b920649ec05780a10392075c694527b920649ec05780a100aa07240eb8e90a4f73b8c48180af0142075c0e481231ebd49e602a80590166028424690851db641d41d592778986234293ac909041e226a939c0b3015e15346b652719ad604846794ee3a4ce3b8a936ce3324da336402a926f823233ca936c0551a3638ce719811f024a3882719ce3302363a1a933c0b3015e1532759c11b1d65499608f8f389dc7499c932926701660284368926b1dc612346ce4ee39dc6047c7b14ee380aa3b8a671cd0119c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1222421c16909ca001429b81bd0a56001c1cf833a800f00143e1816900c2019437d858309ee131400344f780aa33dc0e3c3a119f9001e030806502d200143e185d90df6160c0e386cf089a066426589130d321adc40d8721179e001c0ec41c79cca337a003c6931086132c05880a1009607040e38857000e1fbc0be90a9054213dc6854bcf8d26210c002844d033205a4265804b11d211bc31d8669038e001a3e1c537016602bc02a801d00321b742338235228e13143e1890086771bd437c833b0b212e6e034816900c2019400284c509ca11342ec84cb00962e6c6728d89067e12bc1d08d9f0b061bec3178913000e1af41618668975f09ec6a3480f873e01542338cf7074233f4681857d0b061b4440745d980ca01840b4839f00b2015c6a08d3d1a7e0e846a18d450afa160c36880570bb2203e37d833b8166028476643398da2181a15bc5a30b9501860b4839f0166028402a833b056e12c40308339075238b473d84870b0a047c71d433989623392030c16906721b441cf82b70962001419d844d099602cc050805700aa012c40783a9091238a47248bcf03461314474884312261af4030863b1036001c840480f82d20adc258833b000a015466784c511d20e7c05980a1091211bc66f42b782d212c415b43b78e421e2433586e9064d0ade1cf816908a20adc5d7852d076e203c73d43b7800a0cec0b48339056e2ebc65384c506aa132c3688cd1076e1e3440d86bd122533460b483390da249041cf861d0b8e015c72182231c79329e2968451073e01544078e28975f0adc1cf920f2482393a5cbc28302c50ade19d83a9056d0cee19c8169172e016466e8e730da2015c723839f067618725cbc4b102d1240e116909a90ff194c2ef44958ca60c3c6514339892a0e7c19c813702d202cc050848d101f002c5cb456d8b0a483a24ac16900b212c466c8e590752396a19cc4ad02d106060c08d67076240520c0c3ab074635920b4c4950a5612541cf816901660284298848682d3125400280590ada33442958181067205a471f8f80867314ac0c0833907560e9c1d184b31b050ce602b833907523a320c0c0af014206040e84495800a490424a856d101e356c4818ca70a6e0e7c25f887f1dc5240e02c853700aa36346c78cf91b261564260890310ff162c36684df1225203e02c880f10fe0ecc7f7487f80b23fc224ad24100aa125469a83ab1d4e490424a8d3507563ffc0028d352482125468883ab1ca213141cf80b30142122443f8bae9a6b490402c80551d46001492084951a220e7c05980a100b239345d88ff109823fd443f84889a2312549208fdb0756485a24ac39f00b2015468881371ace33cc6b583a31aca002c24a8f7c9a2349046ad8005056e49046888d5e9a6702cc058801d046a45cc0014d1180b23554050839f0166122425f83a31aa621fe234800b055210ac13b887f01be1b34489909d0586487a677c39f1dc5334602c8cd119de39bc1d98e6c99df0eac1d48e7899a3016476d8cdc892b160424a456d80b215b466883ab075240aa668d0210766407a653c1071b460e9c6cf4577a0c20ec483d456f874a0eac83641078756041a19cc0551a4e366c67f855d03bb131448141698a6e016402a8d211b1e329c67c84c11205041e1d49086800b02c419c8169000a07742bb810707520e941d5856f19de334486c859499a30e7c1d483a5075615bc2bb8001016602c40508cd1091115be259906b0ade4192677c1dd020e05a40028577101e00041cf86fb00162eba407c3ab07523fe2083c33902d200140ee857700b2041c7c0880f07663d2c80f480f80b202c483983af20ba12cc2ca90d91fe1002e05980a10015041e0ee816906720014083856f0aee00041cf80b30162028402c8489101e2ec4668d0dd053d203e050839f016612240b48339000a0774083856f0aee10a400086fa820f15dc000839f0166028402c907907620ecc82f90750966041a2bbc0b100b2203c668857724f9334602c92411fde0ecc7f8480f81620ea41d5880f0aee49047fc480fa4f642120eec00500b207744078b8fa4823552407c80f10d749046ad480f874e49046ac45d7a262487a2b6c0591ace35ac1d38d68892b048468d41dd873e02cc05081dd09110aee6c983a31b1107760b4800503ba0aec2bb856f092a02c4050856d0df6192414f8d5a8adb15dc2b784950ada435402c80b10142192414f8d548adb02c405083a30df6192414f8d52892b02cc05791aa857710a420c8169000a077486a80b1015e1b7c18f800283bb02c402c8da11b220e9c6ce8b731ab9041e37d800b88521222002c169073e0aec00285710afa160c6b68da70cb61b446ae8cef0df5001615d800524823572002c33902d20aec002839f0aea15b42b9800b0742077408384b11ac9077602b84b11a7d041e08381dd0962176c37d41dd814200342588d890da2187432286470b8a02546988035198d041e02a81070962362467b8d1f032a032436880818882012c0ee8d4b00da09ec3d187270c3a02cc050801d001a191432385c5012a0fc46988cc71b020934200808083bb02c400d82410c8e1872083c0df0df602cc00e82350011037e02e86fa801705a42b9856d0c3e1bec15d8d691b3e1b441cf8cbf000a0aec19c8d690962360c02a8cfd00ae350c05980a1003a003406f84ed0202) (ReplayFast.packedGroup 6 0x18e464c85b50b362c6a407c3a919491e66329865115e51c5e35885a30bfd1a0e17c825b0f9d041e0838d9f0f32368a083c1070d051c4e8ca866a8d0307a41034661892e143232fc0c3088a058a303c6910fe615f62d5802a8adb0d0441a43e1866a0fec1f044f783da1c5a1c6cb8f1f210cee0d4839c8673117442042bf81da459a0d1c1b50641064632f80b90cc10366329870710721dcc3dd82bf0d02178201cc5991932194c49d40198c7e16ca005c69b0b32471c35c40078b3247043ea40058166028402a839f0672001c00c803907560ea476c848d0032001c19c800500aa00e41d5800b00770494747400b873e00e41d5805507523b641d28ecb0016119c2c0403980aa119c1cf8cff074e0e8c67e8cf7001633bc29580391a0212fc01d8c53122500ee02a84df19fd00e602a846721a9006600c8055000e0ce41cf80390752483c01d40818a6a063a01cc00700aa49046784019800e0ce4002839f003200e41d2857d0b06161402a84670df6002c0928e8a8073006402a800708ce00e419c8591073e002c4074019800e00e419c839f0032020494b86d10346001419c80070032020402a9297073e14ac23380f50df643dc060c5c705610206003833900aa0ea401dd2411d49006602a84f7074a0ea4764400d8a6212ea003c00502360ce401d8ca7000a00e408c80d901ea0204414852b0976125c19d88430aea00641d08d87098a030448083a10166028400e800d11d20fbc6c0840109ea001c687817b012500662ba80b3015e007400c8d9d1b06131448080c111d20fbc6ca84f5080a3454003817b02a50306060839f197e064219dc08110520e7c23485850b0615c4694833b0e2503663038081873e1b4406c80808077001408c8ca7000a00ec468800502360e7c653856d007602c41c648d1873e02cc050811b1a4a002c2468591105334cc27947139b3e03662b68d2a8077001408c803a809718e42dd403b86720ea41cf8ca7007200ec93588291a5500ee01d833907520e7c65380390a563344699858700960364666842f11a1036636880d90347170c30e40d99a661bea025cca70b0e0e7c295833907520074006837f01b2012c66640d99a66028400680950c8e2342025c39f003a00341bf8d33197900ee19c83a9194e001406c8033007623c465084ad073e00740068d330b0e15d4025837f197a0ea46cc8edf08021314474404b8aea030c03c8441075211a4058801b21c6192412080690162015c02590d91a7635746ab8d47175e068c19b871291e349ac668403b994e0ce401c84ad0166007411a803b18fa23c41bb86fb0d9e49ac1d490171a5523c601d88f098fb02cc00e841f07e100ee19c8ca7075202cc00e803b1a5631f41f8403b994e12b41cf8cdb0b0e31f400e80b3046a00ea66dc33919a30ea4650d2411a3131f600e80b3046a161c6504c7b98fa13ea2b5cc7b0ad5332e276854691e311bc23988f0998b141c0a947138e26491a653c0050236001408e886a979f0cbc2b58b9b8f561e1a418c645218d1c7634482da8073001401c871d023604746b5471d80720ce402a8cf307563ad201cc00501ea49b419c839f00aa00e467983a90ada3aca01cc00501ea49b419c80af0142046c38e8039098a35b42ba81d68e3b001407a926d06720e7c6b283a10ada35a201dc00d197a0dfa01cc00502360e7c07a926d0ada35a48cd8005023600ec66280690072015c69e84cb01ea49b40de8339073e02bc050804b003a00342208d6f0186171c1bf83f90e3a073c2ba84e502b635b4489807f03461af4393881f0f461e24140832c8077001407a926d026e02bc05088308073001408d80f524da04dc05780a1006600ec01c8cc51aca34bc418c4ad0fe21bec2c381d68b23160c2be86fa86730ce492092168673164419c839f00b22f3c66588311fe20ecc7f7800b194d20c61cf8ccb067216445e78cd110622e6a668cbcf00b23fd2665c59106720014665811b00b2015494a8ece99972f3c02c839f0ada2ec2653c0b30142123402c85fb0b01329683083af20ed2f3e05890d891a3077c9354591867200142c880f511a12e6e02c928b171f088c7b6459186720494002433980b2001402a8cf90b220ce2389c06d03c21c4a2c8c0590162164219cc1191a4105a62e580618d1e12ea002c39f01660284002848d00ca018402c81691ace35941d08d6882d3018403280c1000a0ce40b4484380b2176668f8d2507423482060c0591b2602066c483a11b3d001e66583a1198d0016032806102d2001405880590bb2001c06080811a42164686c8d54810314ac1cf80af00aa1f0c2c88cdb19ee347c0d185850322360c1ce84e51b12331c0618081006a34c42e2861c8b2316442c28d2b0da2160c3e1852b073e0cee37d8537067516461d080b11a4a0e3686c8d588183001c032806102d201646b38d651a360e842c28d68800f1764032806102d200141cf80590332001c09b8d671aca11341d083331ad215f41c680c10b223312060c72f01660284025801900d2030401b8737050209ec2448d631a920fe403f815b02be3294686438d80b2359c02a8cf3098a113405980b1249e0e342ea85dd0cca35c2003c065000e01645c745918b062f3c37d4007873e01942958005000e14dc0de86f50b222f3c0cc80551086340c66680c117352f3e05980a1085a)) (q (ReplayFast.packedGroup 6 0x1c1a989c5330d1e169c2d290e30975307625e84bb0d963072988c651102a204c8b490a7184213bc451530f8a7e228a986cc89243d4c2e1839300a6131814300930788c60e52982c1b905e93ed63228fb4a5ef191494c52cf8a661b7c3228377259e1bec2e586cb22ea12d425e843b02fa4bda981c53f0e092976537851914b94b3e34792cea6031abc8e7c2f305ea13dc0a18147239d1d9e3b38783064e0cbc18381bd05e6063c115807904a94bfe32886250cf21c1a97ec7670f061f0412c822b00f20bcc0c78307037a0caa97dc73f0f020cba97cc63d14694bde347834f0f9e0fd432285d0a5eb14f489b52f3870621fa978c51f0a3a269a977c34307e94bb631d863d14154bae31e863914594b3e29883770976191400e85a706a24b3409980e9016e114c9678152a5d300fc04852e78a3a145c58552e58a3e145c4de48f7a14e23da71fc51f1c7d426629d9098a5c7147428b8b06a5c30c3c90352dfa5be146428b8b12a5bf2d1428e8b0ca5bb0c3c53b52db8d6216ac34852d99696145c5aa52d78a7e14ec59852d5a5aa2d1428d89c6a5ab145c28f89bea58f1a3c34492c6a5a714c404592d186f210ea967c53100ee2fbc0158343087605f425d52cd85f20bd4148824094f329e428b8a70a5932c3c28c8b3ea58f085c30452c58a7e2caa961c35509754b0685d86b682eb03d40ba52bf808e0dfa95ec51d13854aee3499110a57308ec13a5123a2d21892890c31505e5428685089a90a3a271a850c5210a3e2c4a833d1230651155e18790a120ce204c2ab9120a56f4adc28e851f13454ade587852113814ad629284972567012402284baa55f14ec3e58839180a44b68968bfd82622ff2956c30f21954aae32c91a5254f45ac65152a38dbe1abc348529f86420bca649c633192646e294ad1a522d64a5294ec69b0d3a2ce294dc6410e7d44ce29a9132a5331b7c86352978f621e0a94ac6590d421c12949c1f721794a2e180874282ef01ec0bb52898a7a1c1293ec5990d3642f276dc5a10cb23b6a603c5d30b9a0dec603527ba4a63fe293cc6b105b149d63c4922ca4cf070491651eb869e47aa925c6332495493e92786410c7e282a927ca2d0c862c5a925c6370c6a281a924c45f0c11491e0028898a48b0104049521d838a1ffa90bc30f0651483e31a8633163148260678092a3f342ec35e51e7893e053c28651db8dbe319a8e3c53d22f947061a4845b07e11fe63fc883ea36f069c0d582f6a3670c5c17951ab85e606c40a951a18b3618cc8cdd0ed0b6945d6298841908a612d424c8497026545ce26a8af6a2cf114c246513b8d5a1822898c0a70265438e07c802aa1c304cc229843aa1bf02dc19050dd8a7e2cba247c48f0ac942a60138132a13314f45914bef8a620de45f750818fee1ec48dc506b89b2134c59748e5800a2392833c30f1cc9417e72085d297b71a745ed5017804a009c12380b902653f2605a80b71f91405614891f297372e6c1974fd988fe02ea00ec01d1fb13fe6352830f0e0d3f6605981329a670d440994c2f88be0a4c7e4416382c619cc33a862b23a213fa0b1c73b185e1f1c69940338066058a7e4c247005204ca615cc2b10713ed61b691929f63034c24642b78c160ada7d7d1691f23200c3344f818da2346a7bfc6a10ca61c127bec6ad0bfd3dbe7ec8f230aba3f727b6c53f24c13d563c48326965b14fc5964f4f96b614ec5a84f4b8b461ab490e4ee3816a075a76dc3830bbd18b62d086590c593b361858abe9d671824300860f07293a96058802a9d1f11f4274858a9d1b429c7274e8b86da174273cc651215139ce024843a86df0dbc21d4e6f98421944736c79d10761c1a732cbe72141396e1bd8e598406174206cc6a5061e0362727c653194539360d380ba9c9318e43764e478d3242f2721c2870545214600288509b0f1a546c34e3f838a05c271ec1ed051e091a714c6a101b3083c06c4d9597f61c1a6c3c6331b0d362e3b48c209b0f166c6174d5d8c722d825edc4cf17b5355e29791da96ef06745bb487f8d4221fa654c33523f12e6622b8ca88be3118c2f8480f88d2203a2bbc0d1173115be2b785768cf7194433d4c098c62302245dc0c31175310e2498c42980b145c6024bd18c762f423edc27f0fb5352e28b90e09a9314ac89d4d318a5234c266ec52519b90f8621f83e0867306cc19c4cc5836633123f7c5350fdd34460d48110991f18cc6474c0b81da4822601c63123493006187911c97ef1c3486f4bf580d61b740378c0321f230040368bf724862fd49538c0b0d161a146884d438dba1b7c0ab802722ea02dc09981b100051f0e05780590bf61b7405987c30a9e196a388c28f0e21350621282651a6b34bc69a80949a7f0e141f88497068612ea607c38507e200a41a78c0f048934d60098015048202e41f84d338cfe13fa698c14b0a1d34be05280a7048200a41f84d2988ca0a4c05d4d159ede088c6ab4d118bba182412b4d0f80de243c84c89229a03222c323893c99df138c2c54cdd8296198266dc1e70435334627286d6997b138c65e4cbf994a469265ec4970f41329e3b28254994b45a4650c8030cd531f60fb864112912ebe1448220971f079c10f493b8c7216ca480c66f05861af204bc0cf012d23c60f091e691d340a481e86211f912346318863b0c722c5a421c52b096d210635883989053) (q (ReplayFast.packedGroup 6 0x7dc74a4a0185ba183c36c49df8c661c4c86848f78d46124c29f809d0e111e96012932e8efb14cc3d287b3002e20f40808131055a0ac416e81f50efa286c50289df14220f7429f8c43243630023bec30111ee1df452e85191eda2bea3bec3010c661a5494587350f521df464783550976124485889e309f523de18086330d2a2c1447b876721960c9c3d88781191e1d94207919e93c714fc57d47a5802e14d441e8101028e050c156811105ba1e9247bc30f14dd1e9608082b103ea0ab49c8829d11ee277c50889f702161e924a6c759045123de180863327291e9626a87a4907b14cc9d0480b80ee32523d9c52902964e823d2cea70da23aaa336c131031113e66208113004a4b3201ec6510e0a47248684017810a303c01e924b0cda4b8c40585450f66426447b80170cea13e459a87a50202443415682dd150513e633a86df07ba4a5427c8cab0f520fd41a78351107a1a449518c010d5a2a0247bcafd09261e948868a5f0faf0b743e947b3964642640e484d122fa159433a87d70f66040488682ad05ba29c2405c6e5002d1f4e08082ac8f7f01140f147a58d4614ec3df87a50f9220f491f8bfd0e1119b634a8017810a00f49258c0f002e145c29d92750cda282c50b84710fa6278a336c53b0a2e194433d83dd1402072426886a30cd9005e00b8a030a3a253200bd2750a3a4b9c4058af90d46005a3e9c4d10ac604c43e988f705e900f604285690079276e08d8ea68ad318c4975403d807a021460793a3026242642b4851713b649d43388675215e1ea441e8c010e0a1c24328830726022a0a2b4d099143a2d2459183010392194435193530e090cae1aa85b8807b4e8c0988c0f065604144ed8517141e28840e484d10d46166c3288705106e20f43f091690f5618942b48473237216d401e8ca893b704144a689e3142e072432889db106e20f43e487ab215e352c2488473237627ca4edcc010e164c2c4ed49e38d4648fc3d4883d1802481c38283070ca24c044f1494d820a283c51081c909a21a8c328866d929a1592195c695181e49d428b8301101619b45938651065607243528a6326020c1c3fc870a8cdb202c35193a4865719443828837107620fc8b487210f124e64336822b0abe0cac18382f2a74b145c180801703924e449d28ae0802f0c043288c370e0a19b441f855f002d202e28b853d0aaa2c9c328866d10161e249d3c30126854e96239802e820b14ec0824e6d9cda4e629d1c535274304049a053998b36189a607d399181d32c636f8cb125994e6624b9398a73f14a40a58c190a224c1499b4c0f82960be43e78c0f05564c1416e88dea73b1f3c9cdc2dd05554e660a58bbd18320fa4982854c805f00bc3375397a13a4e069c08326a72b4bf43d890d0a727465433753918a6a139c0808500a71f1684354864f271b083c2f0538b8f021d94129454788ba151a9c4c30114394e1e22f91eb02653f6623b8fd8a70b14cc0a590faa70714cc08084bd0562493e02487f306fd492e925924ea6972de40ac4d2fa696075a607c5290a1e303c69a8d2f016e4c9a945c63725154e06390878497931a745e4537f8dda432c3b683071822094a9bec0ef02254dee06981d726f302dc24553778ca218c498653758ca64c329b9c6bd0ca232229b4c66b10064da440052758602072493a86eca6e311741c2536f8a7a2ca29b6c45307094dae328930ca6d345a48538ca2a6cf11bc63153658f8e13ea9b1c1c922f94b3e934802b259e02c494f536181fa4d7e10282b0a6bb4cf49adc04303194d663288ff8a6af0b1417948df85f2237c17a53558d422b5a1bac3750b9d1d7e3af8800a6a7005c41f5351a4c229f29a7c1e70c0930de401880122d2429c382870b0cf230da9a6c803100245a48538c21184a4bfa9a5c0a70a994b2e39f92caa69311741f853478b46173a9a2c22b05f14d0e0e4832ea67b06240c680cb01294cee3288668a673168c628437b8a6a191400a808b06f64382998c2c526614cde22e854ca66313dc1795313803607cc11e80baa59f4cf4998526980e60084966504f82220b4a042c533010a0ddc1b4837d02022e0415881fd0f9e413c998814324d128ee2d0864f0c4d02162998085092e28ea042c5332672021408084bb17020ac424c849b040a4324050926b266d307637a85ca810b14cc32292f7259e3074883843901fe4cec04284b52376123436580b32626172a99cc10126714cf60588240a67314cc25e84eb0976126c24c868f17024ce436f870f0df64cf42e781fd040a432487880590142122c1e85341a64a0bd499fc1ab031145961439164a67b1714158533982024ce299dc6450a661a3c24c8c270f9e05f487053398c8a14cc25e84bb09d62e0434784990936309c2e583cb086200748645337812a063a99ac4d114314cce039807505ed4cc6015932f828e4b32996c4d709be2b4a827cb81031e062465c8147014200aa7a0cf41209e15847a24f418ab615647a0532b9e8641342ae9052970301cc5c053298b4e07ca993c1d703154c4e32285330b4a4c4c03890e0a64b06240c680cb03ad43868708438a6470ddc990c34307e14c7e32888a2a63b1b7c2d38690a6370f7433d52ed8c624bb2651c5a10cb230dc65153198c6218f451052f98c624be298bd3170c6a18dc5065317946a190c58f53158d12128c3695253a4a6) (ReplayFast.packedGroup 6 0x1f2c42184bd09221a241aa8049239e4e0c6478207062a1f7c3f487b100361f1c3c4847b0b1a06f486890b1245a2832868cf6d25fa288a3e5c10105621f3c0a5929f0fae005c2b4813103ea14bc2718587031e0104103802903d20dfc17984bb060e124486887cb0a32092c50647cb8f9623dc1ee8b02a1a33db49ca8a229ca70a7400b852f146a2d4459e830125fa14fc75487591ca6046c1144c37a0d6005c94f87d702020ab415887cf028607d4934852f186e210c25e86890d1e12641aa804906d6473c9988c8f040e43dc18a93090fd2006c50983990f12163408381bd245a27fa61bc017253e1f5c08082b10f9e052c61b906b0dea0ab42b481f50a5e1b7c2c184e325a643dc0f18207005207a40f582f3060e0b24348930909461c2c21883d90a7e4aac59d47cb8f9613fa835c101253e005c3eb856905621f3c0a5814303ea14bc36f86fb0c9641ac29b854f08f211848688843097a1a241b591cf0c3a041c183870b15ed434683581010562005c94f85370dbe14bc37d864b055a0a743eb856903ea138c2ba882f031e022c10381e905e60c1c3858af700ca357a385c65121a24724385506b8dbe005c29786fb0c960404985906b252a063a835c101055a0ac400b84e3105e4a7c3eb87cf029641ac5a88b3d15ee14fc0328da6a0d74a7c08082b10f9e050c8eb817b055a005c271882f02961f5c2b4852f186e4c4c5f783790d121a3c21991cf07b243e418382c50c0a41aa989c017253e1f5c08082b10f9e052c61b814323ae05ec15684e3105e15a429786df03c6081c01481e903d60bcc18382c90d224c24251843307b241ae955906b16754a7e00b929f0e1a4b3e0808a7ca53f040415887cf0296050c3d280170a5e1b7c37d864b2626210c25e930b09320de42a792cf017207a494f531382020ab400b84e505bd4c2e25e84290b154c063588600a5b30c9c18382f304564b62541c69915054bae64486bca5b307dc3e052958a5e1bec21691b09f231f847c844ef86022972125c65109de092a945d26905ea4b3417c82c503e24c4a93ac65113bd47e632881f713bd47460a19304a2f74d9439d4c378ca22ca43518a231eda325461b830725ba0bcc11591cf27321ac43fb8b4f0f6231f261bc65124a529b635186a514d913be3358651186e13bc9a6506b8ca214fc61b866a9a7f494438347f98dd60c3c3fc8ff898f71cc43db4bc98d5a2f225edc315062e289a5e4c70d09d244e204ec6a30a7e124c04e870494f31c34274917a944f49a400b814b259a443c00d80bb07d215046984a13890211e405d45578a6612da042c4d7165500f68e890b0802f00f42ab8085002e2d545a98a2513c318dc9b54557807a02142ab87b31692005c5b0810105621f3c0988bc916691ece299849702963374288845d0202289a2abcc7b007a02142ab89e10dce145c3d98b230d32133c35b8815102645a48538ca3240e2d1c18386b1239d278663d803d010a1ecc4f08637142628740828699099e47e24f0c7b30a6631ec349803d010a04049a0813120d61374888455798f600f404287b313c21bac53c85170aae2c8a4f0c7b318f600f4042810105621f3c098906b17b618dc4f08a13143a0c3c47b4bdb97b62c8c69f8a6697b71a4c5ed506ba7122f241808a1298f700f400b808502020ac43e7814b25b22d2c0988a2f0c6e14ec18081c924ea0cbc33a8c7a9a7f14ec3528c01061e20dc8e587c90cea42ba2abc4cf0aad289e29984bb031a108469f4a178a322c423b3c68f09324c222bec5a90af900f650b803d0d324a2c513810105621f3c0a58b4302020ac40fa86410a660c043b384cb097a41ac1aa8ae906d62c4428c90ee8ecf0c0408085330d6e205c3b35293a5b600aa945c03d020218cc2cd8699056207d485e523f8a7e284291cc53f2259484e1b284ba807b040415887cf0296005c50b81f5168a2d6c64a8b310d464b5c01e44c98d46042c6009213099147e624986b7225b205440987c9214e44b427d4a838c6607dc54151778b3618cc9495081a3f216d250bd08102020ac43e7813122ee1a6450b51a18602498250bc1f5179248e450b84dd234148e628b86950c8249d28bbd08102020ac429987cf0296137434c81f522ee28848d0c633150545de34c86b7102e19041808766a21b1a645414bc9899e2f2285dcc8f07ba1f7c3e384fca10342ec28b801702020ac464a8695210249d451a50818a2e005c64a87cf026207d434a859b0b6a46843ef87c7247e420285dc10105621f3c0a581f5002e3db45a88a23192a14cc9ca50958092209a840c30114313db61808a229eab14dc2eb4d4ba40e2cda655d38b064d32a63b28780992b19043198a34981f48e423a4bfd83ea20f2125c6410d2a201c33588030fc245a4868824b27312c3e840939895071adc85d90d08f971a543e587a90f621d0c18090d1146929f616f82ac907b0b7c15544f98fd21d7484a401789f2005c0428a7d161e28945a987b3167e14641ee83010c6e20f40988b2b02c6124c11590b105e61f441838f54950345dc4004a7d802e021427c8a2516a618dc29a830102024e441588ae503ea1d9c3ac8a0a94bf0c3c1934a5d861e194493d4a0b80ca08a23bec30711ed13e600b877d144e0c0427c8b4302022cbc156853f05ba4d4227cc14b273a289c53e814b0f9e2cbc27c810b053a)))) (q (q (ReplayFast.packedGroup 6 0x20ea9face4f239232629f9c2ff0e7d44463498521060644427d7cfaf0c494fc60248ce091531074454511d8e1a13a43694e778d4a39dc88e53ef8c7e2c7a9f6c239002d45b60d3807301a645b2223c64905390e1e89e821e866f111c19b8386998b03b466253eb824a047c70f4f259e523c942628e848cc314943304e97823e3a5a8c9c3710c8e464a38cc719042149ae9288feea4cb147439f4eb79d6e49946b64ff7a02617748034f99874a41a2756c53d11350b0e16186b89acf046c08c8d2a926f34f42ee8d6692671a4425282b0925f1ac491241dd83ba02cc0588662925b18e48a748d78c7a4c320eec1dd00ae0164301800511ae183449686390c1e24dc98686511265077605080b1054624bc7cc81dd126e1a6c35c881b103e1c843c4926a83bb016402a81090ca63fdc0ee8eac9f3324bc05080b10546015c3298f98a4d7016402a93eb1aaa3a8c935811f1e494fae02a85dd0cd63ab46b086e9023e0cba9e4c371232538fe1818e3e9d1f14b474740398d4200e28f7c52923dd473e04791ce94f314b453c47a58c661e929ccc6332731396e3248e5aa37318cc8dc4c278c8a309a5e8c51d17a1435629490d4a537191c9e448c18a4a2302688c0e71a2145be36f916ea4e743e40014c9b8052326a21ac69524e510ce21a86f90865248634a929a8ac7158c4908708a7d31a5439f53e78a321c6a9f2c5a907293d6e1fd8f5aa7c718bc8df53e183ea16ea5f3cbe70d71327e1468c9ea7bf18c431d8b1e9cbb39746b5811b1d694f7629d911ca64f01cc0389326a7b701c403b8438a7b315bc6d1517380e601c404f80a922e54f5e2d283690b953a960558ea4a7ab049408c8cf0a7a71a1c16b48d389ae137c46949278d32249a2fcc5f90d214f460dc831ea79f1ac430253cd892e126c8a253cb87ea000a9a0c533268200aa9e4c5a703f617329e3c0eb03194f160528ee2a787069c8a2536fa5ae4dbc5a253c19f36088c6b153bf8056051c17a47eb8a7a1faa9dec2f50356237a9ddc22d178d4ee61678690a76f08b41295335a66a28a2937ce331a3649bc66c53b586ee10ea9d9c369093212ea555d3b31556146454c53b38a2e147454b53b180e601d417c5327813e02a49934ce180ee33827e0c14701ee06326facfc11bea09347b849d5861e0c2c4ea53af86160baa9d6c5f70a1d0a6e04f80ab0535482e06881d6a3df03dc0a4818ca1ab052486a4e398df6482c0c54b7ba29a2dea45dc037117538ae0f4824499ff06c48a247c38f86062c0c7807322de03a48f78047000633861a1802a807700ec71c8ce1023e38aa01dd3ab007633fa9d5c1190236349a9d4c291048d45be01480250dba45148b780b7274b08d400153a3869e0fba9d0c2d917260b529cec301064d249e3518926a72b0a5410e5337a66e14420a0c141031206a40794fef85f60c2c1944feb87d610c26accd591fd60e947f751af8a52127c0a491af27234d2428851af8a5246bc28683f1029243c29a0c0f9028e4d029c5c30b146d4e0e55d853d15514d963b48626a65b1374996535385b24d4607786909dbf41f476f9088a69b17342d285a721c60ac2406c04310194cc614b821ca4d349a4992532fa01615847974f799f4a3de41118d6a97f70c2c17d870917f60bb2989c10105654c2e299909f005603e425b52fd840209da969c08f22b94a161859284a4533e3c9148d50a53f0c3c1858a46a53b14bc629529581d61a42536c69914d94a2e0d6854ca4d306b40c451cf8a6a2e928d7c5290a1545ce0eb8186a2870c2c727510d8106062a6abcbe50176020c6ab4bf188de2fc286ac49f0a1930ae31d9114914730ac4514d31983234c4868c49d07e1092e125847b0d3215a426580170a5e040415884bd03ea0d5464b424b88f6132c94f824b002e32543eb91731679092e125801708f6132c2978101097a42b61aa8a278d32324a125c01708f6132c64a8569253e289c934852f02021f5c15682b1108612f412581f50f9e1a24347849906aa18740a191cf2662323c18a93090fbe284c1cc90a70ed2041c6518af49d9311841ea4a27802e052c51382f5221e1f3c23c831725160aaa513c14b05ea3b2418a8a26a0d71ad49674ec9802e4c140e5858c992b2f5464a4ec59d9233dc1d48ec49eab2b3428c8ae09ca7166c8d74c958a5e0dac23e9141097a126464a86f5087610c40bf87570b19325629785950b1605fc3ab8432986f001443d488f8456223a493c6a11675223e1ec862a8f97029405183208497325449389510496223a3d8c34107311e962cd86248e17117c405447b82020ac43e7814b028607d493480170a5e1b7c2b4870b253e0a743d28843097a1a241aa8049239e002c0f18207060e1ec418a801b221a1f2c1b5847b186e394c8a1839317ca1632729c68f0d1242b261bcb1b169a28c494e8519060244523e5d0f71ffd1ec637d864b1eaa4c2a3d2c101055a4a7c3858569056207d400b852f09c620bc35e9081102a205c2cb859b0b321f842dd835509761a2424c91cf058a4c24518830125f91c2e2b4810105621f3c0a5814303ea005c29786df253e1f5c83586f50f4a14dc86a854f0ae615ec0538461108612f40c78689009202548e7836b060e43dc385810715ed1e9683580170f4a040415887cf02864a7c08887d70ad2052c09881f524d214bc36f8e53186e) (q (ReplayFast.packedGroup 6 0x2fb42e74f8786a20fd27c2cfbb1f16088c6d54f179f6e3c5c7c3855d1f093ede7db922304463c7c2ae8fb8a44734ac2ae8da69f6f488c7db54d986f200321bac5a30c1a0dd2a6bc6f7087542060ff80fd05611f9e29086ec825b1af4096872310391d760fb86410b6a42043f487890eba48b409582288f3f1f9c3cf83b4a70301946b74e5da70219aa710c30305f6260a679ca2908e22832126c24d1bed2c96592853d1681336672e8cd91c4204a46794cd98246047466c54d5a1ea1532a69c68905ad53467728da9023639faa67c0b50439533683283af1b1d532e60582d6a993192424444fd87ba302427e549580ae525274bc461172139d674b8e74a583125c34c8c4f0976132c1aa92c0a98f03dc61c4a3b8c6228eaa62c36b2855530e32385d0a983092400b5239892648e2a5fc35507b2473aa5ec3d90ca21e92a5dc30f273952e634494b7820250c4a5ac2b106aa4f82863c70f218d0f1629984b7078a50c2a59c36b09d552c61808920a95f004407b933ca95b4324a55c3690c8a0fac21c54a982064ad415852b983f24ae2a53c1ff02060ac2a52d4a50055525e0459497294b427c1b29430a947192400b54a18dee1bd4a4fc431087252760678090a9371b7c5bf52d38c924b4a9b2c68705a93f0e31e864f0b424d920d2c443034a1e8a126cfc3049a3dcaa4cc6f7031d525e038808b277d32e62108cb8a92b079c634549384b60a721f3d24107cd44f689e821ca46f0a1c91b519981aa4662a48c13307e2149c286548f85ea091a2fec5f50bfa1a4239ec10d0e7a0cda2fcc5f30bf152361e08834a58f4b1c96d4389889e17741c453b981de4ee28ccc28d233129161d08a44a1370bec84d548b9966091aa44c52b09750f8e06883de866b10fc19a83e298d31fcc634544b88ba512a990c4192641521e28390f8a0cb521c6c283a920c9521e1d083a51b352906187830b1481290e187830b148539d679b8e699a36048c7434e19824604a40958e189b633a541268db69b5f14d42184c8d991a39a2202cdaf1cea10146d84daf88160fec6d7435b87f60d6a5e7c3030a3e2f3aa42c2f903620bcaa41c30b061e28fa9c5c30f2715520618182fb12f951fe0b5919ea6ab1a8c9aa4b9b83922e6c2b2547d86020c0c4ad547b87520e846c450cb8616432aa3cc7892429246e322891aa8ef08b4463c07700e201d4039807b1bd637041ee8135118d246e298837727b523d629584e3186123be48d88f50a2e23ba48dc5190a3a246aa3ac4e310854c9e37b9326980f146460354738c92431a9b2d3b7045a4d943b154718c7a322aa37cf2f023e3aba44bc30b112d4bee0388073030e02a404f81d70a5e2e026a3c0ab015251ba696c1c525f5330e6a38cc3049a34b2a37d3b1063d225e1878896980f43f4495467f8c8a301a280c4e70a010cae248867f065650c2a36c6450b950186298837700c2309a88bc70f0a9a1abc88b52d1810e192413a827704760354968802aa5834b048dc4c71887610dc1aa83d918e151ae8dd836b09324382a34d46328cf08ec1795465892e0d943d085831fd5518e015814f05e951861b283eb1749517e1f485410a15517636f86dd15614b9e28e85211309285e9738a1716853966323837d1cb1516e13a80cd012551662d381fb184d4b9697289c50a362d0a69fc30b1a7e3fbaa2bc3050a3e1cfaa2ac6390cd530fe61f8600992f18e464b4bb7883a033c2298488885710ac5db4be78d3e2f9aa29c6b105b54e36354938ca8a33ea475c82b92021513e1848326a1970bec865544d83ee3e0aa25c34f0a0a04caa24c2d505b206d49a98110a76f0bf49db544784760be2415c0131055511601f8098a88700a410d54418c8e08047a4543f88de19baa1ec53106ee12d264fc465193d4e4e9c985baa60b06cc9824f979abe3e5c1118f72a7f70134027805319f1064e0cd819319d51e9e29993fa86b70cd41f187a706b5315e0208c56a877097c14e5439a74a0d0c0015437808e12d2884c493221150d63288626a86719142e954318a6612eaa17c6530d42440a39bc68905a9065e0cb80c90e6d0a4e1498246a85b18c4a16879d0c4a4bfc3398832a85b20ec39a86710e0d449622a839aa137426c1849124a85714c425e4c919ff2494464852718b16034c2c742c3858619ba8c0d18101753a5e938812b023e3ad269bcd370256047c7534d379a6e33c2676cced02563a5a69bc1211ab533b669b812119d950a6110821d059a44f269cc02306fd00d601680351a7142ee28c90baa84f13b40a9542586820e52a11cd4302cd508606a8488a83f0ee42b6541d8d3e1a74525541b814602dc244541981de045a990c4532641505e1ec850aa8230044a085415854e0baa9f5c1b302a14f560db91dc99af4fac9ea8cd6a82701b40358dc0a823009c1bf47558eaa1cbaa07c6470b9550360e489c2a6571c342ca4f419e824caaa05c5a30c161732147c1ed051e086aa04c6ad044202d48ee5407a64a50160d48188a1af116c1a48158876f194c727883b076e20fa61ac28d186a435a3f2c3c90fc9500ea0085110a1a173c1a19348a2fb147c8be4e158c721a5470a867923355006347850d0a220d449a452178606485a8cac101189d006623783570cd2465400c53ff8ca2324c3d283fb0cd14ff6298843aa7f7427c25a53f9860e082416a53f78f2e) (ReplayFast.packedGroup 6 0x6a49385067861e419a09ec30b027949c693881cf0b1d487628f921ca9f303cc2be54f79532147c4bf54f5854609ba71dce3b1ace3a4aa79c26f1b5a3e5aa78c30b076d27e64fc86bc850307240e0898484fb0a0413e8f8ca9df07240e089c4a9ab07244c954619d8e1442263c4930a7e131a239c47308de2c12a2fc63d0cd53a362928e8c97c707245f152898d464a22a17c52528c150263579408a82718c4a1a53b78c6e4eda884c51922114ebe31c942e96db06b45b6505d804a41723e1c6df0f85092e2d7824a88f716bc23d4c9589c6325219ac3fb0669452e295914a948b110452253ab82064d7a12ec25d22c9447e130911ea42714c490953978a46517a280c5310a0122a622988a8a5ff117c9504e8f8e1a3a3a5f4c52517d1032e0bf80caa44705e4911516180d2504a0d7c1af22c146be342868b0322181423186dd21f247c4001442b819e10aa64dc023193539b63198e6ca24f0c049cb50658c624bfa759c6ad1d65417600891aea0b718f44804feb823a4eaa6c6c2fb275d2fce2938fea961f14745f94add8c662c3a568cad10a7a2b722b6c65d0ada10da2acc5592015360e0229126889311241fd855d07c231ec3c9442180860d0c210837e9aff06c463a47578a0e1d5a4fac9f520ca0eac1d383a31b0527d64fa8d7f07620eb46c64d7fa0b60ecc6bf49f593ea41721c5c38b203d533629584e50e1a162aa57c52d0c8a11f4a55c36d08612f8e7f7923117c52f3e0e28bce8ac714f42b1546fa71a005aa11c53d13ed4e363249298a39714f418991caa6e707a4149532f8ca61782991c3d7104a0f52928c4e717a9471e051854ca37306b4a6a49f7838a27da8bfc21703e5316e6008c5b107524b6329892d1efd45ee351830b242a4944384514b89ca12da89ec7e10b2e16ca891c4e50222039c0778842a16f506408784b6a0e7146c09a917a9913322435c4fb98b46309a2e1c1990b853e460e08fee9d1b23049908be89b6f19248df4bbb86061c6a540c1c10d7627e69188fee93ef3004928921693eb533483949f18dba125c95a882692b749c4244858a921718c49b948798ca2194c5b147f7a8de358a3eacf3d1d76047c6b847738a4e52aa372c45909191b8e182807b0a4242dc12c46e18b323dfc9fb887e8cbf18e43288f912371178654086688b8701b48bf44fd8a3213f221ad32f20190c363298e4f27ee1782177c2d705b20a5489e42eb9e363a6c08f8d3c857b0a3c17982f9052a06c4190428586363f4a017c2ef0c5e04044ad82eb28fa070401784cb09ca27cc4fb851f238d00be080947d05de1bd4317895b22560a74017405b8b86185a017c1c1065e1e1439087830ee61e244eb82eb10f227cc1f9810b1d2a33c474286ed0446016c8cb8521057a00bc3358db7050a0c3432f44018d1a12a437d42ef85de27e4080895b08021a3424b84a913ea27cc28d8c5313ee070c29c84d128fa10d2338ce8d0fbd1006080895b080219c414e81c11e56242c0e946718202100417780fb020621f443d86170afa1ab4348440192b61b7c20042ef8202256c07d810310fa21ec5f685cd0ba20da4255802b05de4c74348840193ca1b74a11813513e90bbe36382aa85d721ec43e869513f21a4c4ff8fb913e21b8433a867313fa194417589f507ba00f431281310f3a20ec177895b026a452c4f242ef85d627d433986750dc221ec43e869513f21a4c4ff8fb913e227f4328803d026214cc080935f26790bae4fe86510d2627fc29284970faa04c417783d917d210044f282eb0dc60c1c4eb86af05ba0b5c3eb8ba6880314944fe8651092e1f5417783d917d214dc36e887b10fa1a544fc869313fe3ee44f886e10ce252a40a7814b17da026434886ad03222eec20091028dc70c4c175c5370ca219dc33886e505d61dec41f870485df27f432886e50dc219cc31287fd0ef61a544fc86770dba1a4c4ff87f70f76149443d887d1f721fec3d582ef0456125c3ea81310dc219cc32886250ffa1dec37186770dca50b418382f3275e279201ec3dd00791f564fe887b10fa1a544fc869313fe3ee44f886e10ce61f544fa83dd0c4a45a441b938c8fab27f443d887d0d2a27e434989ff1f721b8433993230a221f541ec9122a71b27f443d887d0d2a27e434989ff1f7227c437086750ce60f749c6803d807a18929c6c87b10fa1a544fc869313fe3ee48a589e5026a256ca578101276643245ef514b8ce2452c17a42ef90fa21ec24b932302620bbc4f294a9029e2fb434892a30d5a275c9c689faa647125c33085110a6e4d241f69323276612d408084cb09ca256c89b89f69f7319142988fb906ee040c07d8bed184e172c8648499096a0ffc3aac6cb0df50d6601b83590eaa01faa76d3650c011fd632887f4a40f0c2c90354eb879612124acc30105f62562a74c30505fe27ba763c15102ae06cc2854d819b0610046c04e9f9b723b1a6d8cdb11d3d539e5bc839496d702945b554e581fa03dc2be54e38ca24e62a70c045008206320eac09f01520752a6fc22d14750ba631390c305d14a4e6339292a9bb2fb410094c2a9b703a40a95209807e4822911c0e9034e054a065c0cb012700fc0494fbb96f20e627dcc53106ee018425d81fd040a427a78cd3a50d2132be28b853b195e13ea78acf151a32088c78c4fb7804a004410347138c7a194c3898c7c9f17))) (q (ReplayFast.packedGroup 6 0x284e0028a12998f00146ab4c9b800a3f6233fc0050cfd181e002860686c700141b14c75800a46b261ec005193530de0028c74978300145e04be5800a2f9260cc005219102ee00280ba805700140154ba5800a427a56ec0052145276e181895183820cba4a5cdb70495251e0fa8f829227244c7c149418c92023c13a492f8e425152489d5270fd124260fa939a8fff07243ff48e5a31209ca04cc09911bb00fc02082b0919342044354875aa32545a1a2c23b0a6a023c43a8345069e2e9243ac005277e00ac17893c690d700146238c190476127a428d3c3031d076632281d88fcb069c0bc81ce8f2b0d9489f473d898a1e5239cc00501fa438a38ac0d11c85077610b930083374d44088413b9b02331a086d0211f4a177481b40b38c7e4f9a058c61d1f2d02be3f093e081431914a5540599a2a3e4a02ac2a90075006e1168adc800b24bc05980050da2016400d88e50c1a250431c80550f0a1c84335865112a1015649780b3000a1b4402c801b01620284151953b060e015419681c10e2a335a02cc0b3125e0014368801b2a760c1c26586bd103e1e2419680b3125e0014368801b2a760c1c26586bd103e1e249ce81c903ba01642718c3680b307240ee81c1000a138c059892f000a1b4430e885100af08045ef401d8a4a30f200dc0b3125e001436884cb0036252c485894680370edc49780b3000a1f943688615003a02cc49780050da20c1c058801b04820bcc18586531192235c43a401d816624bc00286d105be015c02a820129861a1c48982da800b02cc0588055000a0074154803b21b201546ad89db1ca10076002886b24823a62002c0b111ba3ddc86c8e990162237486c805519e202c446e90d900ae34ec05888dd015e3ddc66a90d90142073c0bc815b1d4e24bc05980591aaa342c2618005056a083c16f860f1211001606e819b00b23554002810d0e7a1ce468a918d027613b400e4cd58162015466a8e1b21b2387270dc1290246088c70d4f7791ba02cc05880550552436470e81290246387a70ec0551c39237605980551eee0aa4a8188dc9eef490402b80551d5b34dc78a4ea7a482001402c80551d4e3ab467892771aa93ab66ad8ea781663ab4753811b1d320aa47284ea780aa3a9a756c123025202cc02a8e990552387a74cc0571d32048c7b882231f293a6602b80551d2a39a61118e989beb330c6fa81231b61399688284e50d12210a497c0b300ae02c405082a31f2e0aa405880a10546395402a8d5f02363aaa489c307076d1f0611587c091bb015470c8ceb023a334a46cc1012a5d226e2628ee69133411c760487b86aa230242bc08f0c9209da423c647253904262628ea6816721ec05780a100aa02cc0eb81cf09c6040466c40b390f6042405980af00aa39d4936922f09c604040ee81c91d0e211c48984c50a9a3ada423c05503ba07247438e75099648bc02b82eb0166226442382d3244a0c1c34b86b71722207c75b8789098a0ca41818856908f54d435b881d0f56226c42384c5226d226608582b910ae0c0c732487b8212015c02a800511ca3ab43e98851060607041758e871cd221ec44c82b91cc921ee002805700aa0b4c18391e30dd20c0443d892f0556080446e81f524fa2362756c0af01421f4c0e74e8389620ab2084ce83021124ee7bd8f7682133ab40849246926316641c188a7927624c443f41098212183c05880b30cca02841518ead114e194c7f04ead816202bc19080a105460c3c7e94109816202bc050805700aa0c84a288bf703ba042475681d703920bac3fb82b91d0d514605880af06420014a2888989ef717747bd4cef8a5633baa9fc52b0b15514602b805528a154f6318864f0cd154ee02b805528a60b7aa9cd0471d7d4d6e023935aaa6f125c38055358d3a1a7c44d553385fa0bfc4b54f99901e367c7cc9076891f14f4247547b90f24162407c80f28f6364a0b4c64506ee14c40b44c2d8c220dc427386d30dea1bdc61655318da61a1c2e7552f8a6612f2204c4090cd13036343868909ce30328c3c63b230d54b694a84ab1b0554ae79d8eb99d72047c6b75529936e14fc4d64e4d80e63932a93c76d276d549628395249b9301a40378dc88a0b141422e93a2aa4b0bcc8a25523937e14fc4da542d8ca250b22c6c19f0b190cd63108334aa3701b4034806f1bd553e627191c78a5612f28dad09f0975113e199844e9fe7130c2608ff2a08f411c26284c12089411e82384c320a5113e029844f2369418e25f8eb09e3f1b74348849f893e12740154ed5869e319a74fc68f29f136e66dc8e9f1b76102c76a4d079ece3d5c2ee8f1e99d32dcc05c951a948b16540d6858a8467078413d8232832b029c8e341938326341c0ca8ce88f2b29143ca8ba09a5301d46944fcd814602dc246440988120fec3124e9da0de3f343109062809f013c0288e9caa43184c81a551f91be0c6aa8ec35f17e5546e06a848caa334cb42688aea9bd301b40348de8aa2f4cb456d84db16613af625f84c11d7954560d9845d228e009c11a5513811e19248705511aa222c643218a2eaa23190431f8a0caa1f117c8fb550d8c761ceaa85d4e70c115426a1e868f184d4fce34a863927e5541e238866e9a73003c69c5505861648c2a81ce19024e333e0908cceaa0301c413754ff8c621ffa918c3292462487aa7ec21d1b5a0a2413754fb8b1e) (q (ReplayFast.packedGroup 6 0xbec4c055bd86020c0c26b895eab770c04181895c92d30c041818968ab731a2486455b786060bec4c455b586060bec4bf55b38cba10c2ad8c015011a011c87052e38382485a964d2e3259156be97889a6aa17540c1f880b70822542a149c2930c0556b690f91e3103556ae2558690ab5356646a455a799f60552ad2c2a9213d568e08d8ee0a58707d415492c30b751c0638088deab434a4c90f559f8a2e147c4dc4e79861639e2acec65128bd566e97889bd0a32269a978c51b0a422c2a8ced2f1233a1484588559986e60d849a88ba528e9565e25a84bd2b2b12649a8559387ce0bcaac8c2fb0606261aac7d36d07a1563626e8084ab1719449445589935e148457e558781f6126460c558586c6411aab5c10117be50c4102956aab07009c0894add80520d2c56e555f8afa4372839c4930a7e41ca1bac20506e95576aaf85212ab93cd607a801c9e63145c4d04a6789ae299a6e8ceaf0246358a39ecf391e6a37447988f330e7a3a1aac0c373008a12f2962c2f3290a0c8284cd099258955fe0a3802aa7db0bd4179814327da02eaabec14d0a212cb616f9226964b2c9429d8b2caaf70c0c1808966aaf3053c966557782020072abac739056155ce39c82aca69f4d3c56e519da5e22712608c4e317a9025e04b919c9523304454855718ed2328aab7c9c90a422c5295ec521257955b60a38d3b031a0be40c480830b0e305463a5245a48a09c2ab5c1fd174955a6299810127662f7c25b849b18312b362908accaacf540c62755658c922abaaa9c5a32aa5558e07488deaac3148428d8a5aaabf26e428c89a2aabb146c583555b8c6218f44fe55598afa1802aabc5c12a7551b61b3946caa9b36b4aa65555808201140c7555386ee51b2aa8cba5096920ce28e88332511282631e863b1411505e29b9416aa870c1c9ce52fd8c8e4bf2a9bc5a52a6d0bbea3681690d0e1a2c34782ef01ce044405a81b52a85553e14e8f96aa9b0874144827097170a245c5554b814a02e4245437d8b460df4a6555498432198a372c5930dc9551e9a88c38aa8b146c2908b08aa87169c10e9364aa83435c219540d83825032a9dc4a30d21306e0d88c1aa48b491413955378b4e4d42a9ac28928512c5e08882d6940f492c58a8a07162e19642d08ca30c4e08b454d552d86020c0c4b2519da33a0f5aa93c63f0c662c6aa8cc36119a945f60e1830522f9499631f9264aa2f00a400a8206a58b4b1459f550b8cc21174a81c4970a4a5186a3080e90a2153b600b8850a9cb51d425d85250a8953763e780172a6d536634886f3096d26061818980a1bb1b7424b86908013002402e433da1ba0cf2a65cba518a10c5618a94ca862f053418b82f4a9970c5c05d54ad860227a2a55c047056130f600a8c3ca94b302c17a47bf855a1efc1555497858e496692c8110a8d31a3c2d49463896e4d460819350a8a315340d98510a86f14cc3479037096d5056a6582f492b30c0c4ac5407982a0fc29f8c1c915c94f1ea1b84b6a7871154a7353bf81d2055a371c6430dc54d4607d802aa69b1ac4145828d29d94d0631d93e6a67f0bd460582daa617085c9e75301893e3f62968c0e705b14a4e40990a7102a45a4a718c25984a1d2a93bcba50f294906566852113313d6e574851d15991ece92087b31eb6487c40f8789061e018c40b86930c72194493b86eb14bd49de5dd89989eb70c3c93647b39eb61ecc920921f1026429c187869f0e962b8434f830f1026429c3a58c010a7e2b62936c0630ca22bba926c70f28dd491e0a58c1f119206e446f524194a218e434c8c890ca22952917c1ff005539de296859495a32b4429d853f15a51dc6047853503151aae08582a706261aac3b88e770eee14dca0a81310cc1489611694e2a3c7194449751bd8c7245627add38b1e870c6c30e82df20213afe75f8d79023e3d0a7acccb304893b66a08909e9b6301245d24cc39b62048c6614ed78fbe1da49cc4ecb974a12da6cdc6f904ed365e14e8f229b0b25bc28f8a4e9a4b03cca6c802a931b2634290851f159126364c9851d1319348e25d82b11a3f126c24c81ff03f200aa67ed41118d1178e2f585e3289133ee05380b7039d33de2998c4f096e126c428413b827633dc09181211a46347c1fd8d2499ef33dc08f8d851b360fec6cb4cf79e9a3d6c7ac413b82763b2c67b8cfd07f633ea765c12b1d0904ee76c8ecb07f63b5a070c13b01c20fec2058cc890a321440c651b589d654ba728c533011e06340a38b8121020ac40fc8e509f2704041798bdf010207a47c951ad82022f7ca978843009246f28cccaf109ae2b52793cd371e4d463e8519324a31b09c49268274a313302ca03518185f60c044f2516d9882501a89bc29d1fbd438e0cd82daa1931a3ca8550a383624cfa0a9c15329b63edc15844f983ee13e463e4005800a54b284fc005236934a60028d289c9b00147264f1f800a3c7a24fc005093d3a7e0028e9e9b0700146c14d7f800a35fa7c5c0051f15411e00294dc8afb00142be5037800a53927ecc00525253e4e00294969ef70014a564f77800a463a634c00518d13a9e00293f09d3300148cc4e51800a5292721c00528d13876002946297db00145f64e1b800a4b423d3c0050f4d360600291809aaf00148b64c9f800a327a69dc005277d3456002934c9a1700149a04ce1800a338266ac0052615) (ReplayFast.packedGroup 6 0x38962ca858f01aa388e22b84889b4739f4ad18da2991b1e64575c1911f09176634a9586857738ec092811f1c59071e15d93d88233071c57585d902323232575c11b15d6388a66fc3af07523fa2646d29119bd10162028c8d1ccd388e71a83a51c6d2bae092811f1c460e9471243ad95d6578c1d883ad1b3d578e6c483b320d1578625a86f90ba1577e1108f96a10f20acaec4db18a6634e4415810117be36c425b506daa3e0ac2575d06d210e0ebc6d14acf959e11c45754d679ace340aaeec1f31a521822aedc30522b1576610f8f969f170ac40818f8aab8f16147cc558783ee1b8aa52c49924234d441584ec589123e62310cc0b05a5071e7628621038d33e6581853f1619071e0e38cf890eb484443a5477a27e246c5d252878c3a3f7a908d32d2b0d47b63448352a0333e940918e9a8303060480c4f95a3be52927b8cf611b46047c77048d59f2a4a1c7b848098b022022467c26105f1214e47188cf115e21f4429947711a941ce7eb8fd5074a354217fc2ff20e5461621d83849d3b12148c28a629ad34ec478f456f8ade3a741d28d6883a348440e84ecf96f243c4a734d99853247b26a7cd5307423552310c3af074a3b3a2b7cd991a9e18846d542bb8ade0aeaadec4570b1d4d3e3478689269d569643c8f84a0e307f410295a49f9f0ea48464d69a0fe41c43108fce8bf7187c2ed83a10bf535968178d6f075e4072660c6510bc10e2e1c58d65198235a2ac3c4db09aa2cc2ab0c645155d55166b7902f075240929c0c5a90b5640869a882aca033408480c491383ee244a946c10b14fd359694683a11ac90dd61b8860d06ea4f249a386f905524e02a9ec653207940866b583a520414a3e032928e9f0334ac7c08d26a8b31b742948d168bd73f1480490110c4217ac809499d95f2146c4ce40cf819e01824d2d5451349133e26791078a3a146429089b6899f1b9c37584cf1e62571c28d8b04819f246c1bb85310c8a4ecc8708041213e516404880a7019e04cc8834a9b89ae2bf254bca970a4214644b04a9792ba146c5014987930e148428c8982930f2a5c28d897e923f2a6c290898690cb43f4432851b123d52ce24b82a7068614424d0c51b0a3226825a0c9c30a362d02a56c85712820a1ca45544f989e52cc00e4971aac225c428c8974a72319447d74a6fa1ae10c24bbc9770a3629ba9c0c1fd213d430603a807121814b8e2378900a14701841bb94590406427a564c07500e209d2447c59b1926223c7c14ac785f652b24e0cd3b214600aa477d0fd11dd136659f851b1381133e26784d909a62bea267cac7099e2b228a9c651230d42f686b83ce97fb0ddc00e4be7860e390a535c23b14cf0be4a4294da94c751b460c867e94bf53e4acc8a0f83f20ac24b9c6451c8250ca34fc36329850a9e24b93910cc104b609682a70d3e135c535469f825a135c153869f0d6a1ae440f8789259e4b8c4d942a7a0d604b41538a0f09be135c265897314960c0c1b888c114c6146c52cc63122b1283e835812d054e137c26b84cb12e6292c50785210a3629645ea8a62941f0c0c533863322b1216e48d9509287a0ddcac3942a8583132cab442a7825a297c26b84df0d3e1ae440f87890d6a0a9c4f992cf24ce263a153c12d14be135c26e82c1054e2f9c34f86b9103e1e2440b84cb0d2623d41b887a1118203ac24c906b2b7a283c31b926710b626ac60c93e7184e2672507ca0f12be146ca9e4be78d3e132c508932d154a0c0431b8371002e44544608b2d935a146c5904a5f8d6a2cb4160c69f0d72207c3c492e30d3e04b426b906b0d6a26bc31982c092f308041b895468edf1ad441e42c18b362ff485e42a78d3e1ae4409876f05f60a9c18482c102422f9a15cd479103d04b6485812d0d7a207c3c4906b13b625e2096c90b20d604b44b48a5e825b41ac34f86b7103e1e24485812d2b6e513c4ed8988825b1ad416f890b20d60ab407a82ab03fe07e4100915327622e9409695a90d6a4e02096c69f0d6e207c3c494ef03a604b478d82b90659575e322836717e557560328d50aba7080461341bf837e0cb2ae8c1fd1079573e42b871512814e063d9861d270157360328d1aaa3f03fc07c8beca147051c851951ea2a7454c14782f2ab971fbc67092d2ab9301946b155c78a3e4aea52fc69f0d6e207c3c48a5eaa7b18c45dd49e785f60c044f343fd98060ff4a9e55c5874a35ba68ad1570c8e3452447c1f506aa223aa02d1dd18820fcca0255c39cfa368c0928f609a2b4d8468a496d86060bec4b6495786060c044ab54578c6e515aa9bcba504764832613cc27123654da7f6cfed25da309ca9bd53700c13cc6798899eaa8f469ca538edaa7af455c32393d72536551aadfc1c12b7d51ae1cc834b09694d36928946a9ca30a249a647b38d6a1eca6dec1011ca121ae6de886a919336f4464494b8a6a252a263c6a3098d51963479464a22f148c88b467fa8da19faab5d1352ad555a689a956883bb16ac0ee55c18c723a425ffc52917fd30363088c0c96db034c5b6505d804e41723e1c6f30f8551b62d2946c9b9301ac6e452138932484a7bdd0fd1ef5386e04f8e1aa8d714c4a354faf8c623eba01ec635007951961a89490a22f1bd4a3250478372445a70ed3331c39006631f80189db7455c8234e43a666390a353c6a71db5223e4a0888f239d56fe0e489c09303)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x525e0da9496a2ff16ac8bf49a18a2e268268ac2011a2951961009546985b117ca32479589321e52606cc0d18590bbe1bb82eeab1f1834ac74d25a42634922f1c6b10bc5472e35191caa48f4ec492352c18a4a4b027bdc5311ef5386e2988e1a9f2744d47c95497a92e2042a34c5ab28d146b6ab491ac868b01d41a245638d46158ab1bc1a70cc154d6a9a82daab3f1374acf562ba60a1532b09c0f7056110263288408a337466c88a51878ca6461a1acc407018e0d62adec6dd092e3142864c0a70b264322aa6c6511635133e267954cab5f56f42ca556d8a4a053ca595567842e0b6aa8fc497003a2e8c83753f98d1e547ca185357aace313c46083432a154d1e2a683f117d14c7635884f704860c8c7ac80b921914bbe0db8660a5cf137c26b898ea50314cc66a802b096255b27f6c3c70792162a73cc3711cf1276631e863b13b139e63069346974f1554334490ba50a4e2c1c18a428edf2f7c09d44cf9b5a084c8c6413b8276551c35a813b0562133c36f876f22ae585c93884ab25b5133e15884cf184e0da4255950b025a4bbc0049338899f04ec35a961682772f7c09d440d9b5a4d5a09dc12d184e2e9c20686b10b464d1c30690dd0ba20a747f686f10dea1be461e82ab12660fd471181d3265a1214267915927f256ec7ca813a881b1034480d37712d110360968c27174e4c747f68e7905560ac408180fb27622fb47ca921f103e1e248ac840d09965784460868914ce2a5c6d69281273910368ac8e790d6a103424b8d49121510368ac921f102a1d945338a97045627844808255081a56ba73cc959243e456440f87892c76125c4608d4909964b9c73c919ca63b2e9c158810301f61ad4b1b962b2c252e9e09686b506e22e9c36f93b105560ac493884ab0b4e4c7462882cd2c270a74a7bc61b1f2d2e9e0968c27174e1ac42d1961325de53dcb1a4ba7a43e207c3c4895906e2309c1b486b5053a3fb430d9159067e3e5c28a963b092e542ca5982af174e50a45b582baac7758e49ce8a96ac730c2c4c356378c36173ab1ad5ab056153de0018b7b00b94f0626892f4a5cf4b9ca7b4f75a7823dd29bcc0a326f158ce5ef961913e158c67db962fac4221440208094ac5b2dcc28492d2a39b02a404f80ab015a47347cb4b858fe62e12b15c1ef17da02ac10e54f5814a024a99ac07500e2027c05594f49423284499a5629816e0fc2b13d54b16e54cc62fc9330871b0e346aa521d86064872655c3011955589631e8c889daf3b5c7c1562385f252140a94b85a1d62e12b10d4e12679587e89a81011a460dcc1b0961d941e00aab0dcfb7234d58665ef95692aae55aab0bc9790c364f5ab0ad615137e14644d456158a42146c58655f9a1fa2304afc8c4eac27168c86e5611971e0aaa5fec4dd17f9583e15581f920412ff626b89ac879b435c1e640cf97fa033a9d9c52b2765583650c807b1605284626e84d7142158165aa81c51399567e26b8b2e89b3567c26c55138a6a544a6dcc8512c0a4d726acc57d1265353e31e8db899bf356466f8d4e9abb18c46ae55e9a3d610e2a50c6f529424f6caf4441d883a0f3aae2d0252b8a4072764cec92645582e4e885211639581e65b9355259554fe29596072a7d206634a8818ac1344940e355c78a56571c25e4e8586aa3522718c0cb2412165268cc30305f6262a5e7c471179d335e66b8e311a32046c7425551a1c200fca4e80910862029c6994e2392b6067c7118a44a4e30da49a8495b92b602dc9385277820649dc9a84a819602269c5408a9ea7f3256495d46218c420bd29e8d1f327a214324aec64112b9466635a84df23314fd607d810300561fccaa84039a7ea4fe401c4a07aade281c65185211395581e0cf8a44ac070724b01519b8cf2466a85ed0bd086127ae31c863d13d5518624b852502025182b02c0430129580e0e08962ac0318fc37653ef8c864f9a4e3c1c10392271a907d20f27dd57fe20a88c317d157f6966824129b54ff61b593fc848302d41209484abf709bc0be80929d13310446f81b505e936e618088069a3b0bec56242939c7a0a4a67acbd925891016202812b024233d2202cd1d02463a22070c40501c2046c6dc55f986c24d42afbc46f224d57d641a81c6abe70c0c4e955f18b2215c420d850a9acf52943ca935099cb18f431c8a2e8ecf12dc344876685770aec6b38ce4abdf35f47a381251cc5579618095e49cc32b4473055ed835242da522ca45039e1652af5c10329d139867308f45024a35eaaa8c1032aa157a68f5802aa66f57acaf49336abd740fc6b983ab208157a61d883a31ae928e6187830b147110ee21d9167a2ce10e2af3cb7921e24d2a04ac851012a028c8a250df8172437aaf2c2fb13dd47b62d491ed0bfd48ce36e9232abc747ec1e8418584ea061437d45b78b3216daad1c301060625aa828cd7d20a20ea4824545ba8b609c2a3dc61328f5424e449822d11992b3e8498aceab0f1bdc36b4dd19ba24032a99c63b0c722c62a74cba52b514f6628f8b04a3371a548cd53379af20e94822532f82b20f3a948cb5b0a7a2cf281dc87920754616350932ea0df4cdc2864fe990f23f8257dc4d709ba2bea485d19d121642827e7c3a120dd39f615581f92ae5399e37986dd0de2000ca1c91849c77187419f4e37aa6653a44c54e358b8e18626d5d07f1f9e36aa716c61b1fbd) (ReplayFast.packedGroup 6 0x16c2588c39019e016c16f86c90da20a7425195572a61016e02d80cf05be06443d88377189e0ac42e38e65090a1514083879915a236a473f8129211d016e06782df00b64f5c25986cd1a2d016e06782a905be0a742e6805b0e1a1b3474e80252bb1016e14e83770966121437d895b00b6115c2e784888b9b0a7415480cf05be174c37a86cd0d86173434795308ba70fcc154814d853a06443d8836906ee12ac25986fb00b6041c3cc8d61029a542ca9f898c829b1e640c88d610ba62634a01814d268e02e4aef498d8f3206442a28ad11ffa048c77245d3948a173e05295de819f55ac2e782df0ba61b443648fbb131a3e6427280cf0909263661c947d2ab61e640c884e5003a033c4c6854515a2581a2e9c5cf0ba608140fe8f64aac30eb44fa86c71f753d965d284b88ba70ac42e7c10105520b7c7b286d10d92174c2e786470d1e0a74a98c3871f2d3d9616f82a92a6255847b28c27090954c637a86cd0ba53d96ab082a907e60b7ca9886c71f7627d4a32829d0f3206440e988c10a8a2b4469b8f64aac30b7c3869560a66f0c6c99b8df59bea2752859c6452165558629595611182388ab26d1971cee5112b25c8c12a7d53560e094d4ac9311643324eed9fa63ef41728eeca65f1a24997503b832215149b7903a81af119406b444d9f3e11347d35647853601d446690931f7f0c2c7df5093a1262552b22c07511d22552b21c619049959065fc917904e558fe30586d4ac7b2dcc8d153d98d5e0ab49ec81fd055558ee35782ad01f64e84155563986c608ec9945637ac6e39646a4517f847645fa38ac2750e2a09da246c0a50172123408353959b5a4e54179448f8a76123ab1bc6470b4e07ec2e84e598d1e39645d252c1a1d64b02186c6a1061956cead98cdeaa8f0dc46a455198d5e1c3436a48c39186435c1cc834b0a1536be86b91250f6236ba668c6af19a1304628d85211696304458c5501814e4ba2a67c80300f21d9412c45f787d617da403c63d0ca6201aa5fc63d100d52f63299102a93f07044d64e398a6a191471c5489987a4d42a30c615053a512a5f9c2fb26c517de24e8bf30a4e17dc285544b8322512295ec6b12579512643c9002a6cf14849b352658d2a4992668c70d19a12c5e3578b16a85707e478f541783f20aaa7d7c65f297e3eba9ffc6511dad47b6af191eca7434e848a88cad05ae02d408853d9a7b24e54968d2d127414f6616b82d5299e2e228b3d16709094f368f583f48e13249c38451b9a37258da9adc53301fe4d6ca184acf8a8a4dbc2428acf10ea13ac842539181fe0dcca1853658b3214549d794171f5d4cbe3479448a5df302c9778f308ce319c4ae053018f2a33541bc80ff09794b9e45b837f0971425e32990968dc314f437052e3808252722b6c65d0ada10e28e4d1c92b813cc62928f30a58332cca2d4caf892632ba883c531293d41be58183831639268688389a09e63125c83749a19e6226849ec52bda4f2039c9d052a5814e11fc99752418dba4c02918c64904d2100a1e6c3cd045d2c5e00f80a91a8e2c5a89ecd470bce4d92854c0b905320e543044fad80ea54023d3d5190f4d3a6616f8e7c9ce714d40458e7286df14d4045836e9ca713aca15405580aa39d2677c36b11b12a0630483c30c01289e8549144940f14d40c493cd0019271693f8e99254a4b4a4bec68f291125de1e383cb0969257e16f960e92a341242ee8fac923f11f4296836b19de138c6a494f90b2a512c8cb843290f708e405d46bb92ee147c35d486590ca145c28d896290cb286c28f89608d77145c4ba45b786aa16da247c53d1355100e3b7840307fa268c1818951243d0ff61fe876f080618ec37595912a5a1b7c9d88699025a1ae440a881322d2429c18189af139648e465191a7294e26e44e484971fb10ff63b784030c7604b4204955d10ca148424b86dd1396487c40a881b1026207c8b48721214e1e2424794a7234e3f641fe89c8891f557436e849710ca25949ce9215060e247c17a94a9029e3f6450344098c764562201c409080656d4181921f0d3225f2204c12d0806469c158810308121aec18186eb0dd21a6490f895f10f64a4c5fe869913662714a77848e90f74ec427195eb14d621ec89e495f8806487c20483030dd24b9c34c929325c6266235dd3b10dbe0c0c18086eb0dd225a44af86bb24722054409896122d2429c24b8ca31fb255ea204c4030dd2260435d869d102a206c8b4872127fe56da201c40908061a6490f897d12a3207c3c4895092fb4a4c4d344098c72100c90f9159102a45a4158840912fa58e40e0923092fb5184a5e8a808813487c40f8789242a25fa201c12d0c7e1024aa388ef220e1a6490f86dd092e20548b4919d2582324c07d810308063f648d292bc881304b4aa3840927620ac48d381030dbe148490f88150fc225f4acd8a270b36394c1aa8403080e4e424bed21f102a45a4290863f092e44f47ec835506ae100c6a49241234a265a204c63f243e205440d91690e4225f4acd8a270b3610224bed21f103e1e24290863f092e44f490a897cab431a64ad04a27944e566a89ec00b144e273c90f86b1102a44f486e5391ac76138c46093912b3558ee9c8899892fb0d541ab8d4912f9551e31f9158a5e716649794f7b9ef6309a907c5af241d3cc68838f30a8ef0ddca3b54b38a4a52ca153c525054d)) (q (ReplayFast.packedGroup 6 0x16e16f805b0d5a053436f868b0636000c32e81cd0da23df4302845f052e510c11a41cd829a1a2c34682df00b61ab4a6c86df0636000c1ec83f308ce04fc37e862309864a120a6c2df00b605340e685a30c16136c15841cd829a0b7c067805b17be035c97d86ad039a0124415820703c607ac10f41cda8621a3c26d40d78a664bec35686cd0da21bec5ef855728d223648ca849909360124415837f292a1a04214842f031e0634428946f05e653340e690a901ae3932134c2690539033e16f805b0d5a0e1c36886cf0632136c34785a30b52033c024837f2aca209a067c2df070e1b440a6805b1cca1ab406794e7016e4d1a067c14d05be016c1c386d10632136c347800d1cca00740e984851f32033c7ca82ba89b71ab4348821f269e336c05c94e6870f053416f805b0d5a0c641c386d30dee1d9c69b84b703ce01249a7849b1d9d0f6e1d693c3038d0e1e18c81f505be016c0a6860b07b6074c627838709b6044c9be8011004e4b9a26dc03b1c32135426d8b2b165a26b434a8639129a2eea1c3c0cf1f2a0e1a1edc2df0d9a016c3058319029a313c8a591c7093214ac02486fb06fe10a4a9f4319829a0ac210fc69115ba4c220a6c10107e60aa416f814d0042027c05480ab039e086c10f86d1217e3e5a10fc0210156086c04f82a31d59053615482df00b61ab40a691a7020635620aec29d16e6035410f414d85be016c356814d0da61bdc386946927ea1a4486e802909564c241478a67173a57d41d6414d85be016c1f982a90d5a182c36691a7020615f434890dd2b2a12ac24c8401063205340ae8a6b0c960f6c7e6870087b727d432e83952a0210ca0aec6ad234e040c2be86912b2a12ac200815d09320f6c41a8485085a559499b86e5051e44ea1edc6ad234e040c2be86912b2a12ac200815d03a627d42f78eac82bb33a4a1d89f50bde48320a6c2df00b60aa41f9860b0d9a1ab48d381030afa1a4486e95950632100424c84a9095605741ed8a6714d60a3c11e864b029a284c41a927f22750f6e8d381030afa1a4424c84a9095643741ed858f0b2a20d42e79565085a4aa499b80b50485173e34884a921ba388a1edccfb16d60e544fa83db01a65324121933682bb111c0ae431986322b442a285cf14ce1c0414780b724fe56e22e7c1d327160c6c20290528633100425484ab0206388cb259565088e11e4a4e802f0632299c14792a12b710c669c5831b1fca10147f28b6b0486330a184d223277905765b28e24829b27d4b26865d0865016e02d86df0636000c1ec813f12161bf202dc05b226a016c05493b101560c6400f8113013e01c403982df039e053415d86d10076101470c815d10960c24427414d85be016c154814d0da2123685f91cc829b0aa402d82df2762008400790fd0156007c08980ad013e0a8c99a91cd0d9a185ca3b885309120534ab0438783a6173a136cf4d1ea60e9469340cfa7160c6c0e985451cc1016e02d82df019e09b41c3848d105707e441586cf0d9251cc67e482b8a664c046d8448d8552012430b82df053a3edc1038113091a07ac415438797be033a136c0cf00b6185c16f8bdf05520e1c67686cf0d923eec7cc8c57253a1614560826d1765315e2428fcd28de475c5034ac1a53a16145d9842d18ad0e1e0678bdf05520e1c2998d22925b2b04905438780b6033c5ef82a90c2e0b7c14e8fb7070e044c24686c9125a3054b19815515a24002496c6171cc9123672a8d611b45087e05c94c8819f1234496804900b60aa410f87b10c2e0b7c73280cf03f22e946718107116e1212067c2df055239947db8113019d20ae364953a891b016c10f892d091a20aa4c6c70d216920ae30b82df1cca074c8d38f64891b1ec430b82df096212cc083842b10563c9c4c6848d090a2dcc2148276931b185c386956513193c9e3d88617096212cc14e8f27091a577a793c29d0f62185c0838c530852421a415c1d319f616042148114843f24b402d861705be087c15480491cca074c1c381f9174a338c97395831055338e3648b849057074c62785cf8a8a2b442e743879f6e044c7d8421f8562016c496861705be12c42558ce3070e1b0cab2882b03221e6410f8f8499c724b425583f300b6185c16f829d005e338c7cb828f285202949748cc31e4d338e30b8b6b2bbd0e1e1c38ce2a8070bcc14592c49e2f0c6c7f34e7f85160bca496c2df125a1b2402d861709ca39fc1548fbb1e2e3e647e69347a3ba033a78bc01d0a8a185c568934706363c5a9a3ce8903a63ec630b82ba9cff39fc1584f6582260aea5cec31b0a8a2e7278bd38b20ad39fe16f892d09ca1b24367805b0c2e12942578fbb070e1bec6718f99090a111c7cb492d80b6185c16f892d1a6d358608e81291a0534de25c84bd0d121bdc3694cedac125582671c6171919263671294f2925b016c4c6861705be230449686f70e1a1b0c9fa85451f7629ac0e3831b173b4e2c5689056925b2304081898d0552185c16f86d32aca1a243d084b503a6151424286f92ac2516c568828f1ec656fc78b892d15cd26361f982a90c2e0b7c460898d0d123eec88281c703a62b442a2802f1ec656fc0fb8cec931b0a7430b87a1118212d429881d30a8a1214ab08ad11a6e3d8a2e9cb9d01e5173e02a8e1919c5033e0e982ba80b70b7c02d80cf0d9258622e6cc151f61033eab4805b819e) (q (ReplayFast.packedGroup 6 0x8eca638d1526c2561430d418595ae2b0c38480170c8e1b7c61c82010e1e0612467c1471f82233cb09470995ae2b0c4a788f726c21c24a638d150402489c76d861b107a1034b1c47098e1228ca579c7850e4221e4a2f470995ae2b0c579822b05e60be4183814b273a2d3c3bf90a70e112bce31e8af317c232aa579cad7158623dc4a7830705ea051c0808bdf27663062484cbe1217123de5af8909163a18fc47b8ad984562d7c5b18879165923de4848b1d15ae2b0c17982f9060e04c40a58b4f0a3223dc59d490996be2b5c561861515b2092c56b8ac30a5e253c840808f1f822bcc4a091a3290a07e4145890895e72b5c56182f10522443c151944a95b32b5c5618b5f183e0bcc5a78adb0a5e253c9808b3b0a7e2b6256dc23b04952b6656b8ac316be252c37a86df09c616442b98af51b5e184c76f4709967614fc3844ad795b227445f08ad695b3056c56c960b242a1e0456d8a332c2e4fcc5af4adba42a1e043b28ad9163a0bec321807b04aa08b45b14ad986160bec1938ad916be1e148f18b6295b32b64b0b8a3295b32b5c0fa81f7184e2d7a56bcad706160bec19387810fc2585c5af8f8316c52b5e51992150f021d949db8b6295ab1bb4569c78913b50dbe3248c9b06de572a54ecc9b25a5240e352890295230c2c6554a8b89a232ba544c6a30ca24c0a525c5d10de21a4218cd00f200e12fc80641cd863223520abc1cd2a71025604a8156942737d410f49f3a0fe3f3c846473389da1512385c02b0fe6528207fc0ff1749140e28185448bf704dc36e86df0bf6366493f859300061c2c146805c8bf71ccc4f986df0e021b743458685002a009c01483d921f2338437e86090bf6176c1d1833f171a188a399c0290e6601724f9c6df005227cc6358a1293e71b7c4f98d9914274e2c09f49f38d161a1436f82e70f3218241a48700837306e461b498f847208ec1bd89099426572a44dc53f04b9189e3eb805b0fa5188636b86ad0c2d1786356963e8bbf49ac903429784021dba031c19104ba1a8c3cc80630c3240f457a8af115ee0a5c54a840d076e0c1c179822b1dae07d47c2429786160bec92940638c321e6481e825d0d461ae403188a3102a206c8b48797052e0c2c12e85e115de2a4c2cc8f951136177a2f0c25d0a7e14dc2d085df098a3b9c7ca8c0b0cc22a2a14bc30715da2bcc185859b0c662a44313425d84ba17841db8ad684bb09742f08307061e0c2c5258a8905e636b4310425d8bc24d5402d82dd15b61ae440d881f24321e2414b876f03ea080415489f3273a48b490a822913b60c1c0de81c91512049408f898f05e62b4c7ca8e1f04ba2eca14bc05b05ba0a5a46bc2dd00b519e6206933e8bc3235c525867915120c2c2f048d78cf22a2418582fb153a193493d467995b22a7433c90df23e119e656c83070bc3235c2f08ad50c722a74326866b100620043f090a70e0e19e448485b495b3178456a8639153a19341798ad904562cb665294e291af0a5c2f0ca9d0c9a178459689f318be235c56d4c5f8d62168c30582dd053a317cb1f93390dea172c25587408bc32cb466d8ced15b627cc3568a4b153a193402d83010c7a1b543868ad30d4a0c3c64892610aba1782676cb2d13e62a74326941d2c49336e59689f30c7a2a74326860b15b650746444b2d84025104305876f15b5240e48183131b292a7654e8ad9165a336c3058ad50ca224244ef4cdb95b6336c4f089f2965b2b645968adb052e1ac42d1876f0c0207d41049234965b0b74328903c953b292c56c812d15b633b4525830f0ca22cb480187cb153933b656c860b15aa33ae31c8ce38ca2453c9ac4cdb8d6a336c100829699b71ad43b7861c852f2b6c56a921f10361c84a2a865115b1045625f84c51dc1035e66d84970d1a1a2414b860f01ae074c5b58cfb0a561c3427286d7238e338c08a90cf14260de4a7d81ab174a0e1c344956699c7139438684972a7d035e14b8ce30c1e1a3406b82ac852f336c24c849b0d1e1a343449105182a074c29982970da634dc37a8cf7031a050c0eb920b014a198c00b8eb3292a09da14bc689220a305424c868f0d1a139c98494e70bfe0a5c3449105182a074c299818d0b263932671ccdb0936125c344860b220a338c25184a103a60adc32394ec99c71264344868f181a182c984849b0d1a1b4c69b86f5292a502a66dc0ad015602a404f868d0d1207545e4870d09ca1b5c33195b905ba36020ead13503a9334e31a91a4999f0c2c54a4cc3840607ec0154c7b8a7a45ea62bc6872a6a4f4a227c4db1fe109fe036827f089d17e614b85f928512e7637a94d6965b194482c4b2b8dea0a7492f83e704e928960e28a2495bb14cc62785572a5e126c6dc4ad18dbe4ec47ec4ac1802e090a4d6d037286103969c380e4929b01c403b8436925f2c1c29f8afc921735b427a8d0c913304840918d2a90a75384340484fa3923dfa327c64f125d212e1b8956a881f1a5432187e10eca1cfc8c5840f04b120ae3228e8a8ecf197489287b108611c0618d8002887f138ca6243e1887e31ec1f046e5808220b4103443f887e0fec3c94667905a58822e7cffd09b73fcc75484bf1d45049e60a86671dc6199201dc03b1c32136c7f5812719d5136e70c8ccf19a5119e3f293bc86330e342618e951cd233c210fc4051d7d073675e8898829b0f3c2c584612695) (ReplayFast.packedGroup 6 0x2a32186ca3f156e083c2cc830c95eb183ca41831b1fce3b0c92f91dc861b520c1864af3ac1a26d256bc0c315b1291e554810b148d2b0e7ab8f51074a34aa548d28d166128ce2cd881887fb0fe41fe49c589ce4b3a38ec36b0a62138c2738bdf0202078c7db944f001a462438e8cff231d26a696d93508ebf18e432992f30ebe19a200dc651003526463768c630f1211a419781bd265524ee344849b274124de6eb8dd3098a36ca459c1c113351fc64e989bf07ba26a23eccdd91bc6088c66647b7aa46452403d8cf88f3708b454847938b4a17423c5c5210c861c6a398c30b13dd1cbe01295788e4f088c49d4719977a511c24f46a784720dba333c6510a6a19244e2457787e64df400644bf9c9e4fdc353448794be505caf5444d97b6307a224c4812265110e87080912262441a213c9b50706266a211cd472c8d0e261c485dd0e321e6a1f0d23728050cee49b8d70866b584402142eb8d2a51c214fc30104920aac14e81f518ba1c22146c30b0ca21a8c929428786020c3c929427d98824f549be850c84d72e2408880ef0971074662891f4834b1dbc43c8aea8343453416d419d84020a720ccd29f1e5d060e052828d187d057e2ea819081b70bc49d440cba8de1212063d4510a890316213852b090d014e25f825c8087031478d8d3d0332010c7d180c51e3616144968f8e80872b0c02180c51e36014c0e780c51e3606a474d815f187634f480c811b0b0e391406590b5232d014e0628f1b03a6010e0af80c51e362b0c0bf8e451a7a046c74d81a903ae057c0628f1b02fe391469e81291f4a060c5618c3b0b0e1bec0298f9d00861fc4217826b2451014e0af80c51e3605ec777817f1c8a34f40948fa50aea3e9c2c3855100a63e8427a83e080a730ec0628f1b02be060c37d8d3d018e05fc722817b1dde036c0ad819d1f3e110402984251a82199c7c6922916ee2da47cd419d82be11a40628f1b187634f40ce81a11c8a032c0bf91970c920cec80c81a508461bec2c381d2834b465c06587d9045d068669e819d1f3a031478d811b02523a6c7d281a903420f0c7d441a198163bbc1d7865d132209747d084611f4e13d429e83e0833b057c0628f1b158630ec0ce8e45023604a474d8fa503520eec8ee932f0f6243cc7d4419d82fe073c05b81a9177240620afc19d1d36057c7ce8d3d2032046c2588e44833b3e3c0628f1b158606a46888c0b1c8a34f4094819d1f4a0684275852b031a073a0d0c1a9224615da0cec0c51e363444722815f1f3a04a47d283c91f5106667d2901902523444722415f9bb6102c1aa8469018a3c6c7c7815f16d206620afc0c51e36057c69e840b033a09245d0872f0eb61e4c2a8892c833b031478d8b691f36057c69e804d018601a456181d102b622ec393878b053e496c13c8287051a1e8c0d28f8d1f5606840ce8fa7066a3a6c7778fa101da54920e8c0c51e362da47cd815f1a7a013420580c300d22b0c0e887b70f6a1cc414f8279050e0a343d181a51f1a3eac0d0819d1f4e0cd474d8eef198a3e820e8c7930aa207420cccf9b00e601d403b93331dde3e3421982e51165057e22284431f56327c7d340c59a7a06f4092812b05d639147d280e715ae3e9c06281130222302c95e80b71dde209486b839b1f3a3e841df84f508923e8a062c1bd02563e9456b8fa7024a3914175844d15e628cc08084b11f3a00c40da8f9b1dde01ac0cc80c5009a0bd41558f8f238a496c11f8ddb049209f40af92b0946706f45194af3837a302c1754ad98816303c45d4ad79e362b5c69e44ed89da47da561cf8f01a22b0a56bc2eb024a2df47224ac3814634f478d8a3385d604945c48e4493a31a5431c873a938b166c0478c7108d23eba4c7d215252e31f2493cf6b05523f4a47bc3eb0e711f0e3738651174e4c7a3b9cc1f060e175c29b88c88e0f487c185871e8aab155433746058c02181423192a08cfb06b490542e98b361b9c3758e6d0cfa0ba233fc67f051a271233fc85726e6468a09dcc1902750f7e67d8b6b1c9a0f7c079436781de1c7207ec08f0e0e2f2c3b880e901fa4e34a3994591c7233fc8b780b5016e399c123963c81fb03f4100894081fb03f4377870717961dc407480730cfe330c1b391eb239d19fe3838bcb0ee203a403988570cfe0dec5f694c306ce00ac11d87c28cff215c14387070ee203f4377814b2c5a522a07ec70717961dc407480730ee619fc35f80fc8f87497c8a247738f861c1c5e5877101d201cc0478cc306ce1dcc8e788f71f92451247bc70717961dc40748073198651b435f808f0ee61f0c0a1898f0e1d1f0e3438e5b0e0e2f2c3b880e900e6023c4a091a303f6330c92f95cb0ee62dcc73f91448e0f0804ae741ed8dbe3f248a340fd811e191c1008c39298e345497e894120da174407e836d06ce186c01595cf046257440f692a10f8656e46284185830a1c1cae988f6830b2d7c31c8ad910f22b5c561818513a20c0c1798307124e494a383c8f70e0e1a54b0b8b5e8e0f2d8c58e88f7030a582c4e883032a1a585c56b8ac3214e19443b48b5f29c608ac1798307124e1c1a4a7c4970a4a1e549e38e4291ef28cc579818513b62742384c63d26fd06163848ad71586005c4a7818506aa197e29981011a4506163848b59030a2d7c56b8ac30e1e252c58e84710cbe2d8a0c2c70915ae2b0c4a78017030a)))) (q (q (ReplayFast.packedGroup 6 0x2f84723408589c2154c28a84cb01fa023c324879509ae021487090ad165d1386626855309c20e3400b80390eee135c5908b2f09e24eea1c6d37725c90cf619e886513c24b9219ec6930d7a20541c6952909c20c1495d86370679138691f8a1a871b123c29e853b020a515c593438991362b8a19bc497003a1084288405991aa0e340e684e10f8a460c19b805885070a0c1c44b97987a583a5c6c4e711ad2b561818ad496fb530c14e465fa26a197a5abc65116ad2d8e18086410eca51fc9f44b5f85363ffa5acc6ad2271208634a8820969f184468a4b3b8a565664acb4b1d892e45049ab4af58cd2393a578c31b11ae3f4a577c20127352bb636e919124e51e6e31b879a95d706ac5b5832095cb1a2456fc8d70dad2b3e60684e50e1a14ac89a810114be2b7432591be9597236408094b4958f30343134abb85ba58ea38ac6f50e2a5262505cfb514150a1e352828683db1b740f64ab986e258da55bc53326012ad6299961e91b70c0446d4aa58b564c2a54cc91b153106de0db9418951f0644a3d4a8d8b565772528c5252a3d28fe29695f085df554c1774359875e0d62505d0f92b1d27a634695b8932b18eca8349858dba58ca46dc63d04a922f63188cc091674ec49f6488fa80a3aba41cc6dd0bf64f2a3d9c633111d1e2e14e8fd28d074ec4abf92cc870f1a0c52887b315e20e1c572878b13ee189c4ca478b870e2b9438cc53d04b90e1e3c586830f662bc43868a51061e1c6436f84e5076e2bb435683870dad1e2e34187b30c4e2bc2341c78b0d061f6616e8cd08d071e2c38c8ae50fb20b749f882ab055a03d4313899506060cbc3c087491c7e04c417a8683060e2bbc62e94fe8f171c8c5784719951e1e2c38c471f8d321c7c35c47d995ca236c28b851f0a3a2b7c4ca8acb183e052c66e8497270a51bc8238bef07d60be465a8d0a8e471a643ec878b0e4644523ecc6e726d62bba391c303132a1c8c936478b8c622bba391c30b151e1a6435c8307183e0bcc56f822b04ba48e49888aee8e330bec1858aef0ca23972354cc0922111a6e08d8edc8cd3166431c8653106e20e441d87e10f761c84ae0887f074219a2327c64f0e6916363548653050d0f9e1b5847d1a92138c48f8b9d092e4ba48cb858c861b0aec16395ee832716142e640d19d56357c08d8e548163013c158861d03fa4d7c9d882ad05be1b7c30d8ba52671013e080804f2952013c01a849701621cbc06882a903263a2467a8b6b1e46354408f8ea08327013c24b80b10e5e0344154803527621b7c7ec8e2c81a34ec436f80d11fb220f2058c04f092e0c3415582df01a2476c05840d18556064c16f40b1861a0aac16f804f092e00d436f8e43058a034499c80b0810f1c6404383e906290c3601a82a904024a1a13ad39d0602329c3c0404f809e0aa4186861d0ede09d436f82df26721ac4b0c8fb9095612942548acf20be1bd4711430d84ea013c15482df006a4ec436f8f97042e522213ac04f05be0aa40c9c0350c3610347cb40d1806a53da027c1010556013c0f480d1040257f2068c035250d013e0808a66806b0a7492f8035055a0aac12d820105f2500c30e830d009e1f4ca6d404f85560ab402293b103f203a492081912bfe40f4aa28798806b0a749d8925f04620b7c1f380cd006a42ac30e80d105e60b1c02782a90575013e14e93b124be08c416f83e7019a00d4855861d05e60b1416482f9014a0ac413a80e90cc62f7c08192312ab2569201ac2df053a4ec436f825f04b608ec01a861d1c820df430d4035806a0bd416f829d04620c349d8925f07ce033412f825b04760ac402780a50cc603445ef94a526a2536c20191db2bfe061443c8dad1a0e36ac459404f85624ec429891d51acd00d611893b124be0b7c1f380a5053a198c12d823b04be033406880bd061a0b2416282c701b61a6c14e8249046200d430093e50c0500d657587990fb200d4032804f1b3e35140c9844508de2e5a34dc6df0c3a39042de861b21921a421f3c3152b250c36118925f01aa2dcc1f3912082d708c4a10412f860a1e2a01cc039025e2ad40b5830d157505ae01c812c825f00e40978c0d163900e609780391576487c40a881f0eca1e2434d8ab50ede0a5c0fa89e9158e48b431e915904b205ac42589848d3700e455d921f10361c84a2a8651157100e609782dd0d360ab49cd81f50072183c7ef925f125a2e24a954039956a0b743578039156d1a6e09782dd244e184489b42818c165102097c28115762a3439188bd156e1a6c35b881b243204bc3b781f5141522f651f828115761c8c09788bd0ede07d435e881b243208140fe8ba5267200041144a998a62428a51fcb1d05032d3c391812f167628fc1408af4947f28fc0978b3b156e083c5468a9908de18ec33788050eb201941134281951a0194552812f0c8a0ddc15b8ab707060a046a886d11abd0a06674829d125a08c43f7839b0502348257aca8d00ca2a9455b83831ab608c41cd8d8e8e472a3426a8aa4825f2ad40978b4f061b2bd4186412f951a019455a8abb09be1af440e872316b20d541ab8a991ca603d40808281025d2d6655d869919262ae25a7ca8d05ba1f4c0e982812b992cee3059441053a28fc1878f16963b04b455d4af5947e2c74552805b02162bd258ecb1d09ce2a340329483165b0c6c6b14b1d8db2520c18d860f2b92) (q (ReplayFast.packedGroup 6 0x1a46e181ed253a098c38694730a5e1f040a59371070a4db49e680a70b1646c436487e505651f06386852f048e1424283914b174613942c7442f9bc2385c2ee8e08848f3f2480b914483db01bc034806d0dbe1b745fa8247175207b45da424797ea45bc36e86df011e480421780db048e000c05c8384885f2fd48af806f00da2f7462a87e32a2a31621afc70d00de01a4036835f17ea480c5d48c552402439ca8a91b086bf0d7c31344259c560ac220fc8d705590d7e56784e902024a74297870d00d601bc418847d13563a3c22387c11296107c1af817b084a3c3c68981291c5d0d7e0c68433290e0d7c3ab441f80de01a420f842f1be5221e664811f1b751f06037806900da221c49e88db18523082352c8710d4a2fea3aed1a111291c8e654922c83db405c0f6471d9a862fd22ebd0c31841102628f851d10a90d66037806900da2c3c60b8c2085833f6430a412f803e009cb078fb68097012c55d81848097012c0979377146104be90f881f0f12550c025812f0ede07d490f88150eca1f04179404b852e012a097d21f103e1e2440b881506b20b04226812e8583102450a921f103e1e24160926713910b0690f881f0f12205416089b086b3102450a921f103e1e2438e85d70e46205418089210a36206c3909219102a1d943f0875d231607dc8cf909d0b3a0d641144723945648b49ce89db037a0c1c7c989c88baf487c38e88170d26175c5158b1506024fba2ebd21f0e3a102440a8a1515fe0c0428c89208813487c40a87e100961024391871d247214fc3738519134a175c3e98b15060e52e433c47238812012c90f881f0f12205c40a812f825e0214391412f8d2628ac58a939d025e0c1c60f89c88e471f8423d840303ea3e0c4d744098096487c40f8789102a1c8c20495a1135f28c416089ce8e47012c12584088e3b207c3c488150eca287c5a3830125b1012e0258dbd243e207c3c484092b42276c4e74409a6ee2d72025c04b0e3a272458a956f0606102238ed21f12ce07d440a87e1010a1c72025d21f12ce07d440d8721102a1f8432f853306aa233c55a804b0e462d748a98b1492cf0ac408084028e3b549c7c185bb16360d54888865f139d0ff632082490d6a259c1fe89af243e20543f089b30a6616bc08094b9056226140fa8fb710a216ec045835511b21c748da49b3a43e20543f083fd0a66259c32082490b5e0404a5c82b1130a58c24d7d06b07f9262608089c515b90ff64b3921f103e1e2434c83fd242a45dc4c4496787fa5304096921f102a207c3c48bfd2962259c54192e492cf092424b94a90e5e2b449d3871313850ff690f8815103e1e24160cb632459041608283fd03ea0b04180921f081e2052082c3fd03ea0b0409686b50c7e49f44d7896312ce487c28e86b1103a1eac4f89603020a28442b249af8c7e0ff40fa85210606466a160c3f92a5a4adc1608965144a0fe4349832f0f02492c39f42c18c860fe495b82c0935711f473b499d9c963a8408d8d508e031b7c38048bd8d4a22f2497c08f22ce1fba488c0d5090a19248b348d585be074c79d812d138d066618d8198914725e430a489ba88e00aa270d3b109c200aa44cc619067d0e367b8889907191c9e393833a8f8b315c5be4553a8ce005a278cd5d27be03f497c44e183d246ac87f44dd89ba22fa26fc221039910761e0954084e30a3c5d7827086bf0d7c013853507d6107442844dd88c22dc430790e489af029492b438d9a0604ac7494203820e1ec41d64085810a132c35a84e1071a080cac69569052e2ff450886372bb5080e26e84cb09ae1dbc29582032ad20a5c0fe820509be12dc61888d31749137eafe895889bb0e340428a5889af0e340428a5909c2137c26e852b071a080c04284cb243e20543e484d7192a2f7c08084f12b0212dc99e8add27121244098912d216224ba278cbdf0cbe44d40fc959889af5644a9693b1167629ac52f438dab3e132c26f84dd09c20e341b887a1093612643b784d712223062270c085237a4ddc26b86e90996487c40a87e106062b2c4d94203a6ee080a160d52d22b1080e10184cb09be230426e837105820e3626b8b348583487c40a87e1232a2304627804721fa0d84a5980e900560dc41aa840303f215a49f042038996137c5ea84dc810b0214265919504050216042838d05821464265820309ae2c0485688d8810b02141018c9509be137626b825c871b132c0428203071a3254ab49198871b132c10195690582146454d42c18582080c34c86b9102a1f841c684d397c23e0a1c6c4d7164d0b0610182c109ae2c8a101c4d704060e34ad682030996135c26e89ab135e1464269899c89bb148428d8af91646134e3ca891b287a126c09d438d9366146c593420389960e349bb88c1040613742698b3513660ddc2908b0089bb0e1c4cc83771599080e26588c106aa1b9c34c921f102a1f842d9859709ae080a1c6c4d709961b7487e8c4f092e23045ea8b1d008e0d541b08371080655b40158d8303d61a5cac482038dce04b464995bd00162ce2042c203010a080c26586b510ea23041aa8497189e43f436e8bd506c20dc458e919d080655b495b8d830d2e324a101c4cb232a4cb426e84cb09ae2c8428c8cef15f5021604288a30ca24b92042c38d09c2132c35a808511de13c484c876f03f6080c3d3887489e3021450b86e70b36) (ReplayFast.packedGroup 6 0x45e0c781170a6e0274035806900da091c0a2875c848f01ac03686a510ed063e0c7811706721abc5fa806700d601a43a080f705ba4e6c6e291eb1832447a0c7c1170672063c035806d03923ba433e8ef4822f0274035806d022e22145eb8876822f045c037806900da091c46d8763214e1da483288c4848f045c035806d05fa0bb43bb82458f0248520f8c06900da236a090c62b0ce61bb208bc11702420c3c0f8824502fb05f43a041f1861e07c4122c30b112907c6034806d05ba379208bc121013a01a49018711064640545608247016a05242848f590d5e1ab408b90d704ae07c421782450e0637742ee8e00848b38147058dbf098a4a120f8c09d02fa1092090c09d05660c8c04e82b30e2201ac5608245017200a40f88eb304ae435c15f831d22c601ac78481210a7a13f218ed1630e2201ac18e85dd0e063bc218ed16300d61c0c78242bf9e263bcc2ee8f0a831f02740c742b380da01ac04e829d1de9063e035806900da00e44428145978e1de41f288da824301ac037806d0072221449a8bc70c6e430c314409d857e02741598dc900d201bc0368deb02420514701914d1afd051603782b300d202740a283251c25051604e806900de0acc0908dc91836380c15f8145035e36ec0c78e0f09fa1314703834f00d201bc036831d1bd50d3e034806f0bd23842192c18f069d0afe0a28121013a0acc0c7806900de02e46e481af1b76383c8f98e03057e118c1f78e06857f01bc0348384856704840a282bf017202dc22f831f064a0aca15fc18f0242051404e82bf056645841b7806900da306c6f385032346497c1ce450380da01a48b081af1b6a37bc2c48de907df131427e439da28a009c07490d917960fba1b7c0b5144d0ace04e916100d201b45d48121028a0acc91d831b2346141a159c09d031e0aca15fc121028a30bc15f8bf9064b091c0c7809d00d601a46e583251b990d1616e8dc4857f04840a28fc885231ce40c6418f828a1512090c145013a063c14882bf0a8e048215fc06b00d201b405180b7028637043b88c7505e9048604e8145031e0a4429a94a300d601a403681211b82372c3b8818d04724bfcad88dcd068a0afc19083258e06371a15fd2a3182a34ca090c18f28de0274034806d064a0bc48d18de524160afc3678dcf1b6a04846f64325a8ce0c9405280b911650c960a3809d028a063ca3794a3064a1fbcae58e73008e1c52192c067028e0dbc36f82910a6a51bc03484191222544c8f586bf1bed0a46a51806700de01a4036915d1bd6372411d82390286036c8fd8a9d1c06384c869834e831f0a440c742b380d201b46f88def0e06379a0c7c09d00d20acc0a2806f00da37ac6e482f11c060e7460a818f1baa145419285031c1d0c96035806f00d201b43818e1308b238342ae88f3123224d4192863502c50e7604e806900de37240368deb05e2380c0a1814507390ace14882b2873b01a4037806d1bd64a842a583859c260d3e3818e0e856702746e48145028e050c03780691b92488c6ea8111110d0a4636f8145070a3e1c1fa834f2546437c17a814505661b220a2c09d0a5205140a5818b182a019c0a58dc900d601b40348dc104760a4469885292516062a148c8f717fd0516148809d028a14a40338771031a3724ae783eb0739051603386dd0cfe47bc3249473028a5904282850907d639f436194ad21d648ba282c06f00d2380c70987030dfe1944035806d17f6231227ec30b11690e761548e7c852302741af8145092e14a436e806f00d201b41488deb17d238f40ca8d29018e11846ef8bad0172095c356948a86bf14a40c58661035a3cc2148c6dd06be1b2204ec09d011e0a4448c84fd0a7e2412148c06f0f5a23b433d88f8813b02740478529073a1f042948089011e01ac037806d0a0a1f8c4168f0d1df23c1c1488bf927a202dc868482d80d601b423888b1178e1dec41f920711d51f8e04787e308e20c2c45847e380d601b477c826524663c043668f108f8322a49bc93ac8a0b14a4033905d2802226c24e92a3248d0e76294809d0112023c037806d21f60e744359401126a14143288c2125461e74452883b1ff10e76035806f00da1f0204ec06b00de01b404e814b073a1f0649a80391842430c5e3439d8296023c1ce44fd80d623cc49a84fd12310276047806b0f8223cc49a89190ca2146404e89048f83023c159c2b30f5b01bc0348b0f06b21eb43e38d0e86bf0acc0a5835e8d9301ac037806d126a30843fe879d0ef620ec5e39359007222940a585078d5e4f321cec2b306bf01ac037806900da2c3c3d691d906b20ba65e388c4856701ac037806d11f2308433d87fd11da1dec0a58bc71161097e035806f00da1c34297835f03da4a7412f882d04ca0ba477b817d02f63c841598fd102563532159c4e911ae0aca174c1ed253a0994386947300d601b41ce9371070a0fd417480b7004e05ec364439d8e1a07b4a39929d04ca01ac036905d073a141c2a186c982223a04035806d1a12048c2728efa873b1c340f6852f105a0ba40e5839d05610ba6297870d0b1e46c42748bb684bf1c340f694730a5e211c037806900da097c8b0951b238237a4364814b0a0e37bc6058db5098a241c45a890f05f60c2ca16865105d11b26a8d870d26e24db4272858a84bf01a403786c903da4a7412f8df28d9307b494e825f00d6))) (q (ReplayFast.packedGroup 6 0x5d447c863f00de01a46a488e106ae11bc209406b80da05d447c806b00de124424b89230a3213fa08bc14500da05d447c863f00ce01bc03483fd126a222c28e81170d7a20543a487af179a105c434808386aa197a036c14500ce020c0364117810a019a036c0670d6a01ac034806d243e20543a487650eee236c5e3888b118a192408b89350e1e2f3494c8868822f019c035806d243e20543bb8bc7118a01a43b288db11161f24037811710d2072c15f411780ce04b4035806d243e2054034876511b6222c08b87490fc2205c0a286390d260c0c5dd851b1246125c0b182570d621a442cb85b303820d5479a816e82c7051431c8067243e205434988171776146c49184970fc2243c40d87972b824bcc1aa8d4911c105160338175127a487c40a876503e20a5c44541218c621cfa08bc1ed0e39027635892951daa00aa044d21f00cd020e90f8bd31895019e044806701060c0c04e806b00d2070408b8871242e1e043a48bcd02e605bc442851b01ea2224441411780ce022404e82dd022e3344442411780ce02240418bcd0ea21f749e088808113020c181806b00d201b4044872304aa1b9c0b9874f0f0e48b2044c1c10107020c044886100ce2114180817c8113020c0338845013a01a4036870d0a5613948958849061e426c13a93e31099019e08b806700d601bc090891901121d1c3e38c431209022608b812100ce051448c851b060601ac034808882430274386814500ce01ac037806d05661ff43fd877b0f520ba409082ed0a360c0c318816285db019c035806f00da24741818bc71b0e22e428a85211b6e23b2090c067028a027438682b30ffa1d44041871d05da048485988ec85db019c0a282b30ff61ea4174876900d601bc28d84ff0cea0c0c318873a8567019c037806d05663084174c06b00de0afe4918c43121d0ace037806d0f8e0acc6108067124624f4181851b13a10ace3e8877b013a1c34035806d0c8e0acc5e388c50a5646fa159c09d00de01b431682b2828b020c037806d028a1f343ce8c2110d10516033808310ba01ac0378c4310b1045e033808300d601bc08b885d180a05143e688490f3a02740418aef10c6312c43441178606045a159c28104ad045e28f8067013a01ac037806d179a07143a3874f0f8e1e1c602811715de24746c38922822f045c19442478d2a58020c7d5031531021e34a8e4880cf019c041806f00da021c0c788690bae091a0c7c06b00de01b45e6874d0e8e1e748ec8c2105d1021e033806f00da021c61087fd0ea21dec0c78121048f020c035806d178e21320c7c06f00da30843fe877b013a020c38e806b178e00e44c688b0810f019c04e80830e3a01ac0368869118a24d45e387790ef61e4441f914304ae2f244708087131a23e2043c06f00d214845f8406784920274041871d00ce021c0ba886911f224d418185210c76148c6298d010fb21a5495688aa82eb01bc03686311842053e3288ca4824301ac03483030a420222043c409024218c41ac808710a9048643488f9179a2f145e8408780de01b41818bcd0e9a1d443ce812080cf125c04e852701061c743248c530566063c04382470d42095c34b809d0a4e020c38e864918a6019c0ba4087813a019c0358069004a0044013814f1c3a4c1446f80870689091e0c78537013a149c041871d0c92314c12342b38a4e0fac1b2957d0bed091e041806f00da0acc3fa8c20831f027429380830e3a192462991e70a16091c0c782b390d224d418181c5179a1d3c3c3832e848f149c041871d013a192462991e70a160fac03386970d42095c0bac1752abd063e1f5809d0a4e020c38e864918a601bc0368e6f060e390c0bac08d0c92149c9a692b506f2386c21d409d810601bc034806d10da02740ba85150a3e148449c88fd092e4e5c48a86a3031e22444a98c211cde19443ce8307061620ec46587051b6e253c17a8537222e138c2c38e43072a302c04681c1126d063e037806900da236c3b18769057d05d6041886d060601ac034806d02ea224446d876b0e9e02220bac953010621b4181806f00da18c40ba8d8b0e7505d6037806d010621b41818d87128618c403580690ce618ac3fe8c390ea205d204ec08310da01ac03489290a360c0c044808310da146c035806f0e8e1f1c27f8493122902260e081728107020c3b18769013a0c8a041c09d010607c44484083813a01ac034806d048e0acc0a58953010637046e492ff0ca23732041c09d048e0acc4a982ed0f3a20ec0c780670112020c43585370a82150c60080bb115a08e489042b3813a24a415987cd0f3a0c8e1768952863b138c3d342ed80de01b461041cb811e019c0a5910f0ee237248b081cb07d221ea123c09d11960274123806d0ef21e7403782bf9842254a159c09d00d601bc6218914848f01ac0368bc6831f02740c788911272019c035806d0392091c494825f0eea232a12fcc47210208ec24f939e848f027449c81c900d62a2c48a418f813a0c0449c817d80d201b49a187810eca236a04ec25f01390516187806b00de301490d93dc822f0c3c44f409d813a005c0a282dd028a045c035806f00d237ec0be8efe828b045c04e806f00d201b418d8145112a0c3c7e58e0322ca3f8a0a2c09d00d601b45e3877b107e0514452920711390516035806d178e1dec41f877907ca07c444292e11101) (q (ReplayFast.packedGroup 6 0xb7445b84eb0c9255940ef90f70619095616e88b709d619240029453000608640e895650bf216442f385731dbe4144128c7031b55090602480211a72081c32490c083d703c416e80050b8207f42e38201279e17fc16290dd2aa6543c001837d2aae4ec4b2388d316bd03c607886b124f20b5c6a382ab042e1ac409b949506fa04ba078c00503d60b5ca6982d30d5e36b417982ab009238d465681e72a8a02ac05280b5017203c40f18011004e4c84ab98b6b1cea13ac258852b0ae2174a11ac085206907ae0f582350c3507ae0f582358d5e0b648a8939a83d707ac02782ac83d700148a691e901e22dec7ef40f1aa8a04dca6480c50df640946b783ab206a160c275401194c61222002c25101e207ac0088341000a08d44208ecf009252aa008c341000a08d4420801f002250943d891e905b617d4a654235908204dc57682db23d208d20f5c251000a0d04420824103d603bca12865d0d2247a400142418d161a3c12880f1000a0d044208355070250943d88c0b03d602e48f485e50bfa168ca47801101ce0b54a0892e705ba14c426584eb0462586c32482e303be090435e881b0f1a01941da424185ba35741868ecd258601943cf40f184a2009407881eba84a02dc08840f1a84a00141a0884123d20b6c10b8398800b1b7c1a0884104ae001412a8241259a1cbc07880e9028e1a4415885c102a50016002942508c60d040ee8398800b0d049d886df108202c49cd874103d6001212bc34104ae0d049d886df1082098c17982f904e20ab41588c39141e0b1c63480f1028e2e141ef90f3057509c61a0804f276209c2131c3412762098c138c2dd2c1d098e1a0884104760954027801106820ac461c911f01120dfc298856c84ab4ec436f802b18d252aa128c2550052009c011834b002a0d2413180031fb20e6c05c821d016e413c053912516f21abc12883ad09d614ac84f82a905463e5a128c2550692098c001825116f1098e12a834b002a009c0118263026e2de47ec912504a23592131c349059200245bc425584ae095416e82750162098c6a38275062a118c1388255058a0b74420839909d64c240ee935112f909d613191e9072909c613880b7072909c612a8835075a098c16e8395017202c418f4263908219741ca8399000602dc13183db0bde17948714263872a02dc32e800304aa0b7442084eb04c6066c5c4897c84c70e54056865d00060e6442082db0bde17f410b84a5028a07940684235846a002212ac83504a9095e053839484ab0e646b28137108243cc2f285ef26a61cdc5c9927884a31abc2f6861a844f2e3c13841f186ee05f20f6d0df1721072e18d87cb07c10656155949305e505f638684e515ca1e820bac53b0a7e29920b9cd2d168905be2a98d3a82c72d1c5e48b3e828b529c5d241359e461f4c0e94117a2ea0fc2063c34906a21822044c2630d0101be1b08e4280db01cc04f80a9015a44d487e93b1119a21bc4958135122e153c29f81cf03823baa01bc979109600dc87e93b11236224c437892b11fe424c463403786e2212c4bc806d020603ec01b8bed0d121a3424b84990952129460c885b1cf231142e89317032221e4b0a81850dea1a84037814d08d2440c3db829d1bf101be98b936f0a8a423c7c48e17196e284412892ca80db0dc44bc884b29f20074034d36f0a8a271c0e9829d1e5100de1b88d49006e4dbc1b88d49109625e403482a9138e074c6cb406986e2352401b85250a6e142c037929112f20fac98b884b00d20f6407d8e79030a21e42d086250ed2212c4bc95a300da1cea037c525006e14dc28583d906e2352407d884b12f230646138e79262e4a44034818510f2168431295a300da2faa01bc0fb02062fb41b88d491096022436e92ef006e306473c8a4b0556064443c86b305921f144e381d31e5900de1b88d4901f6022497788c102062fb44258979006e309c7c58e79188a4c5c03483c3032221e41a983ed00de36a470b8ee5023e2bcc0e9829d1e4901be0c286a106e23524425897906722e4417a8e3700de4b2a01bc3711a924bbc292884b12f216bc1548037032a4ba47bd8b99022e0d4c1c780c6822f0dc46a4897907da0d242a683d124b649fc3068fe8806f0cc446084cb0a4a35241cf86610a16320480d83eb06924c5ca2290231bfe00dc1ae878f0e561ee408b902d19e61104061840b117645f423a4117aa96355c75b408986e2352442592d502062fb44bc8545011230646138f8b1cf257841fa9317032221e452594eb210632dc34b908b0fe24b2c1828cf281130dc46a4854510964b544bc8029022e061404486a1184e4c5c0c88879196e57f471b92ca822f0dc41c88a0b06a502261b88d49055240ea037c371109625e4211806d004a03ec24d95a9003a53944e381d326de308a036c84b12f201b401484992b52271c0e9829d182501b64bc8c191cf2064414e887918ed01ae9c787ed0f2e45a441d8ca280031a541c3806b0d2a0e1c4738001053a01b435885a32672586486e849b09324eac5d2899b0712306410b81c118de3c540d688bf033e2a32036c61b18e501ae000946518724f5c2de84ab18a2186a034ccbd2141019e028804d044d002e0448815028a01b40ba88f90c7e019c096806f00d21f843d7806b06aa002c2d9841704ae165c28c86b121ba248a035c7c900d61ebc08b814500da) (ReplayFast.packedGroup 6 0x15bc518914313d903b60608011018a015405580e70b2205742c182a905ba002400280ed08f210b420d90b5008e013c98e8aa5049a03cc2d481070ade22349a841078be63e5a079c6b1279e55242ff40ed8d62030400880c500aa02ac073859105520b74002804f126605742d585a90b46192c30e8fad05261ce4904826e81cf004406282a905ba00240028f990c3a3904323829d19bd031602a80c10156004400480050562039c06285911f3220bc10281fd2672168c29586fb0b0e046407781110152532a062c0e700220ac416e8009000a03b430e8005001202ac02a8f990b0a0312076c5a30b8a4f3c7cc8717043247ea073c011056202ac16e8009000a14ac25d84990936039c10281fd183243c430d809f12363b12073c05500220b7405580090182001430c8f992b8e1644062cac302ba030e72a81251abd0156008800905ba02ac00289f5038e015406191c7055239040ae8d528187002400281c713ea004416e80c3055239040ae8bb081870ac40048005038e004416e861d01da01540048005038e27d406080ab0b8a03142c083ab01ce030a076c009000a071c00882dd10b61872073c1251cd5015600480050156004416e805501ce471a062c0c513e9039e0e389f50552011c062c16b1762355202ac009000a071c4fa801105ba0e941d180550552011c0b58d5a80ab0e8c0048005038e27d406080ab00220b7415880c50a5a1874058861b187208140fe85c50b7e42cc358858127b63c7c02a81af2772062438540c58022002400281c713ea030405582dd018a14bc5c0861d0162186ca0d8c39040a07f42e285bf0d624ce499e85811e3e120c8a240c58022002400281c713ea030416e861d0c36506c2e285bf0d6220240cd805481831bcc378868d00220b74004833f1f6612ea055c01105ba13ac00882dd015621d431140ab80220b740048005018202ac15489f5038e11a406281d310ea030c4e3861d1872416cb0140c5818200240028011015627d416e8485038e18742e290c681870024002826c81570304004800513ea004416e80c10012001405581c68183004416e84ea81571214023c9730c3900460088009000a0e2c5b9907280230024002838b014a02e426b8489001200140c0838b0b0604dc8598cd10c3a5712004c009000a030c35880110b46011c16382cb01da56ac00880c3000a1ac40048047059603049104047826e4ce425582ac8023030c3588009000a004405580c5026e0abc02380e709561a4489e8fd8818b031400840ed8d1650e49248002815702ac062c2dd0c3902ae02486b1026e1fcc2f1812f258e090401540118186001400481a505964f3c30185930022041c22c91fb018a02aca344011818600140048aa501e61ac471d87f3034a0b2c30193cf0d1e12c40f5801100920904303837f095a03b4ab2864909d615cc2c88c2d086e099c7fa81931abd07ae3478032834b40946b783ab1d0640d2079c6b105ba1b6409b8b17094603c69c0869081872aec07982b101e2185c19f8009034a0b3c06141a5855a03ce07886170012001407982cb03d503ce0788617000a03cc8128d6f075612c4a9040f3801203c430b833f000a0b3c15487f309624afc080810708522abc215870f08f212045958f9681e3002407880f303de0b2c0f982a9034907ce078800903de0b2c61c829d03e617047cb41f381e207bc1588009067e4ee416781fd18d202a408841ef855a001407881eba04a35bc1d584b1206903ce00282dd2a32551474e80e70e8103c630d85c7273500ce84a82b0801303c416e80090c36002401980f105ba001407982b103d6514c10b861d266a49c20f5c2dd0d620b14058861d23d2168c8f8860881e703cc004829d008e1ac407d84ab03d60b6c6a3805d1fb107ae35885e700ba1a420efc9c701b7580c1fe95be801300cc00280090d622a9419f87f301b60ac20c9c3a91ff5036e5ef84b126a2027c05481cf071900463f9944105624afc9a8864915910026019800909620ac2004c03301e200140838011059200245ef8d470562011c07d8bed068e1a2c06d4009a1ba4334004963480230014083803301e20b74079819305b61a1434381eb0042009401481df17be029405c801101b507ae0838bdf091a49dc1c68cfb16ce3e5a0efc02903e62f7c06d929b009e090a06dd2bf0852036a0c9c0f3000a041c07882cd032608740f784ab21ba1a448668002832703c407982cd015602e410994390fe64d42079c0330561038e752821c806703c416e8005055200cc34486b11c6a038c083803b10861732071c0f105ba001415480330d620b242758e35057638d40c9857520a23b7c0c8825081b72dd41c6403381e200cc16e8e3501b607f42e0804906d2038c16d8cad015602e45d28f1881c707f46a38ba5067e1a4206dc03301e20b7444c80c3809238d406188270946518414e80851ffd030e44c824103f205145c2403383d603c402482a905ba00149fd824104c609240fc814504aa3a9c2108343282203cc97383f90c9210643ab84eb01b6514c10c803303a2077c2f382ba806711449d2813f0896187c921843d08be038c8aa80c30065036e324814501b6095c91e827284c7012416e82070c3a2a9212ac0f103d6090415481f904aa50440048c6884ab05140028d2504aa0b1412b86df0d16306c3044257860e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc46b93b1270100be06181890d5a00bc0838001057a1bc43488a55061e066c36882ad055607d4134892721be47c44f4419b83121ab437a8ade8187062435686f511ae1b52052c02f020e000415e86f90dea1bc40c48d1714aa27f4143864d1e961e62017c10700021be437a86f10c5e0624328802f070e345c9b480a514a613bc4fd40a58dea030a017c651020e00040c4819b10061f848b4944d1f064e640fa822b05624b14a0182f9005e029417195fa83371944317866a820f00040cd81890c8e0e1c9c586950c9218bc0d286511526295417d90cb24c23d6c7aa8537020d06963358e5d10020bec8538ff9146d066e14e800103124e2c5784197810a11ea0c9c00102590626000812d0002062418089ff107a2bdc0fa82010ca2277c1c341898002295c52e8af6830318ec3f3416d9cf61a6c6cf416b8a361cfa0aec7f32bd104a61b584328247000441e411982ae03b44a8905881df123ca9440ed81da03bc5998647121a080414b818512f202c446b960e820f139474694cc81df18e40779215154e012c5348ce3167103be31c87850e4219ac3288b3881db28540778b3303ee03b43c087e11f062ce2077c0ef053a303412e88d72ba903be077818481db52ec90a80ec81df4ddc59c40ed94d2012c55340e785ba00043078fde81c718e49ba40d18a764eba062c70d0187235c2f040c1a0ae156c7a3403d8b4200f2058c3690f2502ae72c805d83f645fa023c5a30d621dbc00091930c1a00249e480850de258641ba82a904d2437405480ad11ea0cf42a79000806b2784acd40318c8a4ed2005c00b032d004600587a2801318340088009006211642d180f280631834008837107a10046306800907263f7c72886628013002430685a30d62180438b81dd043200441dc940f17163f7a008c60d205e168c3008fb5238200c41dd8010806318348148fb50b46503c2e5901d09ee1bd41fd88e90bc22c7a008c5a30c1a180464286d907ae59140e8836301de4a5466c4009801200442d1860d279e08641b895e280231834004864d0b46021481a83bb0b9618bc97540098b4618347da839f0b5e1ac481e86010e2e0e4c1c880091ade40bc2228085206a0eeca07901d09ee0fc401888e906b640a2004c3bf04690006000800905ba011c00882970c390046008800504ba011c34e800905ba000430d86b10c3a0a74aad8c890ede168c326820503fa00d4304805d29ce3b3c87991e906cd015619e85451ebd011e002800905ba000457b80b104ba2a5400fc2fb0519004600482dd01620002004c2ab0012011415640098002002430d8005000200440f3801f026e1ac42f38ba50d2100d60fa8209246a011a00fc075001e007c01180772762351c45780e3061617ac4714011855a002400092bd0c35002635782ad25a2002415581f90d5e000409b8011276200d49ca401180120aac09b81f90d5e000400880a9016a32b401ac5e7028a1a42008c6af24b22f0c16b4009853a0014004838700020ad400882e105560ab40fa80450d02081c0f181db0086185c2ea8fbd11e209ec3a991c3177e08dc7c187e110065672008c00500120e1c02a81f7006a1abc7b48d5100220b6414a81e322e201147194011801200141c3805503ee3da47db8035229a04dc8f480110d5e0b440da8b6f00862fe414c8fbd03c202aca738fe1056a3f5c963828318d20ccc7ea40ab8c2e000202ac035229a47a4002800900220e1c35782b513ca01540fa9517242a1e043c187e10eb23e0c112820905b206d45b78bf904f20a647de8fe1046607843b091e104221f6c2ea83971fad0156002802f055d00d600486af0f7e0b52008c073004201d400780712762351c457887d0536081c77640098002182c9ec4001800a0004004921f26ee207c3c489db1331002600086b500aa002400882ad1fbe44dc02280f7009e42fc118925f03f245e48278cbb05124904663401180021ad402a80090a5e0cfc1548011053a09a413380350df62ecc2c38cf68023015415480010d6a0024297833f1abe034472a80c3058e04a47958fe70d7a3ffc40d85870aea1c8437d90010c5e4952000c00100aa1f5c004800500220aa405580d1059e0b1c1658fe7267e333a055c52f067e0a74134925f04ce00d437d8bb3199e45e42c38e631afa04a482a401180021f5c00282ad1fbe013c92f8ccf22f24042000c001000a00444cd4001800a01540fa815b00220c0c0e0832f01561e043c18789070e1d943ac820104520a7489b89ff00020aa431e82590dda05b472a40ab800a18e40ad801103820c0c4738055067e07d4031832f0a2a146c3c08ae3092e1f8464c92c3030a2e5c89b401185ba546400840638c721a5456a40558156015415880050182018c64684cf29fa087432494f480c702ac02a939b000a4a6c03140c180aa345400280ab2736018a055c05505620cfc61e93350d624d4410b85ab26110156158939b05560014027829d1f2e0b2c1628fe7199e1dbc6af8f731d560e1c0fb8123023e27e44f2404795ee27fc3cd8a948023001416e81d329aa3cea004c4eb10ea40d415491731b46570c9e28c1507c63ffa002c0050012004416e80ab0182015426580c50552039c2c8858301da011c0ae89670322186ca24404782ba10b420d90b3216a011c02794610d7a204c85381070e223e5a083c1912c86) (ReplayFast.packedGroup 6 0x3a3c5a04163825e2aec09780a9026b139c09a4155825e02a404c81db137205a416e86af273607e40aa85d5179204d40b184d9099642645cd4155968e0edc183830b05aa4e5455640a5825e02a404c80a513722c1c0aa816994e205a40b9c0d9168d05a62ea816328462c8a0aacabb0baa04d40b184cb179d029609780a5157605544d0869503b605a20aac52b0132234409780a909d21c3489581db02aa25c452e959a82d318e441088030cd64ab43288a7482ab1a544c840a5825e02a45e489a103b605544cf8b05038a02920aac0a9025e1a545e481db0c7e1cfc401899500c626da097c1d101322d2c34a89bf0152055451181f70dc62c340f7812e82ab07444df8099169624ac054812f090e138c29582df00c65854324847d06d6039485e412f83a226fc04c8b4b03b64b545a886950c6605ca054c1d1005e000405489bf05be01940e080531a360c2415640c383ee08a2054c0a9005e0a7406295d4815302a404c833f0186074c67d898d0e1a14ac272815512b5030e0008169025e030c386805b005e477436c8fcd040504be5c68113025e469a0b4d52b171a0e32054c001005e05a404f80a91a8e4ec4713885f039e225c03281c1080a3e020b4c09902d21bc437a861711ae1ab49c086d7055a12943484169800207840fc816926a217ec0f884af0ea907c600081e103f205a49a885fb055207c437b86bf27e907c600086fb07e614ac0e98e7482d302640f0816903fe07e45d2914b03a607c425b84b90de60ab4363924e83e300045c69021004e044c937416983fe07e45d28169116e2e34156416980024d4493b85fb02d1078606282aa82d31b2cab240c58002016a04cc0990402191c8ab93d712f230e4a328c270162000408192710956583c1fa945b05be1c043638cb28133074404c8037181a02660b48001005e074404c8a2325ba57dc586409982d20a74000802f03b603140f0830f12ea277452d89d900f64d9c04c8baa83c30c9c1db87850e422824a1f8b08818b00bc30580c5090a11cc7fd416983a2078428a8645053a0004017816914464b74893837708d256ca0b4c1db03c2191414e800102d207c443286bb0b1a2c9493041698c163d240628fdf055205a20f0c29d0002074410481e105be3172104c645053a082410883b706ee0adc50f4211a8e231cc62e86d110b50826000830f0616277451e88d7053d078651192dd28e1074610481db03a24c648ac41d183c20824108821303263ed40e8421383c2082426c81ef032508460f08209025a00040f981ef07f907860f086990422261c15c86b8842308440ed9158842308240ed86e70d3230ac31e8a028413082431c8210841304b40008209052e078435a81db22b2145410e898708fa138c1b580e50425088e20181f51f06566a10ec1db0e0d0396000847d0c92253435884e3167651a48a0836b042e1a34072822e842718541e64211852e26e40f08aad243e207c3c48f908413487c40f8789103a1eac0f0820903823fbc01c93c1154508264c18be3136d07ce4328a9703df0f9c21f41e183c2487c34c9293243e207c3c489db137907860f081eba6ee2d220b4c169134107863b781fd052e57f4156819327620dd40e8d31903a227849ba8b4c808f4dd4023804a83b70c0c0ed89bf26ee26f20edc3030dd2076c16e897519c626f20edc1db060626e415581f524ea26f20eec1c11e75076e71081db060626f20edc1db03ba07841408303137d078618181dd03b61ba44dd89bf15de01ac4ba41dd86060c044b041dba7621ba40c986990ede0a5c0fe95fd055a1ae440a881322d2429c6518375143e0c144dd41d1a6ee28820d7c95d1345041608295ba833707a42014189806e000209aca010001041e3288ac480a700bc0008065253e2cb2017c18900a61c340178107026e219a029c00100a502961978789010d014e029813513260c0c0528a5d15d1014e05281c900a61c64833405380a651f400b918080a7014c052830303120a041c3819b19d626620cdc18900a60a041c380a505f60724187832d0f0a1dfc8f190a727ba2a4c9238ae08243155441040a5949e072409080a500a6062409a896f0502018c1c341358c4e0622090c0a5149e361428e85171492293412e808f06be177c0a58a36814b0a7452781c9020e04d2029c0a5070e18e40298a5315ce02941c3830f0d2a062490e8627132d02960298ae704ba14f40c48a5311ae468491389fa80a7048441b800100a602942ea81910f32066c0ed81af03a207741c34121800202940cd81e10242036452a41e1814a066c41083870baa1e640c8800100a607760178201044e30cc6248223173d066e2ea879903361ba4a409369060626620edc001092a29520cdc00101b217543cc8191005e062452a819b1492076c94e8a4f090a4c6c2388a4d206248cc366908c83b7321c41c41d18c62196435080a50242429439d88372ae24e2a0d7c6310d2a193a0cdc05301fa199c1c34053814a17540c4819b06021a84329829d100e06bca2f8c5d18e6327440086d118ca429c63680530e09071e36f929d002d06bea5f829d18ed066e1db830f0002275a052c0d9000202940cd41a58ca61b9c3758e5c83374e2c1db40a58a2a00bc0c48001237e1c343138d84805f02940178617020e0aac1348fde820f235c0c440c391ae1b6a017c1070312)) (q (ReplayFast.packedGroup 6 0x14c454081692989017e1b588d901162f7c0f18a80801b0dac03889a90019008e1b58531025200540b980e70c2a0f5c1e88159014e02dc0718023094a075c15d40238342003200ad213037e465c3ca84cb02e6039c1b58531002a191405882a9020206242a2915b067a038c75b4015a42606fc8cb8499002a009c0118173007e0dac298839f038a10c41ec90f906a20f4430a85d50d62031c27b81d105961a448ff91d300be176c173809b04fe1bf20e8c1371fb10716a8b8499002a009c014817306d61bc4633861507a2071415582cd2a9d071637895e6837f126400a8027004605cc1b5853127fa00c421986f121f20b041e8417389ce0dac1eb860f157500fe1b58531007e46ec27386af0d1a4e1c21886f516b2064201fc173007e0dac29881bf27fa00c421986f10c2a117c76a8132837f164c0d0c10125d105ce073836b0a6205ca01fc0e706d614c401f817389761a24346938702520ac493f8593008253740eb8a07012100fe1b583d707a2129487c83bd025246bc038803f0be23f640c84169807e02448ad80e3034104861b58531077e29ba073cc9503dd038e5c48111093612ea040c6b5003a02042a281df01b30cf47b140c3a566209a04cc6af0da901263348f7e808f011c06c81691792012406180e314e20264054909923422872071c047158e026206cc0c3008e026407180d9114229cc1db830706164a0c51e82f526c2051c5f680e713ba34549138c391db61b1cad540e78186036453983b7061628f4329863d26d229d206cc30f008e038c04c80d901ce287c07e8b4f161200bc23788bd1699039e06c81d081c7030c024817314e1012602480c3808e1f5c04c40498132012453a865117c2277a043c30f050e468432a8301064e1e043b2919f0f0a1c843c187590fc204848c5912701860ebc56b4049810e039c31c8047061e0ad42d780990c96071c18d829d18c24a7407180490ca22882024c69503ee322c6558a17045a0122043c04701321f4c080808681c718e40714169808e189c04c40e7808e026408080a9083d038e8a78ff8815304042738ab50936155a043c50111ad012600b8aaa808f01240238297009207ac04393770091021e04380470092487c40d8721013224945858193132a040452f8b42810f012434c8047025a487c40f878910361c8440a91690fc2026429a87b3011e18e40719081169a515433792150c9a11a4558945d25a61fbc7e090f9258e3382023c049008e07d43b7804700924ddc5a481f71441011e0249319243e207c3c4881b0e4220543b2809902b6021c00b85510d32011c0c9839f261a19bc9bb8655169228848cf8c970602442c56c4047808e021e024921f103e1e249bb92151561011e024812d2632011a03cd3910639015e18881be809301e404c80e70092015c96f81010fa62b7427180c480af039c511804915660bf402b8b4b03ee01e4586863f0d2a021c8778c630eda102c12c404981ce015c03c8b4b144607dc586863f0d2a3db49bf92df00920bcc183939d081e1e02024c09902022f7c0738a2300ae1a0402494f90151039e04c80e70a661f4c4678ab50189058e34a90ca81cf039c5ef809881cf07fc0fc8ab312560264299865f02022e945948ecb0996039c53b8ab312560bec0b1959905be014a0b1c079161a015c5a5863f0d2a2d1496f91ca81cf01e45868057169618fc34a892b000256a45a292df26de2fca02bc09900ae039a097c20120da531c32382ab0246464c34f823b2652103411340e796a219440738f6d24a61a8c59440e783124b72054c079161a00bc237800125ba449a03cc09901522d2c07e807906da2d443288a2328be20048539359000229da03ccb51013202a45a5837b01fa288c322853501ce16942d385a321c21a0c0c280791566537c11687fd0eda236a073c09901522d2c5a880fd144619142e880e701722f640978ab3045a2acc05380b923d20a847df412f81ce02a45a586450ba207d45a88651013203f4511863d002e11e47b681d9299e517a073c0a9169619142e881f516a2194404c80fd144618f429a80e7002e11247b6945f100620043b290a704b2094c9ac8079045629dc21c91212366202a073cb510ca202640548b4b01fa288c55980e7120629da073cab3000202a45a586450ba207d45a8809901fa288c7da8fc3030902a605480e7156502a6054916901322d449128667144502a60548245156502a640180990152023c12540a9825e02a437a80990a6a31c45a8412f8c7211a499d8b5081cf026412580990cce2d42054c09912964bdc5a540a588de00ba04cc0a5025e02a407380990c1e2f240e081d3053a3caa04cc099014a058c0b481c514e6287c0e8c4ef1699071605280a903b61c4c32981f3038905a650e8b470b1a29c20aac2dd026a58ea073c0a5025e02644dc896102aa25d414e871301ce26ea0aac0a512c202644dc812f0152468427c89bb179203ba052c0a50c92430409780a902aa2f240b180a503b6139c280927714d607440e0816883a3058c0978155063602a45e4854503a6183c052850107e6139c7b18f611d263d1c260928482d325d4077926082ab04bc0b18155014a02a40ed81690ca607140e78e8f2b4e29e20e7c0d90d75071631c8821194105a60aa863902c61a54052812f0152076c4dd8a73061e4984956921d0a6e) (q (ReplayFast.packedGroup 6 0x2c60c984e3001a2cec0079135040e100a055c193001a1ba42d780130d7220543f08acb08061a04b1189588143279c38f409b89c60232002c005166e011c5b08d5d151219448a7408b801a013a040c30119ca4dfa027c001009e29f2036c001019d001603689cd03820204045806d139a0c0c04d87810e92125ca548005145e02840008c1128ea07bc07a81771631028641e82df0d024b14a018b6b1e450016a54849700da273436e80a10002001406782ac81432514608947529d203d407d802902e204c444d409b80da2734181832e8117026c1878a85060e0bcc17a8001001a022a04dc06d2c0a2d544e6830306521dfc8538d4a80db251403680810a52052c6238c1f248e232411c825f0a822f94886831480db026c294806d157e052c623885317bd026e29489450102052c623809b10a6113441e4081957e3b3404092148137023c8f78649248e311c95c8001062e1a9a002c02f166e001454282df07e64a3a048c0251db101b60368b55145e54440488b5505fa2c6428c8047232a138c59b86ab00022a12035c4e3092e14bc152806a812304042978a2f05fa02440de82450eee1cfc33b866d1b1902461708ecd01023fba046c10117be155c68f8adc8117052c4e683032a662d84115865114ba4da454281850d62022c3c089da811745a4a09859721b902065b0877f214e1d2c3518b3680db31ec59b406b8a520cdc0c3406982aa0002030c3792501017e890918c80b3191c0fd823b099e4ca202ad3b10dbe02ac99c4041950e0c4c562403f93ea0f3c01740319096064a00ac001001b0dac006801524a214048dd84e7093204042bb80411d1e074c01f8b590dea00c418d8055001a0054606925109ce140408080411d1e0dac8dd8499007e2d6437a803100c215dc023805f00b1018618d81d3213256fc5208f4480bf25b44c0810b2201016600a9251008e14ec00a84e700823a3c92880470a2e1a541b58501020200fc30786d9055218e40e9800d0aee46ec24c8b590dea00c49df831b037614c49ed95950d1e1a2424890c507b210c423b8c9b042a060c7cb403f802a139c0208e8f001a0dac2bb85010202494402391bb09321244606805f006218bc3248447007e0184034869500d61d0c39d90c500b21ea43d590a707b242bc09892a505ea4ba4183812908d2159c894940c80d725a44ab806b2af501a60e995bf1e5101660068015181a4944273850102020104747836b237612642bb805f006218bc3248a670d121bd4369803f00c2040c0448447057a124402386b5073e1a5486283d9254a4ba420e805880c303bc031909880bf011c02f853b0636074c030813d250a070c2688f5e80c3074c7a08f4508d256fc068940c80bf0c6c0e98055a906087a020c0150a02040427392510a6215140cf870d08fa291201fc0470a2e073c5a04015801a04b4020803f0029010602086f50c92247a020c53106d64f6c2718795007e00344af81ee807f00349674015802a1514006936f05be271c0e98f388063040c29893db26a229ac2214015806200547da836b17aa138c006803f00aa010409682df03be066202ac0151f6a00c401f8055256a1a045ea84e3001a0b7c0ef81d328063c8a02ac00d107900fe0188bd509c600342988649007d01068dc8a50807f04b416f870f138e074c8df819880630dacabb40239d823d1408f8d7a802b00545ea83cb00460fac1b5801d21fa185408080fb027600da011c5310142185200acbd509c60dac00e800d02022352006c36b001a11f400a829d004600c45ea801d24a20f2c08081d303be3caa018c155001a11f42a2803f03a6011c011801503be01a4349921f0062205479c909901de0c0c31c816a8063003423e8015007e01a401181df03a600c42798041010a0152020c0fb0206151426583cb094a01047ec80d900d901062a28040806300fc01882b080830364a304031801a11f40e98023002a11dc1b5853105524b8c25e84bb09960efc1e5868f010203cca304023801a0dac298891b004641c4018403f90960054006847d06d614c408087d717be12ec3878fb70d1a51bc557842d10a100c61b59509079650ca011cfb5001a0dac29882ef079612d449d9508802b003423e836b0cbe25e40aa81d30e1e559427995bf29de56b44e3400d801a19241b58531002a42f409083d109ce228a00ac00d0c924ff4046853106d64f6c11787ef1f6a00540728d230062139c0114031a1f20f3a011c54501f6011c2528fd923fe04dc2ed816707fe196c15481d326de4264077857f09e6487c2d8816102d6205200ac00d0c9214c41b593db0dba007424b951d1351003600a836b001a039c9288497003a43f436e8c2717be040c07d829d03a6077c7ec86151e550056006836b01ce494424b801d21fa1b7495a8101055203ec9778fd9002a545c30a83d12a5643d40ac4015abae3062006c0150a62003401880a10266029c011804110960242011c64512360dac298882b00c24fe4aa8400d802a05cc01f80e706d614c4006807721f204cc1e883cf016e079430a80e30d6230540118bdf03be13cc96392108047008c0818cd680473edc0f1857d1501003600a8173007e0dac298843102521bc437a8023001a1a3c35880e70a620a7402f81d303be026c00982170122022c05194dd1e29026e03886e52949022e34786b106d6) (ReplayFast.packedGroup 6 0xc9c3c287210f021e24102813302e2499412380f30a32011ca1f802f09c64652104c2050266038c18083070616037c60f82f3008e08ac10480050d2a2422104c30f03f5081600680418002013c14e82df00820a120ffc0370bb200120fdc189020907ce0008104810300041db91930309002e0058080800b002c0024041801601020f8c00b15210626005818880a7002c02941078016041a01bc00b006d07be005938283d7002c27841e58016291a0f1c00b138d077e005873083bb002c21341db8016548a0c2c00b03090766005929083a3002c83741cf801651820e2c00b2c2906fe0058d188377002cad141b38016483a0d7c00b1a39068600595f2833f002ca99419b80162a3a0ccc00b19c9065e00595e48327002ca884187801621e20c1c00b253d05de0058c0682e7002c7a7417180164be20b5c00b25ad05a600590a082cf002c6ae4165801623fa0b0c00b155105560058b3082a7002c53041518016283209dc00b160504ce0058b1e825b002c5894129801625aa090c00b13a504160058a8681e7002c5ad40ef80162552073c00b167903960058a2881c7002c51a40e1801629fa06fc00b158903260058aa08187002c4f740b380162332058c00b131502be0058a18810b002c4da406b801625ea033c00b0ca228d201ac2f1202900c636e849721ba181c81b9437029201aa00ed0d5008d004624b8046801700d4005876f00ce18bc37c86450b921714042876f03fa007414b915911de00c45d284bb03a6004415481dc80cf019c00580b10a2a0a5c9769159010b002c018800b052e2402033c00b052e00d435a870f053a037a01ac69900ce021405980b125da02bc01a8a968167002c3b7800b032607f404a40af9202445204ac4e32bf1021614b800a80cf00c40054011a43e204c853881b0e4246744f087c312c5002e008800b00ce02540c980af00ce002c00684032a2e02cc04282a681670044006924b2aba4562042c08500ce003400584031f6e02cc29b93eb0366054c4f892b50d2e1a0435b82f310260c1c89740b380ce002c00684032a2e3edc9258085015e0044349812d243e205440b80b313e24ad45f4868107e202dc0a882f303ca0b2438d8fdb09c64ada059c693018502be033800b002254b204ac9cb13c22592033d3770016019c0c9852b002224fc271800d080656040fc94e880cf00444e58b53243e20743d58011010a4bd459a400b812a064c1cf921f103648640338569103e1e24390881700221a4c9bb866f0cd628b42228657242a0c04916939d274e002c059910b060e1d6c60f80c908e90256058921f103e1e2404a8773242a02ca04ac011008e02bc964921f1026429c07080950a76059405940e180224ddc5a940af832614bc05788cf156902ce00893771579025640b801124724abc57e83dd1669020e1309574803b08143b74011a43e20543f080b10106100c0fa8f83102e007424b80470936126404a80110d26529c27095b70165020e5f08095243e004440a87e10c7e020c2dd401d825a025431f80b10b5e1ad490f88150fc2064ca5b840303ea16d44a485bb0b2e0d546a4801d01c61ac407040e383a6503430a8f3a803b025431f921f102a1f840c994b70162100c0fa85bb06aa35240e985b50b3a167c2cb8949073e204c3de90a7056a0aa4961801d09725394379804709961a4435882cd281a03b45928f1d261e0a0c26340e1826e1a42050ce85005d025631c80b10022028404a812d080656d490f81f5102a466c3f085b51f06165c414822311f61ac4a53942a812b02c4050921f015e204c85388150fc2028405884d30129036e00e8046814302c490f88150fc202847c181f512cd03664d68690814304b490f88150fc202c400880850c72028420189a703ea0c0c41485b51c2a1ac42cb92f1294e07e46b440a181622c0434e8be10022020c64b409596022c449038a9e80c314c442b8649237e1b7c4a0823b156e01843f7859101aa24ba030c36500c1015e95c88cf0055012e28580468023012c90f881b0e42517c90f881f0f12206c390921900960ff42a880a107f2064c1cf8095213a195c32a910b08ea015c00840d18cc2011a064d341008d012e04a870703260e7c02580950b5e27ac4398699243e0b0c6449159103e195432b8789064e0cbc2af80c9001600e43ad925d0141031e299898517be0404b1840a1818e0282008c7b500ce0042063c04b015f064c055d13501350286057809503260034271840303ea0284055921f102a1f8434985bb06aa2304061c16b008d02ae2d7924a8143064c00685af014218fc0d740a18d26025490f8817102a1f840c9800d080607d402585bb01560284185897e815f012c04a85af0072036ca82404b8b5e0254025856922b1012e02580170162487c40a87e10806251c8ce404b832e02bc02580b1801a064a025c4970a5604b436f85af080607d406186b1243e20543f08193009616dc6a440af8b5e064c0589623001a066a055c35506ae4f9c0178cbd008d025637586e90b5e064c00680ab07fa487c40a87e10f9204145ef87d3020252e42998acb03ea4b0c8c489f10656128c02380951f6e081cb10962f2aaa23740988143182a475c27d93a301c214ec50240958026009499e8017012902ae34c8193001a1ba42d784e3016202ac35c88c1232a20541aa80af0805)))) (q (q (ReplayFast.packedGroup 6 0x15e01480350dbe025437d801900ae011c8e8857b03160be469a910f186e0bd202bc029006a025400c80a105f21f3c96683f1047a2b6c8878be5000a062c65c85d0806b1b7c00c80b701c6044c1ec845b08be0bd446f803103d64b3418392c725560612014c019002d009613290e8803300c400c8025006a0c1c0708143010e00140148c83234629b402b83dd0ca21d2c8b587a480af18cc6718152805300640a381d8804b021c00282f30062059c115859b029e50d200cc0192762021c02b935b00ba009444d802900f2013a012c52f004a03e403c809080bb14bc36f8649011e1dc402e8581031a43fc07c95ca80af126400c93b105f208ec041852f052100669268019012a038438791bf05ea021c00281b30032025407086df060e015c132818b277a06ac0ed8d2f0225076e01883d92556061435891eb280d015e07082f88033015c0ed8031003204b40298154803300c404380050b364c6c09d8019106e45a49a2941283b7051c04386df0e1e2dfc55a8bdf0e6605ac30e82692001076655a80008227038404a80f2817703a4a134057a7621b7c3248535011e4e348408fc12572015cae5815d022611dc23f88b303b202ec61b828b234507660a1948518ea1dc2089c0010e1e1b0436181130b9a39d203dc0c300f603220e8cf5d1eae052c69541c5804a2ad2025c08b0095070608083c4835f13443f541a58022022c25b41a1829640ba0cdc1ad1995063e28b8519025900be1d0802e82e70e9c0174169874a00ba0a5c3a9005d05261d5802e82670ebc017412f876200ba032c065005d04861d1802e822f0ecc017411589aa00ba085c383005d0416266802e808f143402340f38a1e011a077c511008d039e289804681c7150402340e18296011a050c49d008d025629480468117149402340618dba011a02ec00d00c1016602e8058810f4ec4097406f88a6045a035c4e3167500de606803680b719e4a0a405387ba14fc35440498002060a00dcc2528250066ac58030802b006400d8521027603840e280150a2a01240a9827d02160b7c0e0830f1d5e2bac743401b8032071400a80e10dd60214024806b0d5602c4027801b0425012624b86dd00024b6c04a401b8032071424b86dd002a0384373804f012a4b6c035883d010e07e40944019811600340008052802b006c0e28497002a061407080190ca6551c017804903a2054402d887f0f762014a2f405b830a168401840498036038400c81c5092e551c28a88c3030a005429081dd053a186c7fa4019830a00142cc801b038a03843738653009200bc00c80ee8093125c6a483551d22213c3ef85370ed22fa41ec8c030061006e006802f030a016c002801b008e146c073401b801a00bc0c2805b000a022c00a8515092e230c018818700920e0c057816126ca0e8400d4049830e0644309907e802b01bc28a800d0c92038400a8767005e36dc0c280e30ca600143098af500920c1c05080470a36076a050c00d005e1b7c24b9117129e06447218a3f06f227ca037c0e10a2a00540c286e7038a1a84329806f014200bc23791872206200c29b916917d20f6466980308143125c87e8ab909c6352400293c706c22f9c050406f81c2145400a81c5092e06140798307020a03bc2718d49278e01ba077c005030a00bc30980490a6e2fa420a80ee820b14540708185038a194c87e8ab9032200bc0e888c30c3641fa079c49721fa02840028ab9005e00c425f813a81432bd40508670802b0054079818506160692079c0c90a4202c2077c02f030a04ec498875f06aa203a00ac015008e146c006802f030a038c00280e783b6012200ac0150636060c00681850dce00c40cd92ab07b2063a071c18501c21b9c07194af07b200c40c38cbe81c7186c0c38191018a40f202dc00d00020ddc006804f28ca016c18d81830f150386018865102d2003400081e30ff2038428f806a81bf41542618ec2819f045476984c120f50206101802e80ab132c9b140418292011a018c0e700aa00c48bd80de8063038c29280410062191c07791bf01021c3a02ac1d900aa03bc018804101032ae4027405581c603bc018804103b22ae402a86dd01be0c2c1008081019e0aaa02ac0e30062039c02a853719ba037c0d786ab03f50156018804101fa04cc07180ef28b21c3c55c802f08de039c35181eb297a06148bd8c5b00a9038e018804101de011c0718ab901ce00bc351853f020a03f40f5813308de52f40c280f3025e06ba082c04100620684b0b80f3808e0104073853f006249848bd8055820a015406f40e3806203cc0b980e3024227dc0fd40e381e6010401880fd026607fc073403181c604cc006802f01ce00c4023853f0926135426481f28063010410480e701c604cc047800d005e192400280ef092e48cca178bef0e1e46a41aa8931030a3a6435880308413038c099800d03e6059c00286950242082406f80e705fe011c0d086aa8413038c0458132840b337402341ff8a6601040ff8ab5119e07242ef80de83ff14740178001099a11b4082830f0ac5038e02080050c7e03bc07181210cbe04041aa817101e611c4915939282e3040452f8001009e014e16f805281c71484031404182e20484102813301c607fc0204171840a04cc07181710602082419387850e420844a1f802e84230844109c0370009084610480e30602) (q (ReplayFast.packedGroup 6 0x1b5c00186af03a600661f98e74802b005415484b8802b000c25a86f7002a1b4c35683d7010100560f08003096a44fc90284b90de61bdc5ac80190126029c01f8159069a00540014019800612d437b8b590de6366c118803f02b20d3400ac2ab0d8e1a42005d075210a05246ce400780061b4c35680808007000c0038037018a489a003c003006e062414e804f05be0124142400580e600d2001c019002a002c0cb8167003a019c0018007000a1a540558101031e05ac56e873b099601543de84c702a9005600c81670029006600180630032019c00180ab226a00740b587330a6600640338003000e040432f808d077639c48c48d9102363b4200ec003033e007400f80158376001434a80150dda1e2403689db0251007e00e801f006200e40728c7b015d00e600e8067003e00c4185800b032e001434a947100a601fa018c0670016000c055401f8016065c03380030156058400180050d2a00e4042805f035d007603380050032007417d80cd037d007600c80110116019c001804d002a015c9c8804100f6018403c87a70062194404d8083003e446c00e8ab4803f00c4328830b000e412c2c9927f03ae3cfc00f807c81070e441dd808281370c2c536831b05be501469f8eaf039207c203dc019009a0054020830b0022019c001805700fe01ec03c407f830a000c00380050d2a01fc3708671025a101c8c2407b809a0054030c1c500cd01060088067002a000c02b8061000e00140428d4900f20d5402092db030a1664453404183060c6c020404d809a058c002404d80f600640088067000602cc01c94751a920d8402680670032000c04d407b8032000c002869500f603240b08107106501ee18580050d2a1ffa036c003000a01ec0634067809e000418d861d00920282001c06701620064001800d009204fc30e806d2021019e0588019001a019a058c00d018a187489b406780020c6a020c53305be079444740078162019c00380bf0186019c0809135001614cc0028a0f0cbe05141aa80d9001a2f7c0558ab503ea0bec0a09325008200c40cf818f14650366033800b0092019c00580011e85030e0588067226a002c00280c3019a05c40809135141e05142758556819b197c1aa91350202283c0a28533001a2f7c0558ab5019207d40f78141264a04c402090bb0061001e0338101226a002c0028185019a0584061810b0cbe297c0068355007207bc26880850192072431f80070ac90336a7881848163019c0058005019a0614058898f02c103360338249017f1f4c0628053801600345ef89891f6e1ac402940b180ce0404002864100160c041248599021600345ef80ab03ea3edc029868928620d542dc88190fd251e4042406780ce02fc031c019037e067c0028695002a1bb43c48063242a02c2031c005002a018a033c0bf00ce033403dc1930376005400280d90d2a01ea06cc015000a1a5418581f70e1202c2066c0bf0376001434a815102522b4c0c04067817e064c0dd8015000a1a5403380c7802a0baa033c0af0d46019c85240bf801a031c01780bf037600540028695033243b40cc80050b7607d409140c7817e06640dd8015000a1a5463140bf817e003430e40bf8032003400081830636028606290108123397c5c48eb6810b00e428e80c88107036c00880610d620364026407f830a04ec0aa851d08e2425a025c0110095014e01b800d00a62ad4063404d81160044026405f807211c4064400380064b3c02f80010062020c0c281870322021414e81cf18f201fc1ec8cbe810b03f43338004810700c400080531f6a00143338031032e244c0ef80671cb9000e967805f0002014c01881070cd6200c8b480031f6a00148fc86670185000e0188185076e469418383d9000601fc0028667039d01fe32294af218d01f60e4815480f71bb43b6873f0f0207dc90a919f26fe01ea02fc63100610136041801a805b40347e3805f005a39d479b8c0b1e060b940e48038805b35ac0268c7f037a074c905815b034e06a47818eb519b20374172813902fe00e43a28dfd0e5a00b405f807f00fa2ddc28e8643049e11ac2b5405f80be39d48db920a80bf302c17b405b8a7e03b202cc1a11add011ea7793ff2b7d006e0779349008d006602c80050062166c0b380190ca2016c02f86a328aa200c4009169214e006a02fc3030109016e34a8019002a478c39a4059a44e0b7c9d882010062191c000805f232608ac0c2818700b20c1c9538a3a80b3080461c80012326016417a80e90d3e1a1c02d408f81c2011a043cf2f1ac61fdc092810f1cad020e0748ec72c52104203bd485284e0be202ecac9258200aa02bc17702c9014e29993b100164d84ab58bdf031204041b481fd1381002e00c800b002d00d603b80ee8053015c2c7400b8016006401a400b8032002c32580288017001400c847b099600c402993b1001607dc8d681010fa601ac46c8bdf0276155c16f81e706aa1a8c29f8689267e323c183872480171464002869500a600640054057ab5e2e1a029c0310032014c0a886310ca2092c9b48005030a3ed40274053803200c402b80e100a602ba02bc0190f9e2f7a01ac24b0009002e0fb800a805303849d8801900521a3c3438cb0805300a401a86df012a1bec00c8057022615ec0c582f505f21f3c0dc80cd003213dc36f80950df615ec2b994971d59) (ReplayFast.packedGroup 6 0x10c00f802d0072437c1909119039619940d58fdf1fc20f2c7b78b56809f012402181a3064206ac73a404380860124027822100323dd2021c0430006013c01680ed003e006426884e72019010e027802d009208840218051007229ec105820d007200647e98b73186a497c11882a321b20a7412d900b2026153405e8f2f04923f1422286510b86403a027c003003e0064029401f803e00646b18049009e40147e98b730462402ca128054809f007c00c8d63009204cc8058b731fa500b6016801f0092175411080192022185c7ba819d1fa500b62ea80490032013c02c802d0cca437c2328463063100b602c804f003200e402b802d03da1184945900d1e5e04ac6b1402d80061754027805900ae435c0248019005a31040d18efd2012403c27a80e701e61a24ac3402d809e016402b85d5003200b48068eaf0982403a016c0490442010c86b803921be0c840ac81b103560d2c073802d2066409c79c812b1215015e02485d50442010c00c80391fee068c0f6805680b3139c001404f82be013c1f982ac809f01242ea82210086006401c8059009e01848098ebb1d2e017a030c0430bba0184758805f8676047c02f4061803200e474b83c32021013e02485d50442010c00c803903da013c7fb846120224a2c1e0843480b3175400c803900b20184027806300ca40cc81c8561078240b2032c55b0aba40d41e0902a80c7006403183c100ca403c2ac900c80cb01243e58321054606ac7b74063809200648088f3b03560c82030c01907863ae48088f3b16d23f7a02cc0490baa08840218019007254f4931804f1fee01641e5805f0aba407c2ee903080bf00647fb805f1e662da47eb405f8bba3cf45b48fe080b3010c086855b064206ac79985dd1e79015e021810d24c6130483140498006012400f8039278a0c6c74484e71ce9007e00f831a80ab052c80340538c1e4042024c039016a0122027c0ed1c522992024d3c50032021a016c05b041e05d200cc0030032000409a80191576000a00cc003003200e4a41802d026e4a1408280651ade35ac365804902024c4c299918916fe09a44ce4049805a00640328039290604f40e981c31a3500b600c928500060064024860f148600e4a4184d1055a0cd4b08802d0006183c7bc9229078630d4393402d80060fcc07a860f00320cd401c948309a2290c183802d186a139c7ed402d805a3f6c7f083c30bba3f5a016c039047e24b492f8231053a00b413387d50a9a09241e483c307961774048873d0aba407a024c2ad0202006409e80392906070c01c81d31e750066001801f09ce000c15582ad008a0c1c17981e905ea03a400f93b100320d8c3088bed183a1b6a00cc003060e0bcc15582ad008a022488f86df27620bd407481e90056006437b80490d7e05746348b79003e183c0c88195007200fc5cc8fe10e063f72024c307032a3f7a00cc003060e0bcc15682ab008a022436d8019237d00e61558049060e013c01c82f3055a4ec40f4804529d100e6001804f17ee00e45e486110092290c52080530e262752029c0390092013c44b8486809f000c0248039003e4a1408a806509ca35aa026c04d009e35d40979044809f04840b48d78809b41046b98149207d012600180390092204418d87cb055a007c27484671ce90126001870d0092139400186d70d5a358c8068149025e401c3d890048093000c01c8fd309d2497c8ee8dd080731f64001401f8006000446b81e10072007c8128fdf00b203541f04039818a00e2020c17903a500e600182ab055a011400f8001057a4ec401c86ad0736029c1f08fde80731b7c5bc8fbb29ce4c1c05b95632ab1007e001801f0da20ab436f86c5276200e425280f08073007c30b80030da20aac36286cb0dbe17142df91bf09421a4200fc0011d12031400f8039055a12ac9d886172702436a01cc03900823f6a00fc2ab0b8e007c73a40419aa204bc7ea4039855600040e58194803f000c313817d03a5005600383f326fa12da003c0030dee14c429585330116006436d86d30d121ab439981d3002a001c00f954b2c9200e4020853f1ec5010607686531ecd00e628a95bf281a580c34a86531a9d001e00186f700321b4c299852b03a61abc356800707ae4c8c25980b723ba00ea00ec29d1ee5006600186f7003a1b5c357852b0a66074c00c801d055900ce26885391ebd007600180330a6614ac0e9801d0dee2d6429886f3007212a41548015053a010401f93792a962e24a148eac8083000c01986c70dee00745ac86f3008209ac05b934a8083000c298808b007214cc00e84a9002a511414e86c70de60aa429581d30dee2d649cd80fb02064d2caf380b721be32cca1382f5142500e600185330a56074c01991fd0dee00745ac804102b202dc01c40418a6614ac0e980330a6200fc9bc803984d600ea019c0030d8e14cc00e8c0d0de6129c25980150065007606280030a561bdc29981d30dae1a24357801d003212e200ec003003a1bdc36b86af0a5614cc0e985c71cea4774a04925f2451007600186f7018a188200ac6f9002a12cc298801d1816477c01a91dd141e02d4051925f291e491201ac0690005007629581d3096600ea00ac4b50df21e8489f84b9240a0054904801d2c4e00c61548276803b000c37b801c803f000c6068484802b000c25a86f70f4212e49028015003b))) (q (ReplayFast.packedGroup 6 0x5439981a507e60c6c9428059043d00560218059000e007418d801500463d0401489770a760042011c0150092007200ac0430636007402c8015034a0fcc011928509a207247af40158086016418d8015043e010c02c801d250a072401940298182415200ec043003a520c0178051005202041f9838c80530074942800300da520c295802f001e01440508031078e25dc25e8011036e00a405a925f007500be00e948300a214ac942800300160274021800d003612d425e86890d1a12640358087009e05345b58b65291a137a00ec043000601b400e83b701d9007618d8003003a00bc0218059000e00e41f984bd096e0f1c03c4039801a016401c83c11732055a01cc059000e000c0358689096a0ee406f9048805f0c6c2958051005e02840188039007a0f1c021403d80a2020482483f301bd00e6028852b063600bc05080310006471c3d083f3002200a405a8b73007200ee110804f039900e6028800300da0132018c0510006507c04584990f4100be028800b0af202740ab84550121007600c801d00a2002c29580030b16024c021801b0151007600c831b008a002c04e801d003600e404a401d800e002c25a8011182a1ccc048815680330c6c0228015043d003e001852b00a21652001c04300d200c400783d30062019c0348043001a003c377804106e60d8400c800301f612ac34885ab0afa43c404f848b07a9000e001801900861bbc02084ab0d2200c400680690202025c027836100360a7401b80670b5a32d401e801c8033010c1b980030062006c01a8015001e003401b806900ce069439982b1040e008400c80170119006614e801901463caa001c0430dee1bd401890c1005e0dcc0018a0f1d95000e021836106e6000c00686ef00821bd402780fb09560172017c00f008601a401883d2803b01a4795400f80d21bdc018800f012200d405b90b700ce30541c6400f808600dc03480670dea002c00e802100ea003c0389135218242fc103803d1e550076021800b006e1bdc377806900ce0104018802f28d21a4401d88d9097a013c00e403d853a0934b01401d853a002c79595bf003a580a01dc03500620054255803a805f010c1c8800d006a1bdc03480410dea00c40019469005e0514a31402f802607e4a2d828f0c09006e00d81a5001a0dcc1b0800b005e3054276812703a645cc006803d035605bc046403d800e12dc0e9917319aa003424d800b022200f405381a50a324f1460a8bc1000e074c0058055264a33dc098877d0aa5015632980ec807b069460a819b000e12dc248800b29a2015402d8b8309ea015c01e853f0a762cba02bc53b13c500be00d8007096e1a240d2800d00ce01ec7f68087005d01566738d05023a369200dc3610016006c0ac854916e201fc60a40019f2a0002029c065000101060318000807f0154000403180a6000200dc04306c212ac018800d000e006c0bc8ba3008200b601a802c8063010c0068361006e12ac01891e5001a00fc0308b6d01a6344400581910382119c5b58221011d00fe03d937a806300041e382a917be074c017807e8017002c02b80428033113c2e784db0211002e00080890002002c02f806b00ce1bd40e9892d003205fc0184019806a017c0358067278a002c507821b125a074c993803f0132305437786f50cc6180c300908116f20ac474f816f02f62392005c03500be01ac03381d30202017c035806701323054945809b03a6075437b8083096e00649098085001a0de41ca816f101a002a04dc1a50082034201fc06703a61bdc04d4019810612dc9ae817b01090026000803f00aa002400c40a9800200fc02a83d0814f194caa640a38392527a050c0670b1d027600395ec81370fdc8b6400b812a002c29f928481331f2c5ca408f8636023a04ac099012a045c0b98d74813335dc8218149209902566bc814b2089023e08c8a43250a033c848407da8ce023c2a9864b090201f2034c0690001002e00580951b2205cc6d04095822e052c83c4019803241a2049c4610123001c0ac8825093212d200ec1f70039000e0548002811f071c001408b89ba000a044cb8d0005021e5678002810b035c00140839a6e000a040ce65000501fea66800280fb4cac001407ba23a000a03cd315000501b6394800280d71b4c00140698d9a000a033c70d00050196363800280c71b0c00140618d5e000a02fc6ad0005015e307800280ab1b4400140538d9e000a028c4e50005013e1548000809314f49424047806a0af200fc0b7014e02e422b801e808b000c2738043818a0002012c5330022038410280ef05f2117494580248073001c3d8946a805f33ec0d68b86805b000c38684e7000e303400693b1237e01ac3258a5f03f208ec718940304dd009e04a808e803f3ddc0254009801236240178d92803341dc0b48d9e801304cc0a5906080030aac001801f1576000c00f80010032183c8088003003e000430780990dea00b40f380090e82444c8608045043204dc35780270afa5254015809d072247b2013c003003e0004307802d03ce1d0409b8039004e03a407b80eb0bfa4cc4021911b052647a4a488003003e00e400081d30c1e23a4a778f3a8087000c00f80390002074c307800903ea0be411580471e7500b6001801f0d5e0b6416a81b524b1007e15580030086007c016860f03963f7a016c04f0092) (q (ReplayFast.packedGroup 4 0x540e880a3281a042c329907e802b000402c8ec8802758ac008400b8022000ca4d8025002d002600280110006002c00985330032014402c8c1501960e6c00484b1002a009c0709268802b004c00880030032016402880cb001630541cd800103360054299800909624624a378057014a05b200cc0130a66001400d4013800a004c00c801b896a006c021401980a2074a009c52b03a5001600180010d1201140354001807e001c0218001096e126c00184bd06c20dcc0068037002246fc9d8961d0c95000600c84ab007e001c00e800500221b7c0298043009e004c1b08035008e00049a88cb328063ab200ec0430032014c08084ab06c2004436f93b126a203ec6598076803300fc00384b50086003401b80110006013c8df80472762040ca9b864a8027010c001806d007e001c02980110dbe006c25a8499002602a40a68c1502b1004e01f80070086006c25a8499093612f400680370022000c06987e50032004c010889b0c96100200cc043007e001c00d84bd01a61f9425a80110032208c17a401980224ec407f4015a112369c0a5907c802300d400e855100220114021801b11b2074a008c01d0aa2000c021803700da01640068007002a1ccc00884b506aa008c00c8a41148628e431f8653251220dc3f08e908047010c02c801d0aa2) (ReplayFast.packedGroup 3 0xc000806d0085000602180010012003c00281c1000200b400840018086002c00280010022000c02c800700d612d49e384b700c20d840068013264500360028059000e12d41b08003000201ac03084b7278e002c008800d002702b405b90df02de02ec0008059000601ac03090df05ea0042006c01300b2000c000806b00c20034008937911bd004e0028059000e12d41b08003000201ac03084b7278e003401b800b0012004403980e900564de424594270f9601f2005c0010016012c86b804300b20f4c1b0806f07a9002e00580090002004c230801f08ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38389 : (runProg 6 (evenMask 217) (s38389,get4 s38389 0) p38389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 54] [57] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h32 h52 h56 h63 h64 h68 h76 h84 h89 h90 h94 h96 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38389 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R (R Z7730 u24 24) u52 52),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),(R Z5259 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1928,Z6268,Z1928,Z1928⟩,⟨Z2661,Z7002,Z2661,Z2661⟩⟩,⟨⟨Z270,(R Z4219 u107 107),Z7837,Z270⟩,⟨(R u7 Z1146 7),Z5494,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z6557 u28 28),Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z7176,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4590 u107 107),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5721 u107 107) u117 117),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R Z2321 u61 61),(R Z6761 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3230 63),(R Z7357 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z691,(R Z4970 u107 107),Z691,Z691⟩,⟨Z1765,(R Z5976 u68 68),Z1765,Z1765⟩,⟨Z2495,(R Z6857 u68 68),Z2495,Z2495⟩,⟨Z3615,Z7548,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7750 u28 28),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5288 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z6332,Z1957,Z1957⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4340,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5540,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2163 106),Z6636,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7238 u24 24) u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z553 12),Z4631,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5789 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2368 62),(R Z6786 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3335,Z7428,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z5005,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z6028 u68 68),Z1819,Z1819⟩,⟨(R u57 Z2518 57),(R Z6878 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7591 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,Z7772,(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z5425,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z6424,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),Z7090,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4403,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z5577 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R Z6716 u68 68),Z2196,Z2196⟩,⟨Z3103,Z7262,Z3103,Z3103⟩⟩,⟨⟨Z626,Z4686,Z626,Z626⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z6811 u68 68),Z2429,Z2429⟩,⟨Z3437,Z7456,Z3437,Z3437⟩⟩,⟨⟨(R u32 (R u12 Z770 12) 32),Z5036,(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1850,Z6108,Z1850,Z1850⟩,⟨Z2596,Z6920,Z2596,Z2596⟩,⟨Z3719,(R Z7639 u24 24),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4095,(R Z7801 u52 52),(R u12 Z159 12)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z6500 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7142,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4499 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1447,(R Z5683 u117 117),Z1447,Z1447⟩,⟨(R Z2263 u42 42),(R Z6744 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u62 Z3188 62),(R Z7288 u52 52),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z655,Z4929,Z655,Z655⟩,⟨(R u106 Z1740 106),(R Z5858 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2472,(R (R Z6838 u24 24) u68 68),Z2472,Z2472⟩,⟨Z3521,(R Z7484 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z5216,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z6196 u28 28),Z1893,Z1893⟩,⟨(R Z2635 u52 52),Z6968,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3776,(R (R Z7696 u24 24) u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R Z7735 u28 28),(R u1 Z17 1)⟩,⟨Z917,Z5263,Z917,Z917⟩,⟨Z1936,(R Z6288 u52 52),Z1936,Z1936⟩,⟨Z2665,Z7019,Z2665,Z2665⟩⟩,⟨⟨Z290,Z4235,(R Z7846 u52 52),Z290⟩,⟨(R u71 Z1161 71),(R Z5523 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z6572,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2956 121),Z7193,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4602 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u32 Z1554 32),Z5727,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2339,(R Z6767 u68 68),Z2339,Z2339⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7369,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4975 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1788,(R (R Z5992 u28 28) u68 68),Z1788,Z1788⟩,⟨Z2500,(R (R Z6861 u52 52) u68 68),Z2500,Z2500⟩,⟨Z3619,Z7565,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R (R Z7757 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5296,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1962,(R Z6360 u24 24),Z1962,Z1962⟩,⟨(R Z2743 u61 61),Z7048,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4351,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1328 90),(R Z5557 u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2169 106),Z6656,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3033 57),(R Z7245 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4643,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5794 u107 107),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u126 Z2384 126),(R Z6790 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,(R Z7441 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z5010,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z6056,Z1825,Z1825⟩,⟨(R u121 Z2547 121),(R Z6882 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R (R Z7595 u28 28) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R Z7780 u52 52),(R u65 Z71 65)⟩,⟨Z1076,Z5443,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6445,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z7102,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4414,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1374,Z5656,Z1374,Z1374⟩,⟨Z2212,(R Z6725 u68 68),Z2212,Z2212⟩,⟨Z3107,Z7267,Z3107,Z3107⟩⟩,⟨⟨Z632,(R Z4695 u117 117),Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5824 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6819 u28 28) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3452,Z7461,Z3452,Z3452⟩⟩,⟨⟨(R u32 (R u12 Z777 12) 32),Z5042,(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1858,Z6136,Z1858,Z1858⟩,⟨Z2605,Z6926,Z2605,Z2605⟩,⟨Z3735,(R (R Z7650 u28 28) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u117 117),(R Z7810 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5476 u107 107),Z1115,Z1115⟩,⟨Z2030,(R Z6512 u24 24),Z2030,Z2030⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7147,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4518 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R Z5689 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2285,(R Z6748 u68 68),Z2285,Z2285⟩,⟨(R u62 Z3192 62),Z7295,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z663,(R Z4933 u117 117),Z663,Z663⟩,⟨(R u106 Z1746 106),Z5886,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2479 u64 64),(R (R Z6843 u28 28) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3531,(R (R Z7512 u24 24) u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),Z5228,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6212,Z1899,Z1899⟩,⟨Z2645,Z6975,Z2645,Z2645⟩,⟨Z3783,(R Z7705 u24 24),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7739 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z943,(R Z5278 u107 107),Z943,Z943⟩,⟨Z1946,Z6304,Z1946,Z1946⟩,⟨Z2706,(R Z7025 u52 52),Z2706,Z2706⟩⟩,⟨⟨Z294,Z4247,(R Z7852 u52 52),Z294⟩,⟨(R u71 Z1169 71),Z5527,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),Z7199,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4608 u107 107) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 (R u32 Z1563 32) 63),(R Z5734 u117 117),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2346,(R Z6772 u68 68),Z2346,Z2346⟩,⟨Z3318,(R Z7390 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4994,Z705,Z705⟩,⟨Z1794,(R Z6004 u68 68),Z1794,Z1794⟩,⟨Z2504,(R Z6866 u68 68),Z2504,Z2504⟩,⟨Z3641,(R Z7581 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7762 u28 28),(R u1 Z39 1)⟩,⟨Z1044,(R Z5303 u117 117),Z1044,Z1044⟩,⟨Z1971,Z6392,Z1971,Z1971⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7071 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4379,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5562 u117 117),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u106 Z2177 106),Z6680,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3059 121),(R Z7250 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨Z1659,(R Z5800 u107 107),Z1659,Z1659⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6798 u68 68),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3382,(R Z7445 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z5024 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z6072,Z1833,Z1833⟩,⟨Z2579,Z6896,Z2579,Z2579⟩,⟨Z3675,Z7613,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R Z7789 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1093,Z5448,Z1093,Z1093⟩,⟨(R u7 Z1997 7),Z6460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7124 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4478 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R Z5672 u107 107),Z1384,Z1384⟩,⟨(R u12 Z2249 12),(R Z6732 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3117,Z7275,Z3117,Z3117⟩⟩,⟨⟨Z646,(R Z4714 u117 117),Z646,Z646⟩,⟨(R u65 Z1704 65),(R Z5833 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R (R (R Z6829 u24 24) u28 28) u68 68),Z2454,Z2454⟩,⟨Z3458,(R Z7466 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z806 u76 76),Z5049,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1867 u68 68),Z6152,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2611 u122 122),(R Z6936 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,Z7674,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4195,(R Z7821 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z5482,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u56 Z2044 56),(R Z6524 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2933 57),Z7155,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4526,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5696,Z1487,Z1487⟩,⟨Z2299,(R (R Z6753 u24 24) u68 68),Z2299,Z2299⟩,⟨(R u126 Z3197 126),Z7323,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z675,Z4955,Z675,Z675⟩,⟨(R u106 Z1752 106),Z5934,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2485,(R (R Z6847 u28 28) u68 68),Z2485,Z2485⟩,⟨Z3574,(R Z7518 u24 24),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),Z5247,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z6236,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2651,Z6981,Z2651,Z2651⟩,⟨Z3789,(R Z7714 u24 24),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7744 u28 28),(R u65 Z25 65)⟩,⟨Z961,(R Z5283 u107 107),Z961,Z961⟩,⟨Z1951,Z6316,Z1951,Z1951⟩,⟨(R Z2716 u84 84),Z7038,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z298,Z4322,Z298,Z298⟩,⟨(R u71 Z1175 71),Z5535,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6616,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7216 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u12 Z547 12),Z4623,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1600 u96 96),Z5741,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2356 62),(R (R Z6782 u24 24) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,(R Z7412 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4998 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),(R Z6020 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2509 57),(R (R Z6872 u52 52) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R Z7587 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R (R Z7766 u28 28) u52 52),(R u1 Z43 1)⟩,⟨Z1051,Z5420,Z1051,Z1051⟩,⟨Z1975,(R Z6408 u24 24),Z1975,Z1975⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7078,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4391,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5568 u117 117),Z1358,Z1358⟩,⟨(R (R u106 Z2186 106) u122 122),Z6708,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7255 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z620,Z4667,Z620,Z620⟩,⟨(R u1 Z1674 1),(R (R Z5807 u107 107) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2402,(R (R Z6804 u52 52) u68 68),Z2402,Z2402⟩,⟨Z3424,(R Z7450 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),Z5030,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1845,Z6092,Z1845,Z1845⟩,⟨Z2585,Z6909,Z2585,Z2585⟩,⟨Z3691,(R Z7630 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4087 u107 107),(R Z7796 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u24 24),(R Z5455 u107 107),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u71 Z2013 71),Z6484,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2836 63),(R Z7130 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4490,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u89 89),(R (R Z5676 u107 107) u117 117),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2259,(R (R Z6738 u28 28) u68 68),Z2259,Z2259⟩,⟨(R Z3121 u122 122),Z7283,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z651,Z4923,Z651,Z651⟩,⟨(R Z1734 u42 42),Z5845,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,(R (R Z6834 u24 24) u68 68),Z2459,Z2459⟩,⟨Z3510,Z7475,Z3510,Z3510⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5211,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨Z2629,(R Z6957 u52 52),Z2629,Z2629⟩,⟨Z3762,(R (R Z7692 u24 24) u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z247,Z4205,Z7827,Z247⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨Z2058,(R Z6532 u24 24),Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7163,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4539 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5717 u107 107),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R Z2316 u61 61),(R Z6757 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3207 126),Z7338,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,(R Z4962 u117 117),Z679,Z679⟩,⟨(R u106 Z1756 106),(R Z5960 u68 68),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2489,(R Z6852 u68 68),Z2489,Z2489⟩,⟨Z3594,(R Z7527 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u90 Z895 90),Z5252,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,(R Z6252 u24 24),Z1924,Z1924⟩,⟨Z2657,(R Z6991 u24 24),Z2657,Z2657⟩,⟨Z3806,(R Z7723 u24 24),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R (R Z7732 u24 24) u52 52),(R u1 Z7 1)⟩,⟨Z909,Z5260,Z909,Z909⟩,⟨Z1929,Z6272,Z1929,Z1929⟩,⟨Z2662,Z7003,Z2662,Z2662⟩⟩,⟨⟨Z287,Z4223,Z7841,Z287⟩,⟨(R u7 Z1148 7),(R Z5495 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z6560 u28 28),Z2074,Z2074⟩,⟨(R (R u57 Z2948 57) u61 61),Z7189,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4594 u107 107),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5723 u107 107),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2325,(R (R Z6762 u52 52) u68 68),Z2325,Z2325⟩,⟨(R u63 Z3231 63),(R Z7358 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨Z1773,(R Z5980 u68 68),Z1773,Z1773⟩,⟨Z2497,(R Z6858 u68 68),Z2497,Z2497⟩,⟨Z3616,Z7557,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7751 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),Z5290,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1959,Z6337,Z1959,Z1959⟩,⟨Z2738,Z7045,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4342,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5551 u107 107),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z6640,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7241 u24 24),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4635 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1605 u127 127),(R Z5790 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2377 126),(R Z6787 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,(R (R Z7434 u24 24) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6044,Z1820,Z1820⟩,⟨(R u121 Z2535 121),(R (R Z6879 u52 52) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7592 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u107 107),Z7777,(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),Z5426,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),Z6428,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R Z7096 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4405 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),Z5579,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2198,(R (R Z6720 u24 24) u68 68),Z2198,Z2198⟩,⟨Z3104,(R Z7263 u52 52),Z3104,Z3104⟩⟩,⟨⟨Z628,Z4687,Z628,Z628⟩,⟨(R u65 Z1692 65),(R Z5819 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,(R Z6813 u68 68),Z2431,Z2431⟩,⟨Z3443,Z7457,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z771 12),Z5037,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1852,Z6112,Z1852,Z1852⟩,⟨Z2598,(R Z6921 u24 24),Z2598,Z2598⟩,⟨Z3722,(R (R Z7641 u24 24) u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4099,(R Z7806 u52 52),(R u20 Z160 20)⟩,⟨Z1109,(R Z5473 u107 107),Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R Z6504 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7143 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4500 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1455,Z5685,Z1455,Z1455⟩,⟨(R u106 Z2279 106),(R Z6745 u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u62 Z3189 62),(R Z7290 u52 52),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z656,Z4930,Z656,Z656⟩,⟨Z1741,(R Z5864 u117 117),Z1741,Z1741⟩,⟨(R Z2475 u64 64),(R (R Z6839 u28 28) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3527,(R Z7486 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z828 1),(R Z5218 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,Z6200,Z1894,Z1894⟩,⟨Z2640,(R Z6969 u52 52),Z2640,Z2640⟩,⟨Z3778,(R Z7699 u24 24),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R Z7736 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z919 20),(R Z5264 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1937,Z6292,Z1937,Z1937⟩,⟨Z2694,Z7021,Z2694,Z2694⟩⟩,⟨⟨Z291,(R Z4239 u117 117),Z7847,Z291⟩,⟨(R u71 Z1163 71),Z5524,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6576,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2958 121),Z7194,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4603 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5728 u117 117),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2342,(R (R Z6768 u24 24) u68 68),Z2342,Z2342⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7380,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4977,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1790,(R Z5996 u68 68),Z1790,Z1790⟩,⟨Z2501,(R Z6863 u68 68),Z2501,Z2501⟩,⟨Z3620,(R Z7566 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7759 u28 28),(R u65 Z34 65)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨Z1963,Z6368,Z1963,Z1963⟩,⟨(R Z2744 u61 61),Z7049,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4355 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5559,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u106 Z2171 106),Z6661,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3034 57),(R (R Z7246 u24 24) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4644,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R Z5796 u107 107),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R (R Z6791 u52 52) u68 68),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3375,(R (R Z7442 u24 24) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R Z5021 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,(R Z6057 u24 24),Z1827,Z1827⟩,⟨(R u121 Z2548 121),(R (R Z6883 u52 52) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7596 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4064,Z7781,Z88⟩,⟨Z1081,(R Z5445 u107 107),Z1081,Z1081⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7118 u24 24) u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,Z5657,Z1375,Z1375⟩,⟨Z2242,(R Z6726 u68 68),Z2242,Z2242⟩,⟨Z3114,Z7268,Z3114,Z3114⟩⟩,⟨⟨Z635,Z4702,Z635,Z635⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),(R Z6821 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,Z7463,Z3454,Z3454⟩⟩,⟨⟨Z788,(R Z5043 u117 117),Z788,Z788⟩,⟨Z1861,Z6144,Z1861,Z1861⟩,⟨(R Z2607 u122 122),Z6929,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3737,Z7654,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,Z7812,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R (R Z5477 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2032,(R Z6516 u24 24),Z2032,Z2032⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),Z7148,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4519 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u61 61),Z5691,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6749 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 Z3193 62),Z7304,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z667,Z4935,Z667,Z667⟩,⟨(R u106 Z1749 106),Z5898,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2480 u64 64),(R (R Z6844 u28 28) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3533,(R Z7513 u24 24),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z847 65),Z5229,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6216,Z1902,Z1902⟩,⟨Z2646,Z6976,Z2646,Z2646⟩,⟨Z3784,(R Z7707 u24 24),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7740 u28 28),(R u65 Z22 65)⟩,⟨Z954,(R Z5279 u107 107),Z954,Z954⟩,⟨Z1947,(R Z6305 u24 24),Z1947,Z1947⟩,⟨(R Z2713 u120 120),Z7026,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z295,Z4248,Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z5528 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z6596 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7200 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4614 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),Z5736,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2347,(R Z6773 u68 68),Z2347,Z2347⟩,⟨Z3319,Z7396,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),Z4995,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,(R Z6008 u68 68),Z1797,Z1797⟩,⟨Z2505,(R (R Z6867 u52 52) u68 68),Z2505,Z2505⟩,⟨Z3642,(R Z7582 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7763 u28 28),(R u1 Z40 1)⟩,⟨Z1046,Z5305,Z1046,Z1046⟩,⟨Z1972,Z6397,Z1972,Z1972⟩,⟨(R u62 Z2777 62),(R Z7072 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4380,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5564,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u106 Z2180 106),Z6688,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7252 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z606,(R Z4658 u117 117),Z606,Z606⟩,⟨(R u1 Z1663 1),(R Z5802 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6799 u68 68),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5025 u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,Z6076,Z1836,Z1836⟩,⟨(R Z2581 u52 52),Z6902,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3677,Z7614,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,Z7791,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u24 24),Z5449,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u71 Z2007 71),Z6468,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7125 u24 24),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4480 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1388 u89 89),(R Z5673 u107 107),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2250,(R Z6733 u68 68),Z2250,Z2250⟩,⟨(R Z3118 u122 122),(R Z7276 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z647,(R Z4715 u117 117),Z647,Z647⟩,⟨Z1706,(R Z5839 u117 117),Z1706,Z1706⟩,⟨Z2455,(R (R Z6831 u24 24) u68 68),Z2455,Z2455⟩,⟨Z3500,Z7470,Z3500,Z3500⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5052 u117 117),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1868 u68 68),Z6168,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2612 u122 122),Z6939,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3758,(R (R Z7688 u24 24) u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4197,Z7823,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5483,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2047 56),(R (R Z6525 u24 24) u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2935 57),(R Z7156 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4527,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5698 u117 117),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2304,(R (R Z6754 u28 28) u68 68),Z2304,Z2304⟩,⟨(R u126 Z3198 126),Z7329,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z676,(R Z4957 u107 107),Z676,Z676⟩,⟨(R u106 Z1753 106),Z5942,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2486,(R Z6848 u68 68),Z2486,Z2486⟩,⟨Z3575,(R (R Z7520 u24 24) u52 52),Z3575,Z3575⟩⟩,⟨⟨(R Z859 u89 89),(R Z5249 u107 107),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1921 u117 117),Z6240,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2652,(R Z6986 u24 24),Z2652,Z2652⟩,⟨Z3801,(R Z7715 u24 24),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R Z7745 u28 28),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z5285,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,Z6320,Z1953,Z1953⟩,⟨(R (R Z2717 u84 84) u120 120),Z7039,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4334 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5536,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6620,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4624,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5743 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2358 62),(R (R Z6783 u28 28) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,(R Z7413 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z5000,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),(R (R Z6021 u52 52) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2512 57),(R Z6874 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7588 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z7767 u28 28),(R u1 Z44 1)⟩,⟨Z1054,(R Z5422 u107 107),Z1054,Z1054⟩,⟨Z1976,(R Z6412 u28 28),Z1976,Z1976⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7080 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4392,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,Z5570,Z1361,Z1361⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6712 u52 52),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7256 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4675,Z621,Z621⟩,⟨(R u1 Z1675 1),(R Z5809 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2404 63),(R (R Z6807 u24 24) u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,(R (R Z7451 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z754,Z5031,Z754,Z754⟩,⟨Z1846,Z6097,Z1846,Z1846⟩,⟨(R Z2586 u52 52),Z6911,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3696,(R Z7632 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4088 u107 107),Z7798,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1103,Z5456,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2839 63),(R Z7132 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4492,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1393 u89 89),(R Z5678 u107 107),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u12 Z2260 12),(R Z6740 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3123 u122 122),Z7284,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z652,Z4925,Z652,Z652⟩,⟨Z1735,(R Z5848 u117 117),Z1735,Z1735⟩,⟨Z2461,(R (R Z6835 u24 24) u68 68),Z2461,Z2461⟩,⟨Z3512,Z7479,Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z5213 u107 107),Z811,Z811⟩,⟨Z1876,Z6184,Z1876,Z1876⟩,⟨Z2630,(R Z6961 u28 28),Z2630,Z2630⟩,⟨Z3763,(R (R Z7693 u24 24) u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z267,Z4206,(R Z7828 u52 52),Z267⟩,⟨(R u7 Z1141 7),Z5489,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z6548 u28 28),Z2061,Z2061⟩,⟨(R u57 Z2940 57),(R Z7165 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4540 u117 117),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5718 u107 107),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2318 u61 61),(R Z6758 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7339,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z680,Z4964,Z680,Z680⟩,⟨Z1757,(R Z5964 u68 68),Z1757,Z1757⟩,⟨Z2490,(R Z6853 u68 68),Z2490,Z2490⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z897,Z5253,Z897,Z897⟩,⟨Z1925,(R Z6256 u28 28),Z1925,Z1925⟩,⟨Z2658,(R Z6995 u28 28),Z2658,Z2658⟩,⟨Z3808,(R (R Z7725 u24 24) u52 52),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R Z7733 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),Z5261,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z6276,Z1931,Z1931⟩,⟨Z2663,Z7008,Z2663,Z2663⟩⟩,⟨⟨Z288,Z4227,Z7843,Z288⟩,⟨(R u7 Z1149 7),Z5497,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R (R Z6564 u28 28) u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2954 121),(R Z7191 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,(R Z4595 u107 107),Z493,Z493⟩,⟨(R u62 Z1520 62),Z5725,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2332,(R Z6763 u68 68),Z2332,Z2332⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7363,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4972,Z696,Z696⟩,⟨Z1779,(R Z5984 u68 68),Z1779,Z1779⟩,⟨Z2498,(R Z6859 u68 68),Z2498,Z2498⟩,⟨Z3617,(R Z7559 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R (R Z7752 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z5292,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1960,Z6340,Z1960,Z1960⟩,⟨(R Z2740 u61 61),Z7046,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4343,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5552 u107 107),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u106 Z2166 106),Z6644,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7243 u24 24),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4636 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u32 Z1609 32),(R Z5791 u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6788 u68 68),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3341,(R Z7437 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6048,Z1822,Z1822⟩,⟨(R u121 Z2541 121),(R Z6880 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7593 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,Z7778,(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R Z5427 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),Z6432,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),(R Z7097 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4407 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R Z5582 u117 117),Z1372,Z1372⟩,⟨Z2207,(R (R Z6721 u28 28) u68 68),Z2207,Z2207⟩,⟨Z3105,Z7265,Z3105,Z3105⟩⟩,⟨⟨Z629,Z4688,Z629,Z629⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6816 u52 52) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3446,Z7458,Z3446,Z3446⟩⟩,⟨⟨(R u32 Z774 32),(R Z5038 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1855,Z6124,Z1855,Z1855⟩,⟨Z2599,(R Z6922 u28 28),Z2599,Z2599⟩,⟨Z3725,(R Z7643 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4100,Z7808,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1112,(R Z5474 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z6505 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7145,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4506,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,Z5687,Z1461,Z1461⟩,⟨(R u106 Z2280 106),(R (R Z6746 u52 52) u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u62 Z3190 62),Z7291,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨(R u106 Z1743 106),(R Z5874 u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2477 u64 64),(R (R Z6840 u28 28) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,Z7487,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z830 1),Z5223,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1895,Z6204,Z1895,Z1895⟩,⟨Z2642,(R Z6972 u28 28),Z2642,Z2642⟩,⟨Z3780,(R Z7701 u24 24),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7737 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),Z5266,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1939,Z6296,Z1939,Z1939⟩,⟨Z2695,Z7022,Z2695,Z2695⟩⟩,⟨⟨Z292,(R Z4240 u117 117),(R Z7848 u52 52),Z292⟩,⟨(R u71 Z1165 71),Z5525,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z6580,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2959 121),Z7195,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z519,(R Z4604 u107 107),Z519,Z519⟩,⟨(R u32 Z1559 32),Z5730,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2344,(R (R Z6769 u28 28) u68 68),Z2344,Z2344⟩,⟨(R u126 Z3302 126),Z7383,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4991,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,(R Z6000 u68 68),Z1791,Z1791⟩,⟨Z2502,(R Z6864 u68 68),Z2502,Z2502⟩,⟨Z3632,(R Z7568 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7760 u28 28),(R u1 Z36 1)⟩,⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨Z1966,Z6376,Z1966,Z1966⟩,⟨(R Z2745 u61 61),(R Z7051 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4363,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5560,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u106 Z2173 106),Z6664,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3046 121),(R Z7247 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4650,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R Z5797 u107 107),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,⟨(R u126 Z2388 126),(R (R Z6795 u24 24) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7443 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R Z5022 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1829,(R Z6060 u24 24),Z1829,Z1829⟩,⟨(R Z2556 u117 117),Z6893,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,(R Z7603 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,Z7787,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5446,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z6452 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R Z7121 u24 24),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4416,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R Z5659 u117 117),Z1376,Z1376⟩,⟨Z2247,(R (R Z6729 u52 52) u68 68),Z2247,Z2247⟩,⟨Z3115,Z7269,Z3115,Z3115⟩⟩,⟨⟨Z641,Z4703,Z641,Z641⟩,⟨(R u65 Z1701 65),(R Z5828 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6823 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3455,Z7464,Z3455,Z3455⟩⟩,⟨⟨Z799,Z5045,Z799,Z799⟩,⟨Z1865,Z6148,Z1865,Z1865⟩,⟨(R Z2608 u122 122),Z6931,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3738,(R Z7665 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4115,(R Z7813 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5479 u107 107),Z1121,Z1121⟩,⟨Z2041,(R Z6517 u24 24),Z2041,Z2041⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7153,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4523,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u61 61),Z5693,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2295,(R Z6750 u68 68),Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7310 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z670,Z4952,Z670,Z670⟩,⟨Z1750,Z5902,Z1750,Z1750⟩,⟨Z2481,(R (R Z6845 u28 28) u68 68),Z2481,Z2481⟩,⟨Z3534,(R Z7515 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R Z5231 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z6224,Z1908,Z1908⟩,⟨Z2647,Z6978,Z2647,Z2647⟩,⟨Z3786,(R Z7708 u24 24),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7741 u28 28),(R u65 Z23 65)⟩,⟨Z956,(R Z5280 u107 107),Z956,Z956⟩,⟨Z1948,(R Z6308 u24 24),Z1948,Z1948⟩,⟨(R (R Z2714 u84 84) u120 120),Z7031,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z296,Z4315,Z296,Z296⟩,⟨(R u71 Z1172 71),Z5530,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z6600,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7204 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4615 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1590,Z5738,Z1590,Z1590⟩,⟨Z2348,(R Z6774 u68 68),Z2348,Z2348⟩,⟨Z3321,(R Z7400 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4996,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),(R Z6012 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2506,(R Z6869 u68 68),Z2506,Z2506⟩,⟨Z3644,(R Z7584 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R (R Z7764 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z1047,(R Z5308 u117 117),Z1047,Z1047⟩,⟨Z1973,Z6400,Z1973,Z1973⟩,⟨(R u62 Z2780 62),Z7074,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4387 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5566,Z1341,Z1341⟩,⟨(R (R u106 Z2183 106) u122 122),Z6700,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3071,(R Z7253 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z609,(R Z4659 u117 117),Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R Z5803 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z6801 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,(R Z7448 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R Z5027 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1842 u52 52),Z6080,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2582 u52 52),Z6905,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3689,Z7623,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R Z7792 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u24 24),(R Z5450 u117 117),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u71 Z2010 71),Z6472,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7126 u24 24) u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4484,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1389 u89 89),(R Z5674 u107 107),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u12 Z2251 12),(R Z6735 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3119 u122 122),Z7278,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z649,(R Z4716 u117 117),Z649,Z649⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨Z2456,(R (R Z6832 u24 24) u68 68),Z2456,Z2456⟩,⟨Z3501,Z7471,Z3501,Z3501⟩⟩,⟨⟨(R Z808 u96 96),Z5208,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1869 u68 68),Z6172,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3759,(R (R Z7689 u24 24) u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4198,Z7824,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5484 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R (R Z6528 u24 24) u52 52),Z2052,Z2052⟩,⟨(R u57 Z2936 57),Z7158,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨(R (R Z1496 u89 89) u94 94),Z5700,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2310,(R Z6755 u68 68),Z2310,Z2310⟩,⟨(R u126 Z3201 126),(R Z7332 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z677,Z4958,Z677,Z677⟩,⟨Z1754,Z5950,Z1754,Z1754⟩,⟨Z2487,(R Z6849 u68 68),Z2487,Z2487⟩,⟨Z3589,(R Z7522 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z864,Z5250,Z864,Z864⟩,⟨(R Z1922 u117 117),Z6244,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2655,(R Z6988 u24 24),Z2655,Z2655⟩,⟨Z3803,(R (R Z7716 u24 24) u52 52),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R (R Z7746 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5286,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z6324,Z1954,Z1954⟩,⟨(R (R Z2718 u84 84) u120 120),Z7040,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4335 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5537,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z6628,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7225 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4627,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5745,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),(R Z6784 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3328,Z7420,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R Z5003 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),(R (R Z6024 u52 52) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2515 57),(R Z6875 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7589 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R (R Z7768 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z1060,Z5423,Z1060,Z1060⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7084 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨(R Z1362 u28 28),(R Z5573 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6713 u68 68),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7258,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z623,(R Z4679 u117 117),Z623,Z623⟩,⟨(R u1 Z1677 1),(R (R Z5812 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2407 63),(R (R Z6808 u28 28) u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,(R Z7452 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z5032 u117 117),Z758,Z758⟩,⟨Z1847,Z6100,Z1847,Z1847⟩,⟨Z2589,Z6912,Z2589,Z2589⟩,⟨Z3716,(R (R Z7633 u24 24) u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4091,Z7799,(R u20 Z157 20)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z6493 u24 24) u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2840 63),(R Z7133 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4494,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),Z5680,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2261 12),(R Z6741 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7285 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨(R Z1736 u42 42),(R Z5853 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2463,(R (R Z6836 u24 24) u68 68),Z2463,Z2463⟩,⟨Z3515,(R Z7481 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),Z5214,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z6188,Z1879,Z1879⟩,⟨Z2632,Z6962,Z2632,Z2632⟩,⟨Z3764,(R (R Z7694 u24 24) u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z268,Z4208,(R Z7830 u52 52),Z268⟩,⟨(R u7 Z1143 7),(R Z5490 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z6552 u28 28),Z2067,Z2067⟩,⟨(R u57 Z2941 57),(R Z7168 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4547,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R Z5719 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2319 u61 61),(R Z6759 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u63 Z3228 63),(R Z7353 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z683,Z4967,Z683,Z683⟩,⟨(R u106 Z1758 106),(R Z5968 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2491,(R (R Z6854 u52 52) u68 68),Z2491,Z2491⟩,⟨Z3613,Z7541,Z3613,Z3613⟩⟩,⟨⟨(R u90 Z899 90),(R Z5254 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1926,Z6260,Z1926,Z1926⟩,⟨Z2659,(R Z6997 u28 28),Z2659,Z2659⟩,⟨Z3809,(R Z7727 u24 24),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R Z7734 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z5262,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1935,Z6284,Z1935,Z1935⟩,⟨Z2664,Z7016,Z2664,Z2664⟩⟩,⟨⟨Z289,Z4231,(R Z7844 u52 52),Z289⟩,⟨(R u71 Z1158 71),(R Z5504 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z6568 u28 28),Z2078,Z2078⟩,⟨(R u121 Z2955 121),(R Z7192 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4599 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1553,Z5726,Z1553,Z1553⟩,⟨Z2336,(R Z6764 u68 68),Z2336,Z2336⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7365,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4973,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1787,(R (R Z5988 u24 24) u68 68),Z1787,Z1787⟩,⟨Z2499,(R Z6860 u68 68),Z2499,Z2499⟩,⟨Z3618,(R Z7564 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7756 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5294 u117 117),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1961,Z6348,Z1961,Z1961⟩,⟨(R Z2741 u61 61),Z7047,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5554 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2167 106),Z6652,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3032 57),(R Z7244 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4642,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R Z5792 u107 107) u117 117),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6789 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R Z7440 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R Z5008 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R u121 Z2542 121),(R (R Z6881 u52 52) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z7594 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,Z7779,(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),Z5429,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z7100,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5654 u107 107),Z1373,Z1373⟩,⟨Z2210,(R Z6723 u68 68),Z2210,Z2210⟩,⟨Z3106,Z7266,Z3106,Z3106⟩⟩,⟨⟨Z631,(R Z4694 u117 117),Z631,Z631⟩,⟨(R u65 Z1695 65),Z5823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u107 107),(R (R Z6818 u24 24) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3451,(R Z7459 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u32 (R u12 Z775 12) 32),Z5040,(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨Z1856,(R Z6128 u24 24),Z1856,Z1856⟩,⟨Z2602,Z6923,Z2602,Z2602⟩,⟨Z3733,(R Z7648 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z4103,Z7809,Z194⟩,⟨Z1114,(R Z5475 u107 107),Z1114,Z1114⟩,⟨Z2024,(R Z6508 u24 24),Z2024,Z2024⟩,⟨(R (R Z2877 u117 117) u127 127),Z7146,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,Z5688,Z1464,Z1464⟩,⟨(R u106 Z2282 106),(R Z6747 u68 68),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u62 Z3191 62),(R Z7292 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z661,Z4932,Z661,Z661⟩,⟨Z1744,Z5878,Z1744,Z1744⟩,⟨(R Z2478 u64 64),(R (R Z6841 u28 28) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3530,(R Z7488 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),Z5224,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6208,Z1897,Z1897⟩,⟨Z2643,Z6973,Z2643,Z2643⟩,⟨Z3782,(R (R Z7703 u24 24) u52 52),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7738 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z5277 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1942,Z6300,Z1942,Z1942⟩,⟨Z2700,Z7024,Z2700,Z2700⟩⟩,⟨⟨Z293,Z4246,Z7850,Z293⟩,⟨(R u71 Z1167 71),Z5526,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z6584,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2961 121),Z7198,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4607 u107 107) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5732,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2345,(R Z6771 u68 68),Z2345,Z2345⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7384,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4993 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1792,(R Z6001 u68 68),Z1792,Z1792⟩,⟨Z2503,(R Z6865 u68 68),Z2503,Z2503⟩,⟨Z3635,(R (R Z7578 u24 24) u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R (R Z7761 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z1038,Z5301,Z1038,Z1038⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨Z2772,Z7062,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),Z4376,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5561,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u106 Z2175 106),Z6672,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3048 121),(R Z7248 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4654,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R Z5798 u107 107) u117 117),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨(R u126 Z2390 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,(R Z7444 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,⟨Z3672,Z7607,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,Z7788,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1084,Z5447,Z1084,Z1084⟩,⟨(R u7 Z1996 7),(R Z6456 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2826 56),(R Z7123 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4472,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1377,Z5661,Z1377,Z1377⟩,⟨Z2248,(R Z6731 u68 68),Z2248,Z2248⟩,⟨Z3116,Z7273,Z3116,Z3116⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6827 u52 52) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3456,Z7465,Z3456,Z3456⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5047 u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1866 u68 68),Z6149,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2610 u122 122),Z6934,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3739,(R Z7671 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R Z7817 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),Z5481,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 Z2042 56),(R Z6521 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),Z7154,(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),(R Z5694 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2297,(R Z6751 u68 68),Z2297,Z2297⟩,⟨(R u126 Z3195 126),(R Z7322 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z673,Z4954,Z673,Z673⟩,⟨Z1751,Z5918,Z1751,Z1751⟩,⟨Z2482,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2482,Z2482⟩,⟨Z3572,(R Z7516 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),Z5233,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6232,Z1919,Z1919⟩,⟨Z2649,Z6979,Z2649,Z2649⟩,⟨Z3787,(R Z7713 u24 24),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7743 u28 28),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5281 u107 107) u117 117),Z958,Z958⟩,⟨Z1949,(R Z6312 u28 28),Z1949,Z1949⟩,⟨(R (R Z2715 u84 84) u120 120),Z7035,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z297,Z4316,Z297,Z297⟩,⟨(R u71 Z1174 71),Z5534,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6604,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3018,Z7211,Z3018,Z3018⟩⟩,⟨⟨(R Z545 u107 107),(R Z4616 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1591,(R Z5739 u117 117),Z1591,Z1591⟩,⟨(R u62 Z2351 62),(R Z6780 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3322,(R Z7409 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4997,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R Z6016 u68 68),Z1814,Z1814⟩,⟨Z2507,(R Z6870 u68 68),Z2507,Z2507⟩,⟨Z3645,(R (R Z7586 u24 24) u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7765 u28 28),(R u1 Z42 1)⟩,⟨Z1049,Z5419,Z1049,Z1049⟩,⟨Z1974,Z6404,Z1974,Z1974⟩,⟨(R u62 Z2781 62),Z7075,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4390,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z5567,Z1355,Z1355⟩,⟨(R (R u106 Z2185 106) u122 122),Z6705,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7254 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z615,Z4666,Z615,Z615⟩,⟨(R u1 Z1672 1),(R Z5805 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z6802 u68 68),Z2401,Z2401⟩,⟨Z3390,(R Z7449 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z5029,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u52 52),Z6084,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2584 u52 52),(R Z6906 u24 24),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3690,(R Z7625 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4086 u107 107),(R Z7794 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1101,Z5452,Z1101,Z1101⟩,⟨(R u71 Z2012 71),Z6476,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7128 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z387,Z4486,Z387,Z387⟩,⟨(R Z1390 u89 89),(R Z5675 u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u12 Z2252 12),(R (R Z6737 u24 24) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3120 u122 122),Z7279,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z650,Z4922,Z650,Z650⟩,⟨Z1724,(R Z5843 u117 117),Z1724,Z1724⟩,⟨Z2458,(R (R Z6833 u24 24) u68 68),Z2458,Z2458⟩,⟨Z3505,(R Z7472 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5210,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1870 u68 68),Z6176,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2626,Z6943,Z2626,Z2626⟩,⟨Z3760,(R (R Z7690 u24 24) u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4199,(R Z7825 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z5486,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2057,(R Z6529 u24 24),Z2057,Z2057⟩,⟨(R u57 Z2937 57),Z7159,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4535,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1497 u94 94),(R Z5703 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2313,(R Z6756 u68 68),Z2313,Z2313⟩,⟨(R u126 Z3202 126),Z7337,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z678,Z4959,Z678,Z678⟩,⟨(R u106 Z1755 106),(R Z5956 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2488,(R Z6851 u68 68),Z2488,Z2488⟩,⟨Z3591,(R Z7524 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z877 20),Z5251,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1923 u117 117),Z6248,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2656,(R (R Z6990 u24 24) u52 52),Z2656,Z2656⟩,⟨Z3805,(R Z7717 u24 24),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7749 u28 28),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z5287,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,Z6328,Z1956,Z1956⟩,⟨Z2729,(R Z7042 u24 24),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z318 71),Z4339,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5538 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6632,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z7227 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4628,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5748 u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2364 62),(R Z6785 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,(R Z7421 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z5004,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z6025 u68 68),Z1818,Z1818⟩,⟨(R u57 Z2516 57),(R (R Z6876 u52 52) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,(R Z7590 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7769,(R u65 Z66 65)⟩,⟨Z1070,Z5424,Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6420,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),Z7088,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4402,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z5575,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,(R Z6715 u68 68),Z2194,Z2194⟩,⟨Z3102,Z7261,Z3102,Z3102⟩⟩,⟨⟨Z625,(R Z4680 u117 117),Z625,Z625⟩,⟨(R u1 Z1678 1),Z5817,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2413 63),(R Z6810 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3430,Z7454,Z3430,Z3430⟩⟩,⟨⟨(R u32 (R u12 Z764 12) 32),Z5034,(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨Z1849,Z6104,Z1849,Z1849⟩,⟨Z2590,Z6916,Z2590,Z2590⟩,⟨Z3718,(R Z7634 u24 24),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4092,Z7800,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1106,Z5458,Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R (R Z6496 u24 24) u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7134 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4495,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5681,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u12 Z2262 12),(R Z6743 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7287,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,(R Z4928 u107 107),Z654,Z654⟩,⟨Z1739,Z5855,Z1739,Z1739⟩,⟨Z2469,(R (R (R Z6837 u24 24) u52 52) u68 68),Z2469,Z2469⟩,⟨Z3519,Z7483,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z5215,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z6192 u24 24),Z1888,Z1888⟩,⟨(R Z2634 u52 52),Z6965,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3775,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z269,(R Z4218 u107 107),(R Z7832 u52 52),Z269⟩,⟨(R u7 Z1145 7),Z5492,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,(R Z6553 u28 28),Z2069,Z2069⟩,⟨(R u57 Z2945 57),Z7171,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4548,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u62 Z1510 62),(R Z5720 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u61 61),(R Z6760 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3229 63),(R Z7356 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z689,Z4968,Z689,Z689⟩,⟨Z1761,(R Z5972 u68 68),Z1761,Z1761⟩,⟨Z2493,(R Z6856 u68 68),Z2493,Z2493⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩,⟨⟨(R u90 Z907 90),Z5256,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1927,Z6264,Z1927,Z1927⟩,⟨Z2660,(R Z6998 u28 28),Z2660,Z2660⟩,⟨Z3823,(R (R Z7728 u24 24) u52 52),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38389 ok38389)
