import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 7969885233938512265236) (lf 90117)) (node (lf 783720904639398026) (lf 1116978477548437532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 918844280247222330) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 1130496975293464602) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 125351036780551) (lf 7305703376888051138596) (lf 1155085)) (node (lf 12013838485) (lf 123151745237032) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 116555346772032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974951) (lf 1130534362850115672) (lf 974951) (lf 974951))) (node (node (lf 5704491029) (lf 7114063883) (lf 118760007991384) (lf 5704491029)) (node (lf 14161584323) (lf 954857684640153644) (lf 14161584323) (lf 14161584323)) (node (lf 1117015867454570696) (lf 963882476483821644) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293453) (lf 891806189405683720) (lf 3293453) (lf 3293453))) (node (node (lf 15033663632) (lf 123152416636939) (lf 15033663632) (lf 15033663632)) (node (lf 12101460469257547055112) (lf 1008906378532044854) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9445746397716005191888) (lf 9150612004428334268512) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522881) (lf 7969687071156861091852) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7231871356900223533078) (lf 1335431)) (node (lf 97318390292621) (lf 7896161312436369653788) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 963886874261880890) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1130500274633703462) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980775231620) (lf 94567060422700) (lf 7674638259462424887334) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 963880277192015912) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 1117015860944044096) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716307144792) (lf 792714901499052040) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84023517546408279781031942) (lf 1035937872303685643) (lf 972886383914582086) (lf 84023517546408279781031942)) (node (lf 117111478853827) (lf 94565114052652) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321741) (lf 9150621000632472748108) (lf 6510321741) (lf 6510321741)) (node (lf 3277083) (lf 108864402407432) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 900805692213231644) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 7896107283534492270646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604253569890156580) (lf 137998641561608) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244363) (lf 7305703363693911605260) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 972881983183716374) (lf 4630618117)) (node (lf 7449468971) (lf 85769021243420) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 1026943867054456890) (lf 15101206729) (lf 15101206729)) (node (lf 1712305) (lf 1130517867088445482) (lf 1712305) (lf 1712305))) (node (node (lf 1695879) (lf 109960223064122) (lf 7969885243834116915238) (lf 1695879)) (node (lf 33539064422427) (lf 1008922871206674472) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 954873078205808712) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 891795194289242120) (lf 2105565) (lf 2105565))) (node (node (lf 32437673631771) (lf 116554273030155) (lf 8781587036667273412678) (lf 32437673631771)) (node (lf 8412670172895966150788) (lf 918828889097732140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690001951) (lf 9150593983432754987092) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424553) (lf 999913472794427400) (lf 3424553) (lf 3424553))) (node (node (lf 30239321546787) (lf 8412490002516081475612) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388872717) (lf 8412670160794827784246) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400242012121219110) (lf 138004682096648) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 6124994653782087483412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 1035913683047514123) (lf 8191120065332397817882) (lf 1368199)) (node (lf 35737416572945) (lf 963864884028997672) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076869) (lf 1035937872303685696) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 138001864179780) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 109960491499584) (lf 891813893100847152) (lf 1204243)) (node (lf 12819284142) (lf 125351439925288) (lf 12819284142) (lf 12819284142)) (node (lf 6510288969) (lf 8412724213885960978504) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 882795691481792520) (lf 3252619) (lf 3252619))) (node (node (lf 10537361549) (lf 117654858416139) (lf 10537361549) (lf 10537361549)) (node (lf 7896134315035445444742) (lf 94565114265644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1585320401323098192) (lf 1026938369899003990) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195187) (lf 8191020978444014092300) (lf 3195187) (lf 3195187))) (node (node (lf 26940786663461) (lf 954848888547131420) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 1008906379203444790) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040039) (lf 1130500273425743892) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 7231916391796985692180) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 7969930269934786052116) (lf 286731)) (node (lf 1417261) (lf 900805693421453340) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1008916274136809530) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 1130511268944838682) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 9060565032) (lf 936849888569327652) (lf 81000834017446539126980612)) (node (lf 101167016476820) (lf 136347495383080) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232775721031) (lf 1026938369496236096) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 738667307118723080) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 136348770959424) (lf 936856486981271620) (lf 14295408787)) (node (lf 15235342531) (lf 1026915279751823404) (lf 15235342531) (lf 15235342531)) (node (lf 52232909840411) (lf 9150548943038434689100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 891809487940616200) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1035953265466703883) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 900819985864589366) (lf 13490512069) (lf 13490512069)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 828753600296828940) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3187075) (lf 6494019608349008805910) (lf 1597579)) (node (lf 130304007577741) (lf 8486457122796149047324) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 1035944469373550650) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407076245678) (lf 1130512369261789222) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647179) (lf 1116987274648551468) (lf 891813892429758502) (lf 647179)) (node (lf 101717107859607) (lf 1035937872303685672) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 126450951569472) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018041) (lf 891794094777597960) (lf 17249018041) (lf 17249018041))) (node (node (lf 963870385950048390) (lf 954875280517398604) (lf 7674737355146901635140) (lf 963870385950048390)) (node (lf 117111747322053) (lf 7896107278036934131756) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 8412679184486756958292) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 891820483057057800) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 1008892084880736284) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 8486403093894271664182) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15369789637) (lf 137999849668616) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 104465953816588) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 9060024331) (lf 7674737329858134196246) (lf 10000375941)) (node (lf 12819243183) (lf 1008892085552283676) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1035953265466703930) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 1130511270421233712) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 117653516009483) (lf 8191291208715307974694) (lf 1140957193)) (node (lf 1414163272302936090) (lf 1117009263874179112) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 66526963769431) (lf 954873079279550536) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640652382) (lf 738675003700232200) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 8781623070961850581072) (lf 85232590831888008332066826)) (node (lf 56630151028807) (lf 8265096202707324796972) (lf 56630151028807) (lf 56630151028807)) (node (lf 6376087583) (lf 9150621005030519259220) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 5682263784414951669772) (lf 3195179) (lf 3195179))) (node (node (lf 88858040197222780681601030) (lf 819740898383806492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939107644646129676) (lf 963870381855916086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15504007335) (lf 1130493675819008012) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 7305586274501646270484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 94560953106443) (lf 909831588668850202) (lf 40134926016521)) (node (lf 11879686289) (lf 1116987273641295912) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 963882476215304256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 138003206357080) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 117656804573248) (lf 891817191635730480) (lf 5570256915)) (node (lf 175926223011888) (lf 136347495776296) (lf 175926223011888) (lf 175926223011888)) (node (lf 119311441764553) (lf 8486529204579442917448) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 972867685371379720) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 123151745499147) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 9150593961442522431532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345490649) (lf 1026943867054456922) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506487) (lf 6272568601973985820684) (lf 3506487) (lf 3506487))) (node (node (lf 1333091880732508196) (lf 1026906483658801180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854109071898132676) (lf 1035927976967716918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1876169) (lf 1130488178931875862) (lf 1876169) (lf 1876169)) (node (lf 3424613) (lf 891813891221798932) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 7674539171474529533974) (lf 548899)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1117002666804314170) (lf 16040730831) (lf 16040730831)) (node (lf 1941677) (lf 1130525562596212762) (lf 1941677) (lf 1941677))) (node (node (lf 95118293049477) (lf 136347495235595) (lf 7674737337554715590692) (lf 95118293049477)) (node (lf 30239992635415) (lf 117653516058664) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 123151745499200) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 101164465094664) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 954873081225707592) (lf 972886383511928902) (lf 14295408773)) (node (lf 1613893) (lf 900814488306450476) (lf 1613893) (lf 1613893)) (node (lf 12765561280206010400794) (lf 112157300310092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162391) (lf 12752191496) (lf 3162391) (lf 3162391))) (node (node (lf 6644097059) (lf 126450951569419) (lf 6644097059) (lf 6644097059)) (node (lf 14564270277) (lf 100061598449718) (lf 14564270277) (lf 14564270277)) (node (lf 15369789635) (lf 137998105485324) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 828755799320117260) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7674638250666331865110) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 8265105201110486532124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448525) (lf 1026938369496236090) (lf 14027448525) (lf 14027448525)) (node (lf 1958097) (lf 1130525563401519142) (lf 1958097) (lf 1958097))) (node (node (lf 81605370723245044590002182) (lf 100064886784054) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 112156226453544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 7896125307828606435400) (lf 122609976533143) (lf 122609976533143)) (node (lf 893021) (lf 999880487445102600) (lf 893021) (lf 893021))) (node (node (lf 5972877333) (lf 1008918476045942860) (lf 7674755369545411149892) (lf 5972877333)) (node (lf 125908377247941) (lf 8486403088396713525292) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 1008922871206723668) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 999906875724562440) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 6715389547731715719196) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 918834385582129206) (lf 113263322349706) (lf 113263322349706)) (node (lf 15369543845) (lf 16845881352) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 909831587729326092) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 85765799510027) (lf 8191291199919214952470) (lf 13221666949)) (node (lf 16040452267) (lf 1035913683316555804) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1117019159478976570) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 972874284387729456) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 123154631229498) (lf 7969786166841337839658) (lf 5435957257)) (node (lf 4094124061) (lf 125351037190184) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 8412679177889687191624) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 882790193923571720) (lf 2105593) (lf 2105593))) (node (node (lf 85772310036618) (lf 1117009263874179083) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217821735768226848774) (lf 9150539918246993887276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123160269340878) (lf 1035945568885227606) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 6493920523659648335884) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120685952352403462) (lf 7896026204447548293148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 963870382929657910) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1130500272888872972) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 7305649324896429572116) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 112159246352424) (lf 7231871364596804927524) (lf 106507)) (node (lf 11289668611578869858322) (lf 100061598367784) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510330785941) (lf 1035940071326974016) (lf 121510330785941) (lf 121510330785941)) (node (lf 991349) (lf 1130517868967493702) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 123151745286155) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 5570601027) (lf 7822239236948668891180) (lf 5570601027) (lf 5570601027)) (node (lf 136903762043081) (lf 1117002666804592712) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178761) (lf 104464745021448) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 7114276875) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 9150620983040286703660) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248821471) (lf 1035953265466703962) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 7674521151578461880332) (lf 3440955) (lf 3440955))) (node (node (lf 1400875) (lf 918820090991345692) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 116553870213178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030211084331) (lf 138001058545686) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359079) (lf 972881983049498644) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7305649325995941199894) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 8265060165114212745244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972615) (lf 1026932871938015290) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 900814488306286603) (lf 828755801064947750) (lf 6346382602072256233604)) (node (lf 1396180759362289686) (lf 7114063912) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 119311441748167) (lf 136347495645248) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 936825693675814920) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 109960223211592) (lf 891820491110137924) (lf 5838659603)) (node (lf 55531042086981) (lf 94564040310828) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869909) (lf 9150593979034708475980) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 118759604551688) (lf 3424537) (lf 3424537))) (node (node (lf 12013838499) (lf 136348770959466) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 100062672191542) (lf 50032947060803) (lf 50032947060803)) (node (lf 1035953273856082082) (lf 16845881461) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 7969759128750899150860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 936849887629803542) (lf 2483101701)) (node (lf 3288719403) (lf 9150548916650155622428) (lf 3288719403) (lf 3288719403)) (node (lf 14027432137) (lf 125351037190202) (lf 14027432137) (lf 14027432137)) (node (lf 1941681) (lf 138001461362730) (lf 1941681) (lf 1941681))) (node (node (lf 1695889) (lf 963870384875814966) (lf 7674728331454972461094) (lf 1695889)) (node (lf 9076653869361651826838) (lf 112157300195368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 8486421118188385828936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 792716001010696200) (lf 2105595) (lf 2105595))) (node (node (lf 153937533648916) (lf 112157300195339) (lf 7674755370644922777670) (lf 153937533648916)) (node (lf 8412670172896167502018) (lf 918828888023990316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826911) (lf 1117009263874228308) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 999907975236206600) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 7527046286976412385308) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162635) (lf 9150503894947532996662) (lf 59928820162635) (lf 59928820162635)) (node (lf 56631493189671) (lf 138002265882632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 7674737324360576057356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 963856087935844363) (lf 828755800259641370) (lf 188423)) (node (lf 1450033) (lf 94561892663336) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 963880277192015936) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103079349665842) (lf 138002266783818) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 136347495383051) (lf 7305793452179133595690) (lf 14026940557)) (node (lf 12819284142) (lf 1035951066443415592) (lf 12819284142) (lf 12819284142)) (node (lf 66526426865737) (lf 1026930672914874440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 747687700647411720) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606860) (lf 1026938371845161046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127007486189767) (lf 9150548925446248644652) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690018385) (lf 8486511197877514797142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7305577262904345001996) (lf 3522861) (lf 3522861))) (node (node (lf 819750800901554310) (lf 9150404801462079504412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 1035927976699183158) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870067985174806694) (lf 1130517865075179532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 117656804573224) (lf 855777398694952996) (lf 1155211)) (node (lf 12282388643) (lf 4295442472) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 116554273030208) (lf 119311307415701) (lf 119311307415701)) (node (lf 991351) (lf 1130525565817438282) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 125353654517824) (lf 107764891713604) (lf 12013756563)) (node (lf 5570650179) (lf 9150404810258172526636) (lf 5570650179) (lf 5570650179)) (node (lf 136904298930377) (lf 8412670172889455689804) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 972868784883023880) (lf 3178765) (lf 3178765))) (node (node (lf 15100780689) (lf 136348770959450) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852101) (lf 918834384642457654) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441489) (lf 1117019159478976602) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375425) (lf 855768600991186956) (lf 3375425) (lf 3375425))) (node (node (lf 90067113590792198824411146) (lf 1008892084880932892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 125351036977210) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164705535279146) (lf 1130525562327777302) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539303) (lf 7969876226739257507860) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 8191246162823429537812) (lf 286725)) (node (lf 95669055742090) (lf 7527172387765978988572) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 954873077803057210) (lf 7449731147) (lf 7449731147)) (node (lf 7315742797) (lf 1130500273828397082) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 125353386082344) (lf 7453277329477995986980) (lf 42334217805837)) (node (lf 12416491669) (lf 125351036928040) (lf 12416491669) (lf 12416491669)) (node (lf 990909030104334484) (lf 1117009263874179136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974935) (lf 1130534363252768862) (lf 974935) (lf 974935))) (node (node (lf 5704425477) (lf 9329000512) (lf 122058542874718) (lf 5704425477)) (node (lf 15235326147) (lf 963864884029112364) (lf 15235326147) (lf 15235326147)) (node (lf 1117015867454554312) (lf 8265105227498765598796) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 101166881308680) (lf 3326221) (lf 3326221))) (node (node (lf 1835152) (lf 123154631311456) (lf 1835152) (lf 1835152)) (node (lf 12101460473106039078920) (lf 1026920777309962294) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859683) (lf 1035951066711900256) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 855774098549407756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3473785) (lf 7305658333195195957270) (lf 1597575)) (node (lf 95119232770189) (lf 954848888949997596) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 116554273030202) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 138001058676774) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 94564040146955) (lf 7969786164642314584102) (lf 253969)) (node (lf 105015777091751) (lf 109957203165224) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1035953265466703936) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130777) (lf 101165002031112) (lf 16712130777) (lf 16712130777))) (node (node (lf 118209782145171) (lf 1117002667811340360) (lf 972891881472720976) (lf 118209782145171)) (node (lf 117111747289283) (lf 1116987273641459756) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321693) (lf 1117004865827848268) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 114361960628232) (lf 3326235) (lf 3326235))) (node (node (lf 12013887651) (lf 918820090991149084) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 900819987072614454) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 107598678076771388835266596) (lf 137998775795720) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 7453277316283856453644) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7305793441184017317910) (lf 2483200005)) (node (lf 7449468967) (lf 1116978477548650524) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 1035951066443415610) (lf 15101206673) (lf 15101206673)) (node (lf 17248690353) (lf 1130525563669954602) (lf 17248690353) (lf 17248690353))) (node (node (lf 1695919) (lf 109960491499578) (lf 8191246172719034187814) (lf 1695919)) (node (lf 32439015923739) (lf 1026937269984591912) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 8265096218100487585864) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 936831191234035720) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 116557561413716) (lf 8191327255104513048646) (lf 50029725442067)) (node (lf 8412670172896167501956) (lf 9150503889449974857772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6510338079) (lf 8486529211176512684116) (lf 6510338079) (lf 6510338079)) (node (lf 3457321) (lf 1071971067906097160) (lf 3457321) (lf 3457321))) (node (node (lf 30239724216359) (lf 774704904928591900) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 8486457137089800208438) (lf 51132458639373) (lf 51132458639373)) (node (lf 13208400238163494748198) (lf 666609718516678668) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 828744804740546580) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 85769020735499) (lf 8781415875692177211418) (lf 1630343)) (node (lf 11215841098488869093392) (lf 94564040146984) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 109958276907072) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 138001998397510) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 112159246352448) (lf 972878686393663536) (lf 1543675923)) (node (lf 175926223011888) (lf 1117018059967332392) (lf 175926223011888) (lf 175926223011888)) (node (lf 8120967257) (lf 8486511190180933402696) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 891802890870751240) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 117657073172566) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 1116987273641672748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212121) (lf 9150611998930776129622) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 22542605918217) (lf 963856087936090140) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 9150593966940080570422) (lf 130306155323533) (lf 130306155323533)) (node (lf 1892553) (lf 138001058529300) (lf 1892553) (lf 1892553)) (node (lf 3514795) (lf 7305703368091958116372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 8191291198819703324692) (lf 548875)) (node (lf 26941055131685) (lf 8265042150715703230492) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1026930672914726970) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 1130512368456482842) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 7113867275) (lf 972881984123240484) (lf 95118293082253)) (node (lf 11946721428) (lf 109955995140136) (lf 11946721428) (lf 11946721428)) (node (lf 52232775720983) (lf 1035945568885194816) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 747674506507681800) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 918844284206678088) (lf 972885284000301124) (lf 10537312389)) (node (lf 14161633475) (lf 1035922479140782124) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287955625001034) (lf 1008918473160212556) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260687) (lf 909823886718533640) (lf 3260687) (lf 3260687))) (node (node (lf 6644080675) (lf 125351439925259) (lf 6644080675) (lf 6644080675)) (node (lf 119311039013063) (lf 918834384642506806) (lf 119311039013063) (lf 119311039013063)) (node (lf 6913024067) (lf 1117018059967381604) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 7305658327697637818380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3219847) (lf 828759098526138390) (lf 1335443)) (node (lf 130303739076749) (lf 954848890023739420) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 116555346772026) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1958125) (lf 1130514568285077542) (lf 1958125) (lf 1958125))) (node (node (lf 385055) (lf 1116987273641295883) (lf 909828290939273254) (lf 385055)) (node (lf 105015642841239) (lf 109958276907048) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 1117019159478976576) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956054201) (lf 909808493555515400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117659959222406) (lf 963882479503720524) (lf 7969885260326791331908) (lf 117659959222406)) (node (lf 125907840344261) (lf 900814489514475564) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305045) (lf 8486466160781729382484) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 909834881834975240) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 1035913683047612444) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 900819988146356278) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 125909316706469) (lf 138000118136840) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490125) (lf 909828289194442764) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 117656804573195) (lf 7969885235038023893014) (lf 11074117765)) (node (lf 16040468655) (lf 9150593952646429409308) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 125351439925306) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 1130512369932877872) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 6040272907) (lf 8191327237512327004198) (lf 3288473613)) (node (lf 11584825526706189451290) (lf 1035945568885194792) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510288983) (lf 9150539933640156676168) (lf 6510288983) (lf 6510288983)) (node (lf 25636552814) (lf 747682203089190920) (lf 25636552814) (lf 25636552814))) (node (node (lf 85232590957989897477251082) (lf 1035944469373550603) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687899719) (lf 8412670155297269645356) (lf 56630687899719) (lf 56630687899719)) (node (lf 105784551419033653416149022) (lf 1117009263874359380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 6051198665889813790732) (lf 3244331) (lf 3244331))) (node (node (lf 88859811084653856798556166) (lf 7379517370382741323804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 8265105215404137693238) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 1130494775330652172) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 7674521155976508391444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899282953) (lf 94567328481320) (lf 7674728324857902694426) (lf 4899282953)) (node (lf 97318457409680) (lf 100059853537320) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400518164) (lf 112156226453568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 138003609010270) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 117653516058635) (lf 972881984928546864) (lf 10134659219)) (node (lf 1597507) (lf 819749694074175532) (lf 1597507) (lf 1597507)) (node (lf 136903762043093) (lf 1026930673317609544) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 999889283538255880) (lf 3514795) (lf 3514795))) (node (node (lf 14832345237) (lf 123154631229530) (lf 14832345237) (lf 14832345237)) (node (lf 1646665) (lf 8486529189186280128556) (lf 1646665) (lf 1646665)) (node (lf 15101321433) (lf 1035951066443415642) (lf 15101321433) (lf 15101321433)) (node (lf 3522871) (lf 6493929530858903093260) (lf 3522871) (lf 3522871))) (node (node (lf 1333088032240467976) (lf 85769020981276) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8117504253868195217548) (lf 1116992771199942710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16711983305) (lf 1130494776001740822) (lf 16711983305) (lf 16711983305)) (node (lf 3457381) (lf 936849887495585812) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 6125057705276382412822) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 7822338307344378200092) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 954875276826345530) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 1130534358689366042) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 136348770959400) (lf 7969885242734605287460) (lf 112710479093893)) (node (lf 65424633159703) (lf 6040322088) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 125351037190208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 882782497342062600) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 954873077803057163) (lf 1071965575314260038) (lf 954848892909928580)) (node (lf 46734412161093) (lf 918828887084367916) (lf 46734412161093) (lf 46734412161093)) (node (lf 12765570287405265141786) (lf 1117004865827717196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 107764488110088) (lf 3211543) (lf 3211543))) (node (node (lf 3422904355) (lf 1117019160485757030) (lf 3422904355) (lf 3422904355)) (node (lf 14564335817) (lf 1008906378532094006) (lf 14564335817) (lf 14564335817)) (node (lf 15369789603) (lf 137998776573974) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 855777397084340236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3441021) (lf 7969786155846221561878) (lf 1089541)) (node (lf 1062944631225090188) (lf 8412679153700431380508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 1035945568885194810) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958065) (lf 1130534359494672422) (lf 1958065) (lf 1958065))) (node (node (lf 1187979) (lf 900819990092513334) (lf 1071957877524906022) (lf 1187979)) (node (lf 9076653869361651925158) (lf 1008918473160097832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 918844281186779208) (lf 135804653068439) (lf 135804653068439)) (node (lf 892989) (lf 1071938082556772360) (lf 892989) (lf 892989))) (node (node (lf 5972877321) (lf 1026932874287022156) (lf 7969930296323065118788) (lf 5972877321)) (node (lf 117111747289221) (lf 900814490588217388) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 1026937269984641108) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 1071964470836232200) (lf 3211559) (lf 3211559))) (node (node (lf 15369281699) (lf 774704901707366428) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 130307497435301) (lf 138001863180296) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342673) (lf 972881982512627724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 85766202163211) (lf 8781587010278994346006) (lf 13221798021)) (node (lf 12819226791) (lf 9150620974244193681436) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 136347495776314) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 1130525564072607792) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 126450682773515) (lf 972878685991010346) (lf 5436219409)) (node (lf 4362575917) (lf 126450683035688) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 8486466154184659615816) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 891797393312530440) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403070090) (lf 117656804606038) (lf 10403070090) (lf 10403070090)) (node (lf 98531217821735768159698950) (lf 8265105209906579554348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967029966) (lf 117654858448982) (lf 14967029966) (lf 14967029966)) (node (lf 3391789) (lf 828743704692031500) (lf 3391789) (lf 3391789))) (node (node (lf 100617059360931) (lf 819740900128636956) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793849541) (lf 9150548930943806783542) (lf 121509793849541) (lf 121509793849541)) (node (lf 127008828350631) (lf 138001461116940) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539291) (lf 7674584206371291693076) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 112155286634507) (lf 7305658340891777351716) (lf 221195)) (node (lf 1499315) (lf 1035927976698888232) (lf 1499315) (lf 1499315)) (node (lf 117112149942421) (lf 112157300195392) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 1130525565549002822) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 125351036977159) (lf 7969885249331675054128) (lf 10403111059)) (node (lf 5033746499) (lf 819749696221659180) (lf 5033746499) (lf 5033746499)) (node (lf 123709622493385) (lf 7896161338824648720460) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 882796790993436680) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 9329000538) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1116987273641803820) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 125351439925338) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506491) (lf 6125012663782550487052) (lf 3506491) (lf 3506491))) (node (node (lf 58827831877675) (lf 954848888547180572) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 117653516058682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076604459) (lf 138001461198870) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7305793440084505690132) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7969732112650693017622) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 8412634117704157593628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 1035940071326974010) (lf 16040714439) (lf 16040714439)) (node (lf 7449960551) (lf 1130514568150859812) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 900814492802809900) (lf 828759099599880230) (lf 7526974222789667537028)) (node (lf 11437512780695877238806) (lf 136347495432232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 1026943867054456896) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264583256) (lf 675621309442588680) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3691241495) (lf 1008916276754251848) (lf 936856487383924804) (lf 3691241495)) (node (lf 97926090784102505085681668) (lf 1008900880973955116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241869901) (lf 8486529206778466173004) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 122058139484168) (lf 3490073) (lf 3490073))) (node (node (lf 15235063971) (lf 774704900767809564) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1116992771199598646) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876069) (lf 138002266234954) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 8191120057635816423436) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 972878684648833046) (lf 4630585349)) (node (lf 3288719399) (lf 1008892084881145884) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 126450683035706) (lf 15101206733) (lf 15101206733)) (node (lf 15906513073) (lf 1130511270018580522) (lf 15906513073) (lf 15906513073))) (node (node (lf 1433739) (lf 1008906378532012043) (lf 7969876236634862157862) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 918844282260521032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056429) (lf 101165136265224) (lf 2056429) (lf 2056429))) (node (node (lf 153937533648904) (lf 112159515033676) (lf 7969903275824812474438) (lf 153937533648904)) (node (lf 7822338331541218279556) (lf 8265060173910305767468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690034775) (lf 8412724220483030745172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 1071965570347876360) (lf 3326247) (lf 3326247))) (node (node (lf 15369281669) (lf 7822194192156302082076) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 7896161326730020814902) (lf 44535388921869) (lf 44535388921869)) (node (lf 65428391780423) (lf 138002668584968) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 7969885229540465754124) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 85767946993675) (lf 7231889373497756303386) (lf 319495)) (node (lf 35737416622121) (lf 94562295316520) (lf 35737416622121) (lf 35737416622121)) (node (lf 963886882651390098) (lf 109957203165248) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056439) (lf 138002669437008) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 136348770959418) (lf 7674737340853250474026) (lf 1450129)) (node (lf 1564854) (lf 123152416636968) (lf 1564854) (lf 1564854)) (node (lf 5973385289) (lf 1035937872303833160) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 765702099425329160) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 1035945571099918422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 1008900880974168108) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738600517712) (lf 1008923971389489238) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801))) (node (node (lf 1035923583015338118) (lf 85766202408988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1116992771199811638) (lf 121510062301381) (lf 121510062301381)) (node (lf 1892581) (lf 1130525561656688652) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 7674593213570546450452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1269899) (lf 9060433960) (lf 7969759141945038684196) (lf 1269899)) (node (lf 12282388627) (lf 109955995090984) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1008922871206674496) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 126452897726528) (lf 108864403341382) (lf 14161240211)) (node (lf 6644392003) (lf 94562295431212) (lf 6644392003) (lf 6644392003)) (node (lf 1008925627905638600) (lf 8486457149184428113996) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195149) (lf 999890383049900040) (lf 3195149) (lf 3195149))) (node (node (lf 1278096) (lf 1026943867054456843) (lf 1278096) (lf 1278096)) (node (lf 44535120437257) (lf 954863182198292534) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101272273) (lf 136347495776346) (lf 15101272273) (lf 15101272273)) (node (lf 3408193) (lf 7231817308207136849932) (lf 3408193) (lf 3408193))) (node (node (lf 90068884478223274941366282) (lf 1026906483658850332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 126450682822714) (lf 6376005711) (lf 6376005711)) (node (lf 13355929156955920744490) (lf 1130534358420930582) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359083) (lf 8781532965983954173972) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 8781541973183208931348) (lf 548869)) (node (lf 94569476931722) (lf 7822320292945868685340) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 963880277192015930) (lf 6375989319) (lf 6375989319)) (node (lf 7315742765) (lf 138001058578458) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 126452897726504) (lf 7969786163542802956324) (lf 80999653353768227677749252)) (node (lf 12349489316) (lf 126450682773544) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573102740) (lf 117653784674368) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974903) (lf 666609712007053320) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 136348502523968) (lf 130854635896942) (lf 10537312403)) (node (lf 13624729795) (lf 94564040261676) (lf 13624729795) (lf 13624729795)) (node (lf 52233044189211) (lf 8412679180088710447180) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162383) (lf 104465416192008) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 1117015861950873696) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 100062672142390) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7969732107153134878732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7674593214670058078230) (lf 1204363)) (node (lf 130303739125901) (lf 8265096193911231774748) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502292552) (lf 1008922871206674490) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911055) (lf 138001461329958) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 1035922479140667403) (lf 104465954029606) (lf 647185)) (node (lf 105015777091735) (lf 1008916274136809512) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 125351439925312) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130745) (lf 104463536914440) (lf 16712130745) (lf 16712130745))) (node (node (lf 100065692762246) (lf 1117002668079775816) (lf 999913479236993104) (lf 100065692762246)) (node (lf 125907840311491) (lf 7527172396562072010796) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241820749) (lf 963886874530332756) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 118760007204872) (lf 3375389) (lf 3375389))) (node (node (lf 15235113123) (lf 954848888546983964) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8265042165009354391606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13134604257418382180388) (lf 137999044263944) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342667) (lf 7674638245168773726220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7674728322658879438870) (lf 4630683653)) (node (lf 11879702699) (lf 8412724189696705167388) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 123152416636986) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153052362329948336) (lf 1130534359763107882) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 927837190414745734) (lf 116553870163979) (lf 8191264187117543702566) (lf 927837190414745734)) (node (lf 1414163272303001642) (lf 1035944469373550632) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 5973401685) (lf 8412670170690432434248) (lf 5973401685) (lf 5973401685)) (node (lf 140754267504860) (lf 972859988789870600) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50031738724379) (lf 1026937272333533268) (lf 8191327257303536304202) (lf 50031738724379)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 1026937270387376212) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 999917870841004040) (lf 3522857) (lf 3522857))) (node (node (lf 56628540153895) (lf 9150359765465805717532) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947140) (lf 954863183674900534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911075) (lf 1130484879725854732) (lf 16040911075) (lf 16040911075)) (node (lf 3424599) (lf 855766402504769556) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899020805) (lf 1116978477548142603) (lf 909828290133966874) (lf 4899020805)) (node (lf 11215908654132681342992) (lf 1035922479140667432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632900) (lf 1117002666804314176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 138002266832970) (lf 2056403) (lf 2056403))) (node (node (lf 3422724115) (lf 116557292929088) (lf 1071957878195994672) (lf 3422724115)) (node (lf 21475369020) (lf 126450951569448) (lf 21475369020) (lf 21475369020)) (node (lf 8120901705) (lf 1008916274808094792) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 909817289648668680) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 1117010364392734806) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 8412724198492798189612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212113) (lf 1035945569153761366) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 5682272791614206427148) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663433) (lf 85767947239452) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 1026920777712959542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711999689) (lf 138001461182484) (lf 16711999689) (lf 16711999689)) (node (lf 3375461) (lf 7674638249566820237332) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 8781587009179482718228) (lf 286739)) (node (lf 33538393350187) (lf 8486403079600620503068) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 1035937872303685690) (lf 14027448519) (lf 14027448519)) (node (lf 1941733) (lf 1130514567479771162) (lf 1941733) (lf 1941733))) (node (node (lf 112710479126669) (lf 9329000488) (lf 7305793448880598712356) (lf 112710479126669)) (node (lf 12349374612) (lf 112155286831144) (lf 12349374612) (lf 12349374612)) (node (lf 48934106488855) (lf 117654858416192) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 765688905285599240) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 918844280247222283) (lf 1071964475802632260) (lf 117108525670533)) (node (lf 15235375299) (lf 94565114003500) (lf 15235375299) (lf 15235375299)) (node (lf 12765570287955625000986) (lf 1026932871938129996) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293455) (lf 936845484885409800) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 1117018060974129252) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 954863182198341686) (lf 14027399367) (lf 14027399367)) (node (lf 6913024035) (lf 1117019159479009382) (lf 6913024035) (lf 6913024035)) (node (lf 3211591) (lf 7453232280287582666764) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3375485) (lf 855780696290361366) (lf 1597587)) (node (lf 792728653582860428) (lf 9150539909450900865052) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502259728) (lf 1117009263874179130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040960177) (lf 1130517866820010022) (lf 16040960177) (lf 16040960177))) (node (node (lf 647199) (lf 1116987274916986924) (lf 936849888703545382) (lf 647199)) (node (lf 105015642742935) (lf 1117002666804314152) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 136347495776320) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 936830091722391560) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870385950048390) (lf 112156226453515) (lf 8191246189211708604484) (lf 963870385950048390)) (node (lf 125908377215173) (lf 8265042159511796252716) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305037) (lf 963886875604074580) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 936856480001851400) (lf 3522845) (lf 3522845))) (node (node (lf 10773348921001831055364) (lf 85769020833820) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113263389532298) (lf 9150485880549023481910) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676933) (lf 138000520839176) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 972878683977744396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 85764591550475) (lf 8191246163922941165590) (lf 13221601413)) (node (lf 11745452199) (lf 1026906484061798428) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1117018059967332410) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 1130514568956166192) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 9328869434) (lf 828759099868315690) (lf 5435957261)) (node (lf 4362575931) (lf 1117010363385823272) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882121) (lf 963880277460566088) (lf 66526426882121) (lf 66526426882121)) (node (lf 25636552798) (lf 765696601867108360) (lf 25636552798) (lf 25636552798))) (node (node (lf 85232590957989897410068490) (lf 116555346771979) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 8486457131592242069548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15034212566) (lf 1008923970718351446) (lf 15034212566) (lf 15034212566)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120682653817520134) (lf 7527091322972686172188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 8412679167994082541622) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911015) (lf 1130496974353940492) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 7231817312605183361044) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605864921497911300) (lf 4295294987) (lf 7969903251635556663322) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 900819985864507432) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1008918473160097856) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 138004682752110) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 6040322059) (lf 7305793455477668479024) (lf 10403094675)) (node (lf 4765294659) (lf 819749694476828716) (lf 4765294659) (lf 4765294659)) (node (lf 123709622509769) (lf 9150611991234194735176) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 792724797103849480) (lf 3547567) (lf 3547567))) (node (node (lf 14832345229) (lf 125351037190155) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453701) (lf 1026915280154820652) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345490641) (lf 123152416637018) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 828744804203675660) (lf 3359035) (lf 3359035))) (node (node (lf 1333091880732508168) (lf 1116978477548388380) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707800064226900869260) (lf 109955995140154) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040009) (lf 1130496975025029142) (lf 2040009) (lf 2040009)) (node (lf 3506533) (lf 972878684514615316) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 6272631657866327261206) (lf 1106053)) (node (lf 26941055082509) (lf 7896125283639350624284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 112156226453562) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 1130500274499485732) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 94562295316491) (lf 7969930278730879074340) (lf 112711552835717)) (node (lf 1396146124410372118) (lf 125351036977192) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 103367511432038939215151126) (lf 126450683035712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 891789696731021320) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 954873081494143048) (lf 936859785516154954) (lf 1237015)) (node (lf 55530505183301) (lf 954857684640202796) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810525) (lf 8412724216084984234060) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 108863999754248) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1117019159478976523) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 1026920777310011446) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15504007363) (lf 137999045009434) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 7305676342096147333132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3473789) (lf 104465953898518) (lf 872488965)) (node (lf 1062946280693858444) (lf 8486466129995403804700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206735) (lf 1117010363385823290) (lf 15101206735) (lf 15101206735)) (node (lf 16040730801) (lf 1130500274902138922) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187975) (lf 918834388602028086) (lf 882809991709884454) (lf 1187975)) (node (lf 9076653869361651925142) (lf 1026932871938015272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8265060189303468556360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 761917) (lf 738672804676943880) (lf 761917) (lf 761917))) (node (node (lf 5972860937) (lf 1026932871938015243) (lf 8191291225207982391364) (lf 5972860937)) (node (lf 125907840311429) (lf 9150485875051465343020) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 1035944469373599828) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 936857579513495560) (lf 3227943) (lf 3227943))) (node (node (lf 11611185285) (lf 774704902110019612) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 8412634131997808754742) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062975421309026468) (lf 138001997414408) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342675) (lf 7305793435686459179020) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 900805696441352220) (lf 828753601236353050) (lf 1105927)) (node (lf 16040452263) (lf 1116978477548781596) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 918844280247222336) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 1130534360165761072) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 7114014731) (lf 1071957877793341482) (lf 1187981)) (node (lf 4362575901) (lf 7114276904) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769429) (lf 9150548940839411433544) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105569) (lf 909811792090447880) (lf 2105569) (lf 2105569))) (node (node (lf 1286173) (lf 1008923973335646294) (lf 1286173) (lf 1286173)) (node (lf 118210990497987) (lf 8412679162496524402732) (lf 118210990497987) (lf 118210990497987)) (node (lf 1843297) (lf 1117010363385856086) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 855765302456254476) (lf 3440941) (lf 3440941))) (node (node (lf 127005875298467) (lf 8264961085922410414108) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 1008906378532306998) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143297191) (lf 1130512367516958732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211615) (lf 828753600833699860) (lf 3211615) (lf 3211615)))) (node (node (node (lf 352267) (lf 116557292929064) (lf 7674593222366639472676) (lf 352267)) (node (lf 1466531) (lf 100062672109608) (lf 1466531) (lf 1466531)) (node (lf 121510599237829) (lf 1117004865827602496) (lf 121510599237829) (lf 121510599237829)) (node (lf 958549) (lf 1130534361642156102) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 125353386082368) (lf 7969930285327948841008) (lf 12013723795)) (node (lf 5570617411) (lf 8412535047308448284716) (lf 5570617411) (lf 5570617411)) (node (lf 136904298930389) (lf 954875277229064268) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 891803990382395400) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 136348502523994) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 100059853570102) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305049) (lf 1117018059967332442) (lf 15101305049) (lf 15101305049)) (node (lf 3522875) (lf 6272586616372495335436) (lf 3522875) (lf 3522875))) (node (node (lf 58827831894059) (lf 963856087936139292) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 6040322106) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535475786) (lf 1130514567211335702) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424615) (lf 7453367392674450538516) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 6494001593950499291158) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 918820093004709916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 112157300195386) (lf 16040845519) (lf 16040845519)) (node (lf 7449960527) (lf 1130534359360454692) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 918828891312324652) (lf 855780697364103206) (lf 7527046280383705464964)) (node (lf 1396180759362191382) (lf 918844280247222312) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610110881991) (lf 1035951066443415616) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161204) (lf 738671705165299720) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5838725143) (lf 1026930675263766600) (lf 972885284402954308) (lf 5838725143)) (node (lf 97926681079912863791333380) (lf 1026915279751872556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869853) (lf 1026932872340865100) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 130854232637448) (lf 3522841) (lf 3522841))) (node (node (lf 11476983971) (lf 85765799608348) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 7527172402059630149686) (lf 58829979639883) (lf 58829979639883)) (node (lf 13134604257418382426180) (lf 138004682154094) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162443) (lf 855780695619272716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 891817189890899990) (lf 1409392645)) (node (lf 7449485359) (lf 1026906483659063324) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 7114276922) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105553) (lf 1130512369530224682) (lf 2105553) (lf 2105553))) (node (node (lf 1695883) (lf 1035927976698888203) (lf 7453376409769309945894) (lf 1695883)) (node (lf 16711622839) (lf 963886874261880872) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 9150503904843137646664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056413) (lf 104463671148552) (lf 2056413) (lf 2056413))) (node (node (lf 153937533632520) (lf 1117004866834595916) (lf 7969930297422576746566) (lf 153937533632520)) (node (lf 8412634141899923931268) (lf 8412634126500250615852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338139) (lf 8486511196778003169364) (lf 6510338139) (lf 6510338139)) (node (lf 3375401) (lf 936859778536783880) (lf 3375401) (lf 3375401))) (node (node (lf 1026915284114751620) (lf 774704903854850076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 954863182601158710) (lf 51132458688581) (lf 51132458688581)) (node (lf 61029808136231) (lf 138003205521416) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 8191327223218675843084) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 1008892084880637963) (lf 7674611231267590848538) (lf 581639)) (node (lf 35737416605737) (lf 900814488306286632) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1008916274136809536) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 138003608961118) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 109960223064128) (lf 104465954111536) (lf 1712273)) (node (lf 1564846) (lf 1117015860944044072) (lf 1564846) (lf 1564846)) (node (lf 8120901717) (lf 109958277054536) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 792723697592205320) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038557708) (lf 1035945568885194763) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 127008023044291) (lf 1026915279752085548) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401457348696) (lf 9150593984532266614870) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 7674512144379207122956) (lf 3211569) (lf 3211569))) (node (node (lf 1035927981061849222) (lf 900805692213379100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 8412724203990356328502) (lf 130306155323589) (lf 130306155323589)) (node (lf 16711999717) (lf 1130488178797658132) (lf 16711999717) (lf 16711999717)) (node (lf 3408225) (lf 8191102047635353419796) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1400971) (lf 6040125451) (lf 828759099465662500) (lf 1400971)) (node (lf 12416606373) (lf 116553870164008) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573217476) (lf 1026937269984591936) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147479) (lf 1130525566220091472) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 126450682822667) (lf 111063426596938) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 900814488306401324) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454570708) (lf 954875278302806092) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 792726996127137800) (lf 3244301) (lf 3244301))) (node (node (lf 15033663632) (lf 1035951068658057312) (lf 15033663632) (lf 15033663632)) (node (lf 48933166948361) (lf 963870381587251254) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248821465) (lf 8486529217773582450784) (lf 17248821465) (lf 17248821465)) (node (lf 3440961) (lf 7305604284502109274124) (lf 3440961) (lf 3440961))) (node (node (lf 90068884532267569981440010) (lf 1035913683047809052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 7114063930) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164155175485482) (lf 1130493676758532122) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 7453376399873705295892) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 7674755343157132083220) (lf 155659)) (node (lf 95668988559498) (lf 7896107269240841109532) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 109957203165242) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 138001461231642) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 126450682626059) (lf 104465954013220) (lf 81000833945388945089052676)) (node (lf 12349489300) (lf 7114014760) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 1008923970718318656) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 693631310173929480) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 136347495432203) (lf 891820490707484740) (lf 117108525670547)) (node (lf 14161600707) (lf 1008900880973905964) (lf 14161600707) (lf 14161600707)) (node (lf 51133398278171) (lf 963882477557563468) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211535) (lf 882802288551657480) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1117015860944044043) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 1116992771199549494) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181475939) (lf 1117015860944126048) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 6272640659568023879692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7969741119849947774998) (lf 1335435)) (node (lf 97318390243469) (lf 8412670146501176623132) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1026937269984591930) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 1130511269750145062) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 94567328989228) (lf 882806693175001126) (lf 253963)) (node (lf 135802505339063) (lf 1026930672914726952) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 1117018059967332416) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018073) (lf 882786895388639240) (lf 17249018073) (lf 17249018073))) (node (node (lf 117657878806662) (lf 954875280248963148) (lf 7453376426261984362564) (lf 117657878806662)) (node (lf 125908377182403) (lf 7822320301741961707564) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820701) (lf 8265105231896812109908) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 122058542137352) (lf 3391773) (lf 3391773))) (node (node (lf 8338730055520019054755) (lf 85767947091996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 8412616117599299239990) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676963) (lf 137999715434504) (lf 15906676963) (lf 15906676963)) (node (lf 3375437) (lf 7969786150348663422988) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 7969876227838769135638) (lf 4630814725)) (node (lf 11879702695) (lf 8486511165991677591580) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1117015860944044090) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 138001461411888) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 117656804573242) (lf 7969930279830390702118) (lf 1187857)) (node (lf 1414163272303001626) (lf 116555346772008) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332287348809) (lf 8486457146985404858440) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986864223) (lf 999881586956746760) (lf 7986864223) (lf 7986864223))) (node (node (lf 50031738740763) (lf 1026937269984591883) (lf 8781623067663315697738) (lf 50031738740763)) (node (lf 56629748359235) (lf 954857685043019820) (lf 56629748359235) (lf 56629748359235)) (node (lf 6376087631) (lf 9150611997831264501844) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 5534689831825006821388) (lf 3162411) (lf 3162411))) (node (node (lf 56628540137507) (lf 819740897981153308) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939109294114947084) (lf 9150539923744552026166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15504007367) (lf 1130488178260787212) (lf 15504007367) (lf 15504007367)) (node (lf 3490135) (lf 7231799298206673846292) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899086345) (lf 94560953106439) (lf 936849887898239002) (lf 4899086345)) (node (lf 11879702701) (lf 94565113888808) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 954875276826345536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056371) (lf 138002669486160) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 116553870213131) (lf 882809992380973104) (lf 1812127763)) (node (lf 21475369008) (lf 1117019159478976552) (lf 21475369008) (lf 21475369008)) (node (lf 123709622509781) (lf 9150593976835685220424) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 936838887815544840) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1117010363385823243) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093574) (lf 1008900881645305900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179345) (lf 1117010363385987158) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 6051207673089068548108) (lf 3424567) (lf 3424567))) (node (node (lf 26940786647049) (lf 1008892084880883740) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 9150611981338590085174) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040037) (lf 1130534358286712852) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 104465953882132) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 8191327227616722354196) (lf 548883)) (node (lf 26941055131661) (lf 900805694495195164) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 109958276907066) (lf 14966989007) (lf 14966989007)) (node (lf 1941709) (lf 1130517866014703642) (lf 1941709) (lf 1941709))) (node (node (lf 112711552868493) (lf 136348502523944) (lf 7674728330355460833316) (lf 112711552868493)) (node (lf 1499191) (lf 116553870213160) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1117010363385823296) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 792710503452475400) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 918844284475113544) (lf 936857586492899398) (lf 14295474325)) (node (lf 8338874188302428700867) (lf 1116987273641410604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12765570287955624935450) (lf 1035940071327088716) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326223) (lf 972874282441244680) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 1117018059967332363) (lf 3422871587) (lf 3422871587)) (node (lf 14564270279) (lf 963870381587300406) (lf 14564270279) (lf 14564270279)) (node (lf 15504023779) (lf 16845283336) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 8191102043237306908684) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3391869) (lf 7305703369191469744150) (lf 1597603)) (node (lf 1062946280693907620) (lf 963856088204754972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 1008923970718318650) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105583) (lf 1130522264866586662) (lf 2105583) (lf 2105583))) (node (node (lf 647215) (lf 100059853537291) (lf 972878685722574886) (lf 647215)) (node (lf 135802505322647) (lf 954875276826345512) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 7822338331533634011208) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315055288) (lf 972858889278226440) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675913) (lf 112159514902604) (lf 8781541999571487998020) (lf 1543675913)) (node (lf 117111478853765) (lf 8412616112101741101100) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304989) (lf 9150548947436481200212) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 972885277557686280) (lf 3227941) (lf 3227941))) (node (node (lf 11611185315) (lf 1116978477548240924) (lf 11611185315) (lf 11611185315)) (node (lf 112163810721930) (lf 7822338321638029361206) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676901) (lf 16845832200) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 1071957875780075532) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 7969930271034297679894) (lf 11074183301)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 102157552558725185994768402) (lf 126450951569466) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974931) (lf 1130517867491098672) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 123154362794042) (lf 855780697632538666) (lf 3288473609)) (node (lf 4094124077) (lf 123151745499176) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 8265105225299742343240) (lf 5973401673) (lf 5973401673)) (node (lf 25636487262) (lf 792718200033984520) (lf 25636487262) (lf 25636487262))) (node (node (lf 10470252682) (lf 1117009264881107028) (lf 10470252682) (lf 10470252682)) (node (lf 98531217785703672605851654) (lf 954857686116761644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15034212558) (lf 1026938369496268886) (lf 15034212558) (lf 15034212558)) (node (lf 3326251) (lf 6272559594774731063308) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120685952419553286) (lf 7822239228152575868956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323595) (lf 8486466144289054965814) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781959) (lf 792710508083281932) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 7453178241490100633620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 109960223064104) (lf 828753601907441700) (lf 1138699)) (node (lf 3959873587) (lf 954863182198259752) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 1026932871938015296) (lf 119311307530389) (lf 119311307530389)) (node (lf 1126035161941164210) (lf 1130514570432561222) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013707411) (lf 123154362794048) (lf 7674728336952530599984) (lf 12013707411)) (node (lf 5033730115) (lf 7379517379178834346028) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930391) (lf 1035937872572366920) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 101166210138120) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 126450683035659) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 9150611975841031946284) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321425) (lf 1117015860944044122) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 7305586270103599759372) (lf 3391803) (lf 3391803))) (node (node (lf 1333091880732491784) (lf 900805692213428252) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854109071898132620) (lf 112155286831162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136354878750920) (lf 1130500273559961622) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539301) (lf 936853186030469140) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 6493992586751244533782) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 918820091930968092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 1008918473160097850) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 138001461313572) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 900814492534374444) (lf 8191327236412815376420) (lf 112711552966797)) (node (lf 1396180759362289702) (lf 126450682822696) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610110882003) (lf 7114276928) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 909804095508938760) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 963880280480464968) (lf 972891881070067792) (lf 3691175955)) (node (lf 55531042054213) (lf 963864884029161516) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321755) (lf 1008918473831350348) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 114361557975048) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1035927976698970166) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 138000118751274) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 7453250294686092181516) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 882806692101259286) (lf 1409359877)) (node (lf 1433647) (lf 963856089278496796) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 123151745499194) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941713) (lf 138001058709546) (lf 1941713) (lf 1941713))) (node (node (lf 1433745) (lf 954863185621057590) (lf 7305793449980110340134) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1035940071326973992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 8412634141893413404744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711431637323710524) (lf 747680004065902600) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 153933104447496) (lf 1035940071326973963) (lf 8191327254005001420868) (lf 153933104447496)) (node (lf 125908377182341) (lf 7822338316140471222316) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008927826794610844) (lf 116555346821204) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 972886377069330440) (lf 3260711) (lf 3260711))) (node (node (lf 15369347237) (lf 7379472334386467536924) (lf 15369347237) (lf 15369347237)) (node (lf 51132727140427) (lf 918834386655871030) (lf 51132727140427) (lf 51132727140427)) (node (lf 1892455) (lf 111058526748680) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7674728317161321299980) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 7305658335394219212826) (lf 73735)) (node (lf 16040583343) (lf 819749693805658152) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 954873077803057216) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 16845881528) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 9329000506) (lf 972881984525893674) (lf 11879456909)) (node (lf 4094009373) (lf 136347495645224) (lf 4094009373) (lf 4094009373)) (node (lf 6510288981) (lf 1008916274136957000) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 936833390257324040) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038606868) (lf 1008923970718318603) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118211393167559) (lf 8486466138791496826924) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690051161) (lf 8412724221582542372950) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457325) (lf 7231790286609372577804) (lf 3457325) (lf 3457325))) (node (node (lf 127005875364007) (lf 8412535038512355262492) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1026920777310224438) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 1130514566540247052) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 7231871355800711905300) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 116553870016523) (lf 7969741127546529169444) (lf 614411)) (node (lf 1466515) (lf 1116992771199516712) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 963886874261880896) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 1130517869235929162) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 125351036977163) (lf 8191327243009885143088) (lf 14161207443)) (node (lf 6644359235) (lf 819749697295401004) (lf 6644359235) (lf 6644359235)) (node (lf 136903762026697) (lf 8265096220299510841420) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 936839987327189000) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 136347495645195) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 900819985864540214) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305041) (lf 126450951569498) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935))) (node (node (lf 58827831861283) (lf 85767947288604) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 123151745286202) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535475754) (lf 1130517865746268182) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3457383) (lf 7674728321559367811092) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 828753600967917590) (lf 1204359)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1117004865827602490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 1130496976098770982) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980976582794) (lf 954857688062918700) (lf 7305703377987562766374) (lf 7527046286980976582794)) (node (lf 101717107957927) (lf 954873077803057192) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 123152416636992) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264583256) (lf 747678904554258440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5838921751) (lf 1035937874518523976) (lf 936857586895552582) (lf 5838921751)) (node (lf 112713432342723) (lf 1035922479140831276) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 107764890763272) (lf 3195163) (lf 3195163))) (node (node (lf 12013854883) (lf 85766202261532) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 7822320307239519846454) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13134604257418382426148) (lf 137998104625160) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195211) (lf 7231916387398939181068) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 936853186164686870) (lf 2483134469)) (node (lf 3154468903) (lf 1035913683048022044) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 136347495645242) (lf 14027432081) (lf 14027432081)) (node (lf 2105521) (lf 1130514568553513002) (lf 2105521) (lf 2105521))) (node (node (lf 1433735) (lf 4295442443) (lf 7674737338654227218470) (lf 1433735)) (node (lf 16644513974) (lf 116554273030184) (lf 16644513974) (lf 16644513974)) (node (lf 9076798001593970114710) (lf 7896161336625625464904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105581) (lf 882787994900283400) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 963886877550231636) (lf 8191291226307494019142) (lf 1269787)) (node (lf 8412670170696942895236) (lf 8486421102795223040044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338135) (lf 1008922871877861460) (lf 6510338135) (lf 6510338135)) (node (lf 3408169) (lf 972891874627551240) (lf 3408169) (lf 3408169))) (node (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400242012121219142) (lf 138003608223752) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 6051207677487115059220) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 1026906483658555403) (lf 7969759136447480545306) (lf 1237127)) (node (lf 26941055115281) (lf 954857684640038952) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995625029) (lf 1026930672914726976) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 109955995140107) (lf 882806693846089776) (lf 14027202705)) (node (lf 12819284142) (lf 1035953265466703912) (lf 12819284142) (lf 12819284142)) (node (lf 66526963769417) (lf 1117002666804461640) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 101166075904008) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 1035945571368353878) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 1035922479141044268) (lf 127008023109831) (lf 127008023109831)) (node (lf 1585320401457348688) (lf 8486529212276024311894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 7969660049559096819724) (lf 3309873) (lf 3309873))) (node (node (lf 1035927981531652230) (lf 918820090991296540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 8486511180285328752694) (lf 114912724033677) (lf 114912724033677)) (node (lf 15504023753) (lf 1130496974890811412) (lf 15504023753) (lf 15504023753)) (node (lf 3440993) (lf 7231889370199221420052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1663115) (lf 123154362794024) (lf 855780697229885476) (lf 1663115)) (node (lf 12416606357) (lf 6040272936) (lf 12416606357) (lf 12416606357)) (node (lf 990910679573217428) (lf 1035944469373550656) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147447) (lf 1130534362313244752) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 7114063879) (lf 114361961480272) (lf 1220629)) (node (lf 13624713411) (lf 918828887084318764) (lf 13624713411) (lf 13624713411)) (node (lf 1117012018962530504) (lf 9150539935839179931724) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260685) (lf 882798990016725000) (lf 3260685) (lf 3260685))) (node (node (lf 1835164) (lf 1035951066443415563) (lf 1835164) (lf 1835164)) (node (lf 48933703852041) (lf 100061598400566) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248821457) (lf 1026943867457142880) (lf 17248821457) (lf 17248821457)) (node (lf 3506497) (lf 7453178237092054122508) (lf 3506497) (lf 3506497))) (node (node (lf 96218878664867) (lf 85769021030428) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 136347495432250) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 1130494776270176282) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 7674737328758622568468) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p35026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1e026809c8dd3102c37452538806101c73747398f2a1b9e05886e70e1d1b8e39887390db21b8c378879324a54a1637092838e1202c2940c0b10e0a1c2436c86e10de21e3c929d25300d949fe40c878ea4fb1ce43ec8792a4f7016c02e8e28a4f310542a94e5da44e397293bc18d03951ba603c86e8a4eb05a40bd527385e612441a95271a432093c0158206a4df093c103526d8962154a935c403080e49a672691ab1c95499e8d58e72a4cb0ff42048e4124c74604721526181c2039c90c8e008ebb20ac3ae525f80fe102c062525d8e2a496e40c8708a4b3094c16e426581621c34132875f8dc61d7a92bd1810c8949566fc8e1102ee37a26fcc17302ea37e2929c005069d494603980751c01493e06980cf1b75493670081731bd9488e03c816924451c464148710a4971244090524984a6018415181d88e43201c390524783e6186c542524594ce186c532524385460b6a72fc24f05b937ee11d805b01621c2437082db0e6a0a3c0e44de7851e0b6a3b5c76b0e61370612982b683eb0b6c0fa8dc1246e05ec0b48de71cbe04bc1528dfaa483058470e523f90521cc20fac1f5247b38cc91c523b90561c7a91cc6bb046208d403e824f246948de05b82dca46b065c103523390521e2a914c3f900ba05d405887050e121b6437087ad0f1e109c29d834ca33720ac3834e3384920b720fac1f51cbd387603d814e8e6f03ac09247178e2e201c39b476b90521bc20fac2dd05b60a946fd81f50dde39141248e55041638741418de7025e37020fac2dd03ea094c1248e331caa07946e046ef80fa48a2374c3d107591b3e03f919a873b1b8c39c41f594ce296443592291c8a07d40fb86e90dde18042c3886710d2298c3b582db05ba0a3c12982491c6639540e487350dc21c241ce80b1019e37021ced221073a1b3c2fa9231907e48be41887fca45b0a94092522b8e7202c4371870ca453093c1015227854a0b6a3b5c76b05b9489603d92249d0306340e4476b8176030c9138e830a9e0b6c3b58e1302a603cc0768dfb1bce04c42b58e808ed705cc3b58dfaa44f05dc0ba8dfb1c26489607981528eb702c43ad88290e09488e0248098a4431014200921f9cea46ac73d521d817e0b828fbc0b705c11ba616d91f70dd21ab472f521b80c2094c0ca81daa3ef17a48fb8b351b8201ac53451f78dd213046cec6790d96457c8a546e99b3a47dc3748b72a3ef1ae432d91f68dd336742f48e81166a176c5b886810b121b2c42086e90fea16fc1bb8dc0a43301ec0a952178832154a8b0c67922c1484e332865b06c60d9420c84b88ddf1bbc5b78d9d8cf236723b5c2a51cbd1bbe3b582db24261b3c41d86ef0ef22c2458e9215859a0b92909cb5d0d72199432d85390a8a2d5427786af054a12e23b5cb5d16ca14f4741876b0186153a6cec6cb10761bbc40d8d9d0d39484612b82dca41f0ca48e5c53108f91dae8e582e08ddb1bb43b5520d89d61aba905c19f034219ba904c4670f7e1a7c375c6eb104947be291855ca397472c5b78b6509c647ba902c77905c947be338920523dd481e0a28156a40b14e4901c81b24031bbc41d91ff8cf21b328e1d1c30ed947f640f86e90efa0b8a8e5d1cb0a9947e61398286a397472c8fc51fb8d2247da8fcc6910da247de15e86aea3972d9429c85e116d609cc8e591f70f6e1bbc41d86810d9947de2758b4b0a3e19d4260846708962d728fac64f0d9947ce3f086eb23e31dfc17251cb81fe472a8f7c6790d3d47b635a82e4a3d7066401851e98dde1de28f3c77923cb1bbc41d91e0a3c7114427591dca3c31a1436651df88a214cc8eec10f08fd476e17286b50ab94766172829923af1de43b1c83d0ec547562ad91d38f7220c43ee51d186ba0c3a8e7c11f0531473630786c4a3970af41434813902619623ddc8210f751f263e4883d0e491c6e375871aa393013c0de51c78fa21f8c3b951c5907a1f228e1c83d1035470606d826aa37f1ba43b38298a37b1edc3e1c83d0f8546ee31586c4a373047c24a51b7849a08028dac81f10421f7a8d9c685052d46c600c802d067546be295817ea35b14b40bf43a9860a0ea28d5c07f08260c141d851a984c61cc4414875a8f231e444038716a34f0d8c8d2c5c70b9e19ba8d1c0bd018200c28d0c6b70fd2208441941998332066c337519f80c6104c1b0519d80fe36fc8cdc415076146663568502a32f1074062519581e2116a8c9c52d07dd464632e86690971157e29e855ea31f46048c2518d81d6044a8c5c52d07e5462630b86c4897b1e2c41487ac875301fc20983a8896f12f432f84b6a30f15fc2bb86c48adb15b42b286c4a30b36e42848dbea30712e425b8693070945f603f82ff22f90e162068063070a0bf41b151818ade45fe207854ea2fb0f2c20583a8a2f71adc171882f10621dea8bcc1bb036600c28bbc5350d8945d628d839b0c06142c35b87c922e720f441645f98c060e6c2fc51718ce21a742cf916f903a1f9e41887e6a2db085c8b5c6b70eae203441a51698c2e459e29686c48a8f151c28984030d91459628d839b0a21458e28b850ca2c31a74365915f9036457641e883aa2b719c433e84d10d3d456633884df0d41455e338867f0d3d455622984550061454e13782cd058945468a884c9099a31728a8cc5909be321a8a7cc8f1942131c632514d838a07a28a5c6710d35) (ReplayFast.packedGroup 6 0x37f239bc05f0e6d371e338844b09ba146490446eb8dd61efa533c6790d3901be0378e2090cf20fc3e5c8310f951db616d8e0700f649840a980ed1bca04bc6d840a5950e2a6416680a514ea1a7e6c8876d107a4812052ca67111a054c0768a8715320b3443381150cce196c0528d99056a3794172877b0efa20c4410876f103e0b1c32881310d3e4912052c28f111a299c0a980e124822a1c54c82cd10ce045456a888b0cce196c71982dd046e094c12b82b705ca1dec3c088310f061dbc3e58847058e195c32885470d9a05dc2a280a524ba37440648dac94cf2a1c56a86b90d76381c71982db05ba380c1478237049e094c12b8e011bfe48b4104820f1b8e19143748a66a3eb47d48b14d939042207a433c8671be11c3638680b090cf2b549308e3305ba489c16d8def04ae364c15e8ae90cf2219a930ce07244a37ca6f8cdf1244a3812927c7c70fc62112922c2bd15d11ee641887b8a45b016c7009251031a4a4c74051e985c647a43b6522388761912900c6830a7e1b328c7ce65080639b26cdc07b040a365e01592189b2b01ec076816502a1364613782c695cb03549114a678c6207d46c88ae514cd364605386ef0d7a199433a8d971b36365410785f300f648646fd8d91158e006424180d907be0272572c63103ea19e43638ae5014e1bbc0f9926294cf18c4533863103ea029c3778ae503e6492c6d58ddf9bf648946ef812f1bd92b96318925903ea199c57488890bc2179c2f68ae5231e0a1c15e82daa31f029c3778dfb1bfe38042de820f0416382c6e38dfd081a01240de802f06c5299e0fa86ef0cce219c1438dfb24a2383420180a70dde199c0fa925910ce0a14143804f1bf6492c6ff8e011b4a223410780cf1b8e02a406c91a9013a103c21d854e90cf096434e80a51036152490040a78dde096433386630cb61ae435d80a7242207d492c823d245a29645318a6710d2219c922861d0bb246ac322918f249637ec143518f828e1d6c067918ea49738042f98e0ca45b49640538e2303ca36ba8c2d1851b4946a60a385491c2138f602c8e431c7a49840bb924a9c5f0a9417040a784b2029c908806e9bf703b490c40a7a422029a3aec05f24591b7e12b823b00b606346fd83f50c5216dc8d49276814f37d4053823b00b61bbc3ae8b6114ce2c340f28e2f028e15246d58da5031a48640fd802b003200b407080ed0e9606f48ce8da1103216c46dc86df1b660bbc02280128ebb37d405380a303ea1bbc91382dd0176030c927924d1b5607943ae524f847606fc02d86630cb617cc92781e5248a16dc92bc5d923564a2a927cda31b7205cc1d88da5005a48626fac25901491cc60fd80b123361d22370c6bb0d72108432246dd9c7e46ac71e40a980b608f405887090dc21cd405440a580de02940fa46d980fa093c10381851bf502a66f38e80814b489c11e82dd016e02ec061824f05b605ec1478155014a49c491c809724820eb405486d9019e493c6d58da5231e17cc64b826115a91b669289256815349447068df51b72039c06786dc814b029405483fd0806102420392651b521cc436c86f9255639dc8c08e78a5570eb495683b3006a021a938c2db051e0b7412780c30176016c11e9271072e46ac1d892b1005a486492880b10e121b8439a92ab03ca36ac6d492af831a16f40e852ab80b63a040e785bd1c7949c616d828f05ba093c02d823d24e236e471f80cf03ca01d4058925b1d014a5640c8734a4e3055416d828f05ba093c061922700b608f403b927124824a542f992ab24af495c0f28da31b4a039c36e52ab819e493c6d2918f15aa097c5b046dd80b602c492b925d0e0e079424386dd1b4a154c38f918502914a566f69261252a4aaa938c07702aa016c11e927101621c1c38486dd0dc21d2439a92b91bda4984955815f255d4ae603b805b047a063474085f303ca07ec1078d9ea55f37b46ef812f1b5549c606780cb1b3d495e928805b01621c2437087351d0237b493092ab1c7d38be0f081e51b4d37ae00c92188de72064379473180b608f438287310162100c2038da903ca187c93b4da99b7246ac6da406fa44e49640378da90d761ae46f58e2f02ee495a037c06f00e601d46ff92711c3d36a60678da89c5f49646f592af03ea4adc11e86bb0d720b7405b80c305b60a3c92e84870aa6060c718848b1c5e15ec32252b78806101c71591ab1c51495e92b8e30a4bb0164058925d02414abe07080e7255d4ad641e876ca56703742bd8182a563033c065924f0dd2367a957d2191bfd4ab603f91ab075a37541e88e70a55701dc9268e0101621c1c38486dd0dc21c7c38a81490242142424385531c854a5637792948ebb1bbc90c80ed1bbe38740aa823d2482373401e80850df61d7413152a99c5616f473752a790561bea3adc75b04c54a961478e80a54737fc70685bd2356382a8b9c6590d6e45cc40747478e0a1d1c058814703f94a86366929f8d6e45cc41d529da2ba1f9294dce71251a39f294cc04b01314a5e03b929500b64a34721817501621c2437082db0e6a0a3c0e75295819e36aa8fbc20900ee016c38387090dba1b8438f879f0e6a073c0e5828f001a00448fb82e102920e7c05d81550766020c04f8dcca52707ec948c73310561d2292dd25b0e694a3e02d9276a51b1064936528b9c5636e493b80cf23514a2638288290df1)) (q (ReplayFast.packedGroup 6 0x38a692c8e308e2b48a421f8e831cbe390c039813f1c66394c0f280a923522a1a1ccd30b010a0e640a1c143002510fe21f87150192034492c92d28e2b1c5491492ff087e37b4120807f244205d4039805701621c14384882910321be43d6878f1c76496472392df1c5e399c71492d29c4f083c7134e3ba452488403981750e2a4bfc21f8ded0482015c058870910321e3c38288290f5a091c71b92dd1cce490c72d4e29841e102c713d2d7261510fe97f843f1c4e033c06480d125a609249734e27a4524bfc38a843f1bda01fc06183b105fe0bac11b91ab244205d4039805701621c2440c878f1c7609247148e270b7a01ba71dd2291bda015c96f8e252572398221fd2ff087e033c06480d125a638cc973443f8e2a48a46f6824125fe46ac910817500e6015c05887050e1220a440c87ad1cda10fc714406f80de388a21fc7350f1e38bc21f8e3a9c5337b47318e292612392a736d229244201cc0ba87151bda090402b80b10e12206439a878f0e0a20a43d692ff235638dc73692dda35638bc942c2dd1cc539b671d8e709c8b0b747124e3d851e0b8271bc07f1c6d38ee12080571c5a399c0c685bd05c20a3c0e8443f881610fa71bc40b01be4bd41d84e2f80ae0dd403f85450a7a0d3421382eb07660eba38ac7151bb3377492c8e388e2b48a46f692ff00fe48840ba80730e2a37640618237049e09141d892df1c4a391c17f85bd019e07949808e609bb31c549148ded25fe376471782dd259538be03f8207005e0ebc1d983b10816065c1018209235648840ba807300ae1ae435d80b10e0a20a437c930b260e378c3224ded83ea39b238ad2ff235648a4910817500e6015c7228e1f1c72090c6f68dd9250a1c526f6d2291c8a387c1218e3925ba4bfc03f80c304920eb41d883b305d60bfc9768e3a8e2b1c54170828f1c7a37b47178e36a5cf37443748e4e9bb301fc06380cf019203449738207004203142058e4f1bc63762985c03501114c1e6ec8dcb1baa37241ba85bd03c6494a97fc509245248840ba80731cf64bfc9838e3f1cca094c12492f126154c1e97f8509260d4bc606792f0a61738ac726930983ca02a2983c24f1cc94a1e1fb805705e64a1a982c057250f0dd41a74e4984124a1a713c057080a4a147134dd1819e03246e84e2780ae1e3c39a834f06e2389c724818d03ca072a71dc50902ea01cc02b92e71c6a1b7470f8e3b019200d420281e506e24bae97580b0a60720a43d68428a6030dc492952ff8a124bea97ec2dd1c714bee16e8e64a5e338cc726443f80fe0ec4011843ea58701f41038021258510fe03f843f07594b0e35d807d0406081c062819725e148a691492c304ae39aa97ccde101094bd601180c4a45318c403986bd0d764bd403f8417075a0ec41d982eb05fe0fcc04092f9046e095c969922925bd4be635d92f500fe105c1d686bd07620bfc1f9802325e54bde10580a6a5eb14249088e64887f10fc06252f381aa0312978c0d904694bbe03e8251040e00bc20b83b0a5db01cc914c0d106ea48a2975c7090de601b2974c5d51c9618d47384ddb9bb61ba473e52d39cd6399c6e9850925a54b9e7218dcd1c8214243748e3e8e1f1c3c05852e5a5c6090473185d51cd94b8e6ee8e38a5c31b742018e44a5bf398c73591ab0a12399296ec6dd0a12390a96dce39048239b2958c3b125620bfc73052d988f2140a96bc3b30759492e052924b1c250e962f983a4a5631c2440c878f05d600bc02b837125620d3a940c6f30f61494e02b92809ceb494c73a83ff1cf54b5638280b0a5a71ba473252d1a57638e2967d2511c02063491552cd8b96392a965ce6d04863892933d2671cf14b261048262a57316f495c522ba456072a963c5f31c714b160878482902320c44088658a5870b7473552c18aaa10b295fc4870aaa153295ec5b70c514aee11c8e468bab175431452b986e20d3a958c5b703b54aae2e68628a4431024910525ba4b6073a8cdc0130162466c36d52998fb21d32944ce331c71385670a8e35246b01f491a4a67832e299a924c8290f5a10b2922c05f0942049a912c15502f51e2640c87889bdf388c7128e3305ba095c03747958eee1e526f1c0790442080a6f0d2890161377603e924494cf01f410f82048edb065492441f9825e378a0f4c6f30df9053e03a81f8814b02943b68ddd2556053c6cb922500f6199c32d86bb2432490400f923d057606fc922823104b2091c0ed85e103d21d143a087831042209c3be8743195a4ab462947438ce2299a0a7cddd25324aac6ee922500f602943b686671bd6365c0de8743029e057c14382bd195a2dcc40f877d10421d046f0481f85a6097417447438ce24aac6ee922500f602943b6814f02be299c411881f101a20843a1877d25623786333865b00d64ae40f481bf057638cc6f0812f1bdd4ae612e85e918c54ac6586921516414ab616682e2a55706a46ee929980f6199c0a7815f05154a4e35d8235046609141034dfd82ee47fc1638de9907e1dbe418876e9bbb36949498e031bd2377405281e71bf94a4e7198e068e071ecc3bb87029bfb37f4702528b80f2035c1139298a4e338cc7014de99c0a36946f4876ca4cb364c3be4de9825e37a41528e068dcf1b9c3d9526383520a2a922c19d049a081a916c24703b1489e34e92098d6e2074418882ea40b20343a14dfd8506) (q (ReplayFast.packedGroup 6 0x376c6f68e6b1cc646ac6ea86c783fa3992161c07300ae04b40a38247076e4b94058870710561e7c6ee80a90c66366471c8ded1cc646ac1618e64876f04b40a382471bba0184054807300ae18cc96d80b10e0e20ac3cf8e391bda0bec732807f256104b6719812c85f70bcc1d242f99ada14fc6a9412d825a0be472984191cc50be609681471bba18cc96d80a900e6015c058870710561e7c6cc8e391cc637b48d584191cca39ac161c5f3107630f41d182f905f60b0c16086c7076e0ee48b9412d8c66051c054807300ae0dd472c81731ca637b46f984151cca0bcc41d87a110321e3c0964e59828e377431992db015201cc02b80b11cb21c1c415879f1cd637b420a8e6505e620ea72cc3750c66051c054807300ae02c438488190f1e37b472c812d825a395a72cc539068a196c33284bf1be612446a9861b06a104b61238061055248b40ef802b0b6e04b424383509ca705d47354e458e1220643c792871cc9390e3389160828f38cc0a3443fa4b602c21ccc23f1d0107f603e92c712e5051e0a3814d8c82399a0a3c43f1c4a051c72185530a9e18cc243855507320dd40fe814c9c8702a40398419083a10547318ded1cca16f4179928710761e34370c82b0f3d10fe1fc83fd07ee18cc90f424580fa091406243ad80fe0eb20a6c05706ea10fa0a3c421015201cc02b8147029a37dc7358e251cc605d403191ab1cca18cc9658ded01621c14383882910561bc438f879f10760bac00886e106d60d8c2db806b245537de1fd83f724cd378e06d817a989f015c058870510521bc40368003245509a613480c49837036c0be414d828e02a40398057017a030c1fa8e6b1b32398c0ba91ab083639949658ded01621c14383882910561be438f87490f3e20ec002800f00220be417d814d02920b4460d8e39058617cc0fd83a30d8e182c1db91729837378c1018dd304120eec044483b874a0e7c71c83bb1bc6374a370d1ab1cca02a403980570d7a1aec1758005001e0bbc03681491cc2078c0aa8e17071216c4029928b07de0cf221fc345069a0d4417582f30e964aa473d414786ea0fe403980571cd638940ba86331bda4b2c2de80b10e0a1c2441488190f5a1e3c216853f06a1050e05c8182815310fc05480cf01a21d1c7198e428153313c41d8147087e14e43708143183646040398e2d1c9e39c46fb81e5235605cc73b840301521b6472046e18dc237b26e5c6311bd9313e92c8142983738cc0a1483b88421ae435d86e1028638cc32246e1a422050e0a3843f0286154c1ccce63251a12746f981331cd1051e1cc843f028e460435c86bb0c89051e370843f107618c40a3483b84ae1d1e8c08e668dc30e6421f81430a9e15542a984870dc21a6e1ba83f900ae1a6c12b81fd069a0bac179874b1cc90e6621f83990f1516ee15682e087331d1c21f81430a9e38bc1cc8057028610fc2a984870a9e15541ba83f90b751a6e1fc86290b6e1a6a3a3c43f0e8e1e2e8c08e331ccd1d2e03f83b08e8f18cc6f687470b7a38cc712474780ae050c21f8553090e153c2aa86331bda0dd4203869b83fa0d422ddc2f3069a07f6924878a8287030c21f8419250a030c21f840f0286051e16e8e66828710fc20e840f0d721aec322843f082a306c0a18e65248639620a1c147183610fc20e8ded028609041ba83f50186030429c807300ae0bcc2f98c0f1b96313c2dd85e90bda312c0ed8c530ce606148ff81fd0e8e20ec3a58829107a20643d6881b0f1e10b434d84c90699372e1ba85e3181d051e21f8415028e0e667198e64828f0fd4039843f083a37b40a1824100ae051c058870910321e3c38288290f5a0dd41798398983710fc0a184150186306c97d843f083a196c20c86630bb237b406185f3189e16f47224c1b887e10746f68143048210541fa80c300e6015c0a380b10e1220643c787351c8a06342de928703a238f47324143887e107420786b90d76050c3224a67847a090c71041439bb210fc20e8ded082a106420780c30cc6196c2ec814325f6299c60d8de32511306e7198dd294cf1af435d808107760fbc60e861b1835050e21f83f5018601cc0a3814514ce1bec0a18de325f9050e21f841d1bda10541fa8dcd0286372a533c43f083a37b420a83f51c7e38ac0a1c24302851bee01a82f30776021c37e86fb103220ac3c787af14cd390e8c08e4e9c770dec2134e2f80fe0ec417f8023075a1aec1238e37018a035c8c545d584aa1752714d1811ce137de94d8df69c37015c2db922b03ca4b3270cc0b9018609aa3fec7fd106220fc3644a6780ae0dd41a692bf084d0e661a68487258215320a1c07d00e6015c058843f048a299c6f18203040e08240108185028637541cc8e6e9bab10646e4c0db01890e66383882b0db61c1441486f900e6015c70c8dd500720e620a1c07300ae02c4383882b0db61c1441486f91b9200e470d8e2b1b960bcc0a14e1b80ae16f40f1922a9b931c1c41586db0e0a20a437c807300ae386c6e482f3006a050e0a180849bb70954955471584a2172c314443fa45210fc38a91ab1ce638ec6ed8e6b1c5239746fc4e299d0638a4120840700e6015c0c68e330b7a38bc9154ddb819203446ed4e3b887e390c72f8e6a9c5f07947294715887e1c540678e5301a2190473e4de3848a378a38ad229087e3a0c73c84031cd6397c72185f30e2a) (ReplayFast.packedGroup 6 0xbee0fc85bb235604b403480570cc6196c6ff8e0b1c06079411d82fb03ea176420385bd259e221c36c41f98baa18746fd812d04a60b8415181f9025a094c17082a300d237c230ec12d0baa094c17082a300d238122eac12d0baa07f630e8e3303f91876067812d00d249c22eac5d5025a08de11b82dc8bab17540968069014a1b1c30e81f48d8f484409645d5825a18d412785d500ea01dc71f45d580d202942dd812d0baa18d41278257058607d46ef85f3261238aa31ac2dd025917562dd80691c0638346ff85d508060fdc6e58e0e8bab07940348e0d00ee04b402b80b10db21c240578e011032095c39a92a505c116ee719812d80d204b21d1d2411b990bee8d5806900ae105c977874b005a0bfc90c8e091c06382c6ff925100760dc406781e500da1bc4414870501620fe43188e0e8587393471a85f31ca907f69208dd0829b0e6c551414b8b9a076a0a3c555030504b6703926100f6054c076812f1bc902be034924a815348cc378406f81624c0c3824069815201bc06780d1015e04b46e88e4f0dd24bc490881f50baa392c20686351c6a17cc0348ad4825b38cc057406980d20e3466e40af80de033c723806f01a20532037c0a9025a01bc1fa80af0586051c0fa9259029607f420392b70c6a4b840f286fa828f18c4096814700de0b0c17d83f5015a02a40398e4f1bb638b40f286df14fe07cc56a42fb8c32372c1d142c380de16ec9108147231e37b473591ab080e38a20fec06f2442051c73f8e7d080e100c71491ab1ced052e9358e5480df04b4054814b03fa0bec0fa925905861b1c03786fb80ae198c32d8a7f15aa186c0f985f324ae2b4a36ed1ab0bb11b1e09681fd05f6496416181f50296051c0548073027e015c331865b07461b1c31a8e1f03ca2b5430d8ad30bb20d1436e9297249a02c48fb875a8d8f07f41d2c0c305b90e8e72f8e4085f748440fec14b028e04b4054807300ae1a6c3638ddd25a202c4383882b0e3e1d243cf86fb0e2a0bec7338ded1cc646ac73281fd0be60e941d1800f00220ecc0a481fb02aa08241078dd301b2027a17dc7150df6051c34d807300ae052c09686c71bba4b44058870710561e7c38288290df202a47338ded05f6399403f86e90816389c6e94715a5c61b1a37dc1470d8e0954733841125551b1e0a3869b029602a403980570b764b2c05887070e1220ac40c879f0e6a1c543638e671cc638946f691ab03ca399493b83a50b6e0bbc1c28e608d8f1c540a3869b00e6015c2dd92cb01621c2c40387d70e0e20ac3cf870510521bc40a5812d0152399c73186fb1c4a38e403191ab2586079473280b70d8e0e14730803b05de01b41cf836b06fa0ecc1b38e69088a121c24e85550a9639aa363c07d0b6e1b1a38ac1470d3601cc02b85bb259602c438488190e6a052c38a8e251bda07942de92768e2b16ec96581470d36052c03980571c4a38e46f681e500fa16f4363d22b030a0814104875a8d371d1c72945bb8c62051c733414b828e04b40548e4f0b76052c72a85d51c9649a420686351c6a17cc56a838d00d6337231ac24f2585175692c8e211caa198c32d86bb068a16f42ec8d7718762b4c0f185d503e217cc0f98e4d16be1ba411845d59c6a093c70a414b825a051c3188e4e828f051c1fc83fd07ee487c908814b235639920a5c3f91cc5051e210812d0d721aec0a3864480df07940374147a422051c0a585d51bb5052e0a385d5029605cc7298e6324da37ca0a5c1470b76175409680a900e6015c7318e2523561c540f2823b1cca38e4058818d0e0e386c41586290e3e1e7c05d80b70eb60824107820b1ba6385c025809d01320ecc0aa83a303e6052a2eac41b1cc5051e210812d0d721aec322814706ea02a430c85d504ae18a42f185db0bc2336466f867322c117560a38ddb0baa394c2a9854f090e155434d45d5828e0dd4096807300ae175495d80b10e0a1c2441488190de21e3c39a85bb1c4a07946278e8100da16dc14780050c520d3405f8487023e04ac6f945d58b76175411d8e248bab051c0398057016238e49778251257a39122ddc12d1c8d051e210812d0d721aec3228147018610742ea8e530b7637e22eac0c305ba105c20e8375025a01cc02b85d5257602c438288290f5a10b4735870910321e3c1ba80571cca0bcc29f834c8bab4b8c0a3c421025a1ae435d81470c890b0e9658a6703e9051e061841d028e0b74729414781860b7406180bd06ea04b40398057028e38e410381971c4a391c70b823b03ca00e49754147882e02e405e8375025a01cc02b92bb01621c1441487ad08520ecc7128e651c8e0eec1da81e50eb6374c7248e60825b02a412c814700c2091c09683f5058618d497492211bda100c2ea80df018a18744b9463585860fd4123834507fe10142ea8e370c6a39d22eace7d1cee38bc2a742c387ea0fe41fe83f71bee487c2a785d51c5e39ba096c12d058638cc3c58e52858738cc161812d028e091c030825901521bec9748e671bda037c71b86c701891bee733840d1cc50b0e71982c2876f02c43708706858704b40a382471bba02a403980570c664b6c058870710561e7c71c8e671bda38dc17d8e64825b051c1238061015201cc09682c302e638cc06d8e531be603142a984b100f201fc4668e631ba639940a086fa858738cc0968147048e018405483b70586)))) (q (q (ReplayFast.packedGroup 6 0x483636a86c4a3ef1cac41651e3821e21828dbc96f1ce314f428747df9ce21f7a8d7c07300ee39b422587cd0f76119a8d6c7870f5d46a640e914aa34f0434241519f8b26164401851978a4639d28c7c4210ab5461626a846506220fcc210856084d3099c1344e6d8a3239b28b0d26505c945460bc80c4a29f13048a5513183523e96087828a9d0701cc03b85150a5625bc736894a9d034ad43924e7fa412452a73ec197040139ee4c889891cf301dc03a8e6e910f086c0d588869cef364c3ff4e7580e601c4739c2d502b139c66c9914a9cdf161c2fd4e6d88961442734c05b0f2649fc1ce92830012072a733c07925e5399617e838706c1398e026809a9cc30eb43a582ff23153976953878c9cb7034406480cf1f4902a61a780a900d902be06e80ae9053016424888290f220482388c7110df1396607981249cab185c1f84e5382be0542727c1bd04ea0a1a726c0cd00820f040444e4b8af21b12724c5990cdd391e03c81709c8b14cc3624e4186120c1c3374e3f8a5a0fa23b5c76b039538ee20683629c73114423e4e3784e60a1271ac38906c538be2b781829c5b1bdc3d9842c9c5718fc3624e29a3ae0b8a6ddc23f031a01d402d9283252a36ea321c05f018918ee321863b0d89389e06184449c4314c43624e1f8c2208ca70dc11301de0a1270bc4e908a2483a70ac2ed0699383e24381269c13188c403873a9c0b049c01683609c070c0419f42ab855e0aac3374dfd84ae465a6fcd1311b6244e26fbcdd11ba937ce1e080869be314c423f4de58d5a0afa6f0c40d06c1377e20684449bab18f46e9c6370d8908ae11586c49ba303640b783e10135372e017833c9b7f06640de4dbd894204aa6ddce3d039136e625688328df7033c11c8075041e00d437d4db58de601b26d9c41b1b630bf41b146df8f3a1b7a6d7c7810d6d36b617e8389067d36ae8d085a29b5316c419f4da785fa0cf26d2c6b71b471e041724da18a5a0602180c303060219ba6cfc04b04560f9c04e4d9982ea1e726c7c60f013920f641687e10ab520e606e844485730ae4093483782d21c1215cc69705650ac61588661057102ae03880aa906b016c915443f80b610fa419c063234d20c60b98dfc8dc70174371482f81a238ea415c05d255d20a620092729043018c90948198a6a46b240bc533235d204e8a8914e901b0fe4982480b80e24c2a404c069230901b602b806c8b4319cc2d045a38ce6168a0e4c05b03910226038808883f701d40fd414980e605221a7c05d069d02160388084874301dc1d0434d80ba0d321a9c05d06a50d4602e8350839b016c0e641d180b607420e5c05b0395073e02d81ce82430164090439f80ee0e7a043c071010d11ae33a846a88d319d423444678cea119a34ec6710d391a8633886a088cb19d423245a58ce616922cec6730b39167e339859e9003208440947f590421fd23e2c8210f891d9e41087668e8320843a0471990421c623f4c8210fd11f8e41888168ea720c43a9472790621c9a397c8190e5d1e7641492d48daf20a436b478390521e723c0c7830f011dd63c187748eb31e0c3ac47458f061d12396c7830e591c763c1871c8fc31f8c3f047d18fc61f423e3c7e30f8d1efe3f187be8f571f8c3d5479b8fc61e6a395c7e30e551fee40688008fef20343fb47a9901a1ea23ccc80d0f311fae40687ea8dcb20f437247f1907a1fea3bbc83d0fe1113e3bb844e900f1ddc40547b38eee1eca3ecc7d910111f5e40387d684e320ac13846db90561b6a3c3c82b0f0d1ade41c86b6905b20dc35b4817905e1ada40ac82d0d6d203e41a86b68f6b20cc35b4659902e19623b0c8150cb11b964078658889f1ed422742718ec209c2009c6e500251b6e36d80128daf1b5c009439980b60e62533c53323c525ce347920c919b01f48db40a180f2028204ec0790139076603081d8875701fc1d543af80fe0eba0eec06103b9076e03081da83bf01840ef420780fa081a100c07d0401080e03e8202840b01f4102436380c60d8a095c05f0255026e03c809a813301e404c409f80f2027a094c05f0251049e02f812682a301ec0a8436580c60d921b3c06306cd0d86031836090770fe46fb47a580d236a23cfc305233d1e3e0348dbe8f1701a46de475780d236ea3a6c0691b711d260348db48e8f01a46d9473580d2369a38fc0691b451c560348da08e1701a46cf470980d2363a383c80d0ead1c1606a817a824b017c09247018c2e08ba37dc1fb0e9a1f64380922501091ba630b83e88dbf1eb421546d98af605fa363c5750c6b15f4362436980c60da230ec7770f491756719812c8b7710e41f443b180e2032c10a803f01090bee0348dae8297065412a806102950b0e0ca81bc83fb0d6c25d41f9881e19120fac0691b5902c638580b082a701a46d2412d80d236c2057c40f018902ae6f08088814b36ac034c06924b204b2034c12d015e01fc0348153005a0e941d84069825a01a40528e5f1c0102962dd80691c0637fc0f280af2356382c1cb81f9015a028c055812d014a015c331865b0d8e07d42ec92a3248e299493b92390dc61ba41ba8e0e815f04b4057807b02a600ac93780af0b7604b403480a50d8e07d416192412472029c6ef85f3041e375a057c12d1cbe04b490880ae83f304b40fe925903f107f60fe812c83f307e403f82fb02a600b41d880c30c69) (ReplayFast.packedGroup 6 0x4c7e18b914e8f571eac3f6531d84ee0424145531b8a2e14f428553198c2e025c11853178c120b4c0d5825d0439028602680a0a22703fc146510da21a3c741b89112a62b186c2e05313a13242ac2f990b28ed71dac03653118a4e040497247718fd21dc2987c1ab0b494c363368286a45348a42ae530b89de4b1a73fc67d1cfd4c268ae86caa60f1efc23253058a6a0fba49dc60b12754c0e35b87751b21229e30188a6a60301e403e92d78c2a4b5a97fc4f308f94bf63618230a5f701e403d8533021e05c20fec69303f939fe2618e7ea5eb14ac2739224a5e71f643864f9d8422082c7ce4f839f06083c83f52f18b0e167a976c7b51b261a8249dc60512754ba61cd850aa5cf112c23351cf8d16473a972c449098a119a971c025002e044a970c39b0bf54b7e1418170a5bb184411852db901e1fac2ce52d7836e08ca94fd29f0d954b4e33f92d2a5ab1dbc3b251bfa37e2102969c29922964b463768826a59f14f428652cd859a19fc13791d88dd71bac23352c78d1e1aba400c801108149a69348464a58719c473f52c1849a06740ed52bf848e4ac295ec04d01394aee5618aaf062a2a7a95cc41910650696302861b0fc620fc95441a38346069433752b780ea08e438652b1832a076a957c56b0aa138d617e8e34a557100c17985bd06a54aa634086caa54b106c1b352a3a2de1a7294dc2d305c90a7602f829ca52f14bc27391dd88a24772946c5870b454a260298e0292674a24485831712654a2618c831312394a161dd83b51ead4826338915705a6482293bcf5f02663d1a433c8670a190a7603184b6852b0a54328829ca4e714241cf5271849209aa937c7810fa548a63f0882ca3c701f412780c487c70f8c8afc61101393a0e07c92189cf3014c01849958b2a264634a866e931310641b3434388260d0a114c22901ae02724bfd15722be1b324b7c1c5214925764f082d517e1252e2c2859e926f1574490c7e1108923f63dd884091a71b4c45ec52b0d892296295847c910f19e46e348618e4e1f72165c3290909056e430815b059617b44ca486192de0b2c4ca807300ee21844bf84ef09ea25744a586830a8a39b43e888450d992186260807300ee145c29e8e710f8b1f2c3ee855c878f0b34164415b85962654368815a86870c141b1415b8f8a03fc490807300ee01c4469897f06861454741894b0a6214cc49b886112de108c73887cf0fa61ea439683c70d66056a1a1c343110e22948f1894b08fa19949334887917a0d0c8f1894b08fa221c33286c50c1a262245ec7c5124248a445e894a91a7264445288d311f926464908e79068626444c486150d8a22f4332847d129526464908e791322499e30886c491fb248473c83430f8a03fc93789891322221c933894a910f11f447e87cf0e0e221a933c6090ce6499c18b926909b611aa4c8c343124219944c8847d062e252a73cc52b1d06252a1a1c34323c6252c1988989062226464c886010b0e39e42ce92498fd21ffa8f1c921117b25bc0398077117a39b2469c2cf11a539ee934846a910f18240388075110d0d0e3e28937068639ec29491e29cf724dc1a19249062201dc03883c90f4e1fc493883271cf549c63e2805124de0cf2914c2d723c50d0e49b831100ee01c44a58525068649241e4434380e601dc3d391c524510ce619c801d068549be16585e7132949b636886c4a28b036404e47c592421f144a5807300ee4514914526b8cd616d2934c7bf1059499e29289370c1e0b2c4ca92618da61b128a2c7c5129625bc45ec2cb132a22f428c844b0f9a1eec26d84649d0714548a2897f1d0614b429787cd126e25bc43087bb0626112c0808468a28b01cc03b922912de1f343dd84d30a2a0b2c4ca844b08ca22f618b88bc8f8b0b2c4ca807300ee01c44b787c50a2a14c4295893712fe108c73887cf0f520f1c30388bd8bce26223e2c96f00ee01c4242847f088e114447e895d0f9a1f2c34185450f8a1f742678495117a25fc2a685170ab645147de842307ae24da45ec65f0596265436986af0596265408f82bd1179496e29e85170ab90b2e165924d903a1d0a165c2cb131248bc4c891b78c0239e28a7c7b90fce1674329846491fb01cc03b844708a225bc4ae85138a8a144a165d1b712fe1b54165914f103a1f2c8db897f1d0623f449b924d24a31834362524d80e601dc926896f0662494247ec8fd0a3625ba47ed14f1b2619c492487b511fa0b344695257836e0a2a926c07300ee1994241924ca4a339b44a551b7a29e20743e591b6a49b252c914ce6d12dd46de0398077236e145c4b7514fa29e248433c922912fe137c8a5524b8d2e12fa923c6970569453e33c914f245225fc165867922961354264894b12ba0cb4916c451090148a61659229248e492c916832d0909492e33c914ea493180c4c852478a5648b64a584dd0d4148a633c89212452452a915c80f0ff617ea914c2cb09821364266894b12ba14ac912c45108fd4886139828885970b2c4b75213903a1a828d7c3310b690b2e165851d0a32484a165c0ff00e601c48d786b30596056c91042cb8e4a4ad48d786b300e601d44b78077238a144432b82cb11a546be91291af10c20b44469522592de03fc338807300ee01c440a882d238a1cac736815b2425488643091af92de03fc087894b09ba46ba90fc4c10b01484e430810f1295)) (q (ReplayFast.packedGroup 6 0x412c06883fb047605dc14182f5007202d4031805502f605540b48fbb00e2085497c434788b614e414e806100be10141bb8375218e413c87a828302ee124406781e5212a212c032818726aa0d1c7eb513583ca21e2804d00905f63752804c2930692402288bc0bf21270b7409650098a72017c00f86311baa486492a812d1bea07d243fc36b26d9169e03185a710fe40041bf8ffe90ff0ddc1ba90088b4f018c9cb8ea88acb124443c445b80c621fc22d837706ea445a22dd11106fe443a1a4c63f0baa249a149c36b05264da422d83490b4e0dd41b88377212644d489b85652265424e1a485a726d2116c849513f831a20d2849c6d521260ddc1b8837500d20dac97391328b4f0a4c9b4845b06921b54031805f0b4e44fc1bf8133209144fe031806906d644f41bd92f7225544b611f928e8b4f0d249b4829308b6169c2b290929fc309640f290729dff01a436245a780d20dac031914306fa0dfc896913f1dfe37521a4c45b26d20a4c1b580630b4e3f841a493a11e6e3cd41bc939f1e514e862d38fe106d64e8479f836d273e3cba9d0c5a71fc20dac1b9836f1e5a4e7e36a92f6a73b480c3a152f7a26a4b9e9c286c4a143008c00a90a0a26b008c00a847b211314b419d487f80c63c5478c83731e2d0d269b4829308b6169c7f0887e839708ec0c38215015602241a486fd252a072a7f0c0c100c6017c332865b0976154a2d3c36b00c63d1479c837306de3d0479885a71dff008c00a83db08f60cea2d3c0631e723d141b985a71e81116e9b4845b0ace15cc2d349278c721b122d3c78f1ba9127e23c85a688b742249b4829306d6008c00a845b124e1e3c7a0836d1e6211e419d849f0daa3f82493c56b26d1169e24f8fe08ad34bdc052425f87f215a477f823f0c564e0c31c8f331e56097c7834569817e00843088200893f11e49b944979266249c18a894488b742240318f390526008c00f849f08de125c22d449fa112018c9b48f3905260dac24f45638a324b9a24fc0631e2a15a42b187490182154c273849f0d8a0a0c13f8ee30cde169c03193731e52018477a86391e12183c0f08933257542269b4913521114e6e1419090a73315e46e9513586e20dec0349135272b15cc6ea513580c615ac89f5089852642249b450a1867e0cec3098fe0a12701a46ea508980d20dac011801f002a422423c833f0676044c309857d22ed4226031908906ea15ac89650898af615ac89a500f83c64222805c06300c2430485090be85eb424c1bf909085270bd414980631d524e5480542f58526018c75482f51ffe0dfc800856b20050bd6031829320061c5417a887f8aca375217ad3950526018c75480611fb2190443f8fe285270a4c9ca82f5201521fe0f2887ea01701ac43f42f585260ddc1ba82f49d6303042a942f585ea403c2bd900a85eb15bc2b5900885273ac49cc93688323018474f824304763acc3198ea0831f06440c786e4801f4a0c93f8353001e0bdc17a925d0526452c372881aa73315ac2b793979d5e0dcc75653958aaa4da29c9c54f096d4d8e2c386010b3d466e2988fe09ff719a432e84ba9feb140c23b8dd49fc3007c00a917702253f7e31c8e2a9faf08ec02a870d073a466c0e44fcd8b0a16727e3c53124491e8e06080b5088a190431e863100c24e4c7eb8ffb1fc2033c0f287a3272a3fd23d1c0611fae16f4121840700be3f1c06080b5088a0ecc9b180bf00aa007c010807705e61e8c2f98fdf040208243ad86c502e614d40a88fcca72b0f346ea539387b637523e3c63d0f8d4e46887938f86e244226d4c023002a36a29c6c6790d914e2e121823b1e7618cc78453898c2e025c1f952c58a664b129c1c0c100464e0a9c3c01f22ee05429c2c023002a183c2d6833ca707183c1d55381a6ee3c529bfc51f0ab902a6008800301514c3e304930ea0870dec821537d80c64df41ba837b1fe54df60318ea906da3a9a9bdc51725414de618b8f12a337046c08b919aa6ef0dd41bd9106a6eb1bc4919834c9cbb39740435373804600542d6833ea6e31854362509f8d220af49ab507380c6018477a907303ce427a850c06300c20dcc1bf8ef4a0eb018477b907503ce42829b7c1e103c63c3a74ece9d02623ad2809ceb902623a827e0c06100be404c75b81351f81404e030813302623a7a76cc06100be3b640999012a6db4db44aa84e1122d4db626584cf12354dae1a58884a6d302d40c1536783a21c5c0905365825e40e29b1c0c1016a183c2224819816a030422288191ba94d868f0935f85c64d763c088468f8f0f6c36247698f8e1da29adc1e503c641f29acc615036e49ac142535780c2017c13982b6a6ab08ec41a46e38dc6072a9a9d1d705c94d462528126a69f0bb41b7834ca69b090c0e54db5884e36d43d8534ba3460d8a9a4c41b06c54d1e05c80b70c514d161eb934385fe0eaa9a0c23d01964a0a3d1c3a10c461f643d1533f82e6039c090533d80b205dc386533b88ae4ce6186866ea5e708fc0e8425f80ba16f403b85f3031a097c70481ca84bf097c3a7c1fb0e9e201c311425f84be4bcc3115337a2c21a8299ac7bb0ef94cce40787fb0be91f3e3fd87cea663049c15d532f80c2076c01380c4a65b20743f3859c8f931f240ac532b88a24ca634b866ea643181c990532788a60cf2992c3172647161c2ce5321862a16723fec7fd0be9) (q (ReplayFast.packedGroup 6 0xf4c1a38147016a05f41b5810f2331127e1b68ef688ef3a641b68e9284bf3c1c1b68f0c828f019400683470526018c02f80550aaa051c23b825f0e923ca47608ea90af618d40bb8f35106e0fec74a8071019a0f0431c8f0904761b7a12fc47700be06b424f8ebf02ee15ec31a825f1e59127e2bd82ed06da06b4202847700aa0f4c22d8177092218d441b8e990c723c3424b879506a616f43158f42892f01c411d80cb0e1d11de00f80150ae614ac297811307a5116e02f8ebf06da3b0a215c36b092d0f4e9be8eac835b14e4060806300be008c00f86650cb61c7c3a59219097e12444048952828f0194006834700c6018477a8ef306da3bdc2b9857900c237bc6e94065868e0dac031806100d201940d6837b028e42a47ec90bf0d5a06442159398828f0d1c0a383d308b615e42b98efe88b70f4c034836b10310f4e0a381ad06f601941a3806307a63ffa215c01f002a11dc089852f0a050f4e03481cb0aea116a0e5d20d26d1051e0d6837b00ca018c0e583d3028e061c31b939a87a7018c31b8ffe839706b41bd800d00c618dc9c84147835a0dec03280630c7218dc0a390f0838f08540444147817e02d40318015004218dc30786110c564e0c100809d2272450486d81471f7106b60328069001a0d1c9b485750afa1b140318061216e02fc05a8015004218e430786110c564e0c8768201013a44bc89390d91f6a06340a3c5f30df501969b4806b06ea0dc4149800d00be01948228ff70922051c43c4065a6d210ec03241918d5a3fd2032c36b068e00341b88375032201940d686ad09fe11dc034805f038e375482241c780d601942b28292835b0dd4006834706d6030405a8063272215ec222406586ea0dc4006834706d601940c8c0691fee15ec3d1406580d20d1c1b5806526d2051e149837506e2003402f904502ee018485c9109080a0d1c02a801f002a139c0898283211e078c29780690daa1b140af81690c7241ac7db8e5b21de01cc10a823b0eb5019606080b5272a1112006c36b00460054006833d028e01940c885db00d64dac43c4191868e0f4c356836b002a008c006833b08f2051c149805f1d3612440d64065852614e4031805f068e0dac0118015001a0cec23684bf0cc211e419e85b1051500361e98347052614e41b5806300be003423c86ad09fe0194332865b097d01961b583d3068e127c006c19100ca003421d8eac801b0d1c1498147032201940e3849102ee14b420280610856072c2d383df07ae3f6c7f2900700ee0bcc00645a78af63d720e5c405076614b40e38177085610ec0e58fe488571c547ef41c78a5a1c541b5805f0d523f2a032c1910e2a051c1b583110526017c03284911d361e8c7e5406583221c541498147080a0dac188806100be10ac3d18fcb1fb605dc2d38f5d07ca0f5c1f3900705e638ac7f28077001b08ec0f280cf00aa4a0c032927f1fae0d4c00681c724b9169e38a836b06221e8c1d980350192072c7f280611fb602fc05a805504d618cc104900d048602aa0e5c0c9006a01847ed8055002a00840f2823b039602ac7e982090b6206f2215c40500be3ab474d85a707960f7c0bb8eab1d0a018474f80550c6219047598ea1255649fc9a041918526051c20283d3068e0dac1ba842b066206442aa91988323169c198819100be3a6c0bb871507660dac02a86df019a3a141f291990afa49422d3c07100ee3a141eb8eaa8857051c1ba83d3068e0a4c02f8e9b09220dac0118015067e1ab40d6c4c126d2139c4b2813d0e3a209c3504147852602d40318e4b0b4e3ffc0a380631d523f8c02f8fc902ee0fec06880611fb20dac02a8023002a3eec941870f0e5e1ecc0d6833d076610aa0d6c59b0b623f4401c81e3030e06b27f1c06100c63f6411d82431fc618cc8024fbb8182018c03880771eb24d147fe45a780c61d241e9834706d6008c00a84790676127e24f86d50b4d3abe0f991529d4f018c02f86690cba12fa725c34706d64da42b980630e921aa22d3d2d90d56127a1e9c2fb07a637542d346a9a70a392a353c57b1031169e1a380630b4e11e47518fe906ea3faa2d3c2fb068e0dac35385a71fd51a9e353836b05f60d1c1ba85a71d451a9e17d834706d6018c7f485a78046005419d849f0afa1a9c28143d385f60dac1a380630d8211d42d383d321423fa22d3c2fb08ea1b048508ea287a70bec361836b004600541a3847506761b049c383d307b60a4c29c806300be0dd481c911520ce12442848da9050a254c3368661097d0d261a48f1506fa441a1a4c37706de3c4a1a3c34706d6008c00f8015069214b4297852b0676169c08986a892ab19f48a545a7803e005408980630b4e3aa41be8ff28b4f0ddc1b78ea686930d241a382930a720a741b580c1016a11141ed85a726da1aa60318eaf20020dc47fc45a7868e1af4361836b0692030405a84450d82466a1a4c3470b4e0d2422dc0b502d605f21a4c01f002a14bc2958112868f0a4c29c829d00c2017c1a4900908b6169c1a38955080a1aa47878f3f1d8a3be4069823b0922212c141933d1dd20e740c381e103920a3c90e8f248d53255429c829d06d612249b6829d0d5125560318539053a017c79a8f371d82156424589550d53160435484e512c90d1e22d8539053a018c02f834720163eec1bf904921e2122c89a4fbb80c6402c02f913d21e6) (ReplayFast.packedGroup 6 0x249e0ca81dc8dc719b415b40a981521b8a466c18d25e522264ae82cd05a227ca43fc2cd05a227d2425c519109521ee18c928c9097149c2928a16903314ac23f47c78d2e1a541b247a386320c5c54e478d9a920c6469047878952485a39cc21f0b62065c0de472f8a3a481a37dc59700611b7e17e8de08d4f0bbc1da839e8c7b172c9a445a7833a233207dc0fb243115e620a854e8adb03cc3ae449781b605ec0c1826b08ef14bc22dc6d524cd0f96139933a87a703ac150812485eb013404c425f86f20f0402080cd07f20bb412f934f0f1a49fc3c387b10636135c213425f86f20f0402080cd098a132c18d91ad084d072e039805d091205d439c934e8323181c2ce40858cf61614996869c807b16f49a6400d818202d402f836b010a003438f803d03220ddc1b88375208e413c9c281cb0f8e11120e5c03d001a02141b5819106ee017c1ba904f06e2411c9c2871f230d064602f871f06d63b141b9836f1d863afc9c281cb0322097c14e8ec709120bd4930896485eb017c2728ec484bf017c38f856c807b4da4006803d0ae615e402f871f1ba500f6006808506d600f49c28085001a00f402f836b03221c7c906404384e60a2a01ec05f08b60dc41ba9044801f14c4241400d801a04bc1f28043001a00f42d3857b010a0f94021800d007a169c2b5825f0aea15f488b86c52706003a12fcf3106da3d02007c00d010a00f402183e50c7a169c2ba857d01fe1a9c356911706d61b1400786610d260a2c2d785ee801f0214202817707ca0bd402a863904be08ec36f847700e2032c24b87950c5602141f282f502ee00340718405007a010c2d386a7090e4974148856b1d4e1ab4260806300c201541e985d90b7a4aac4c98db7001d1b7e05a801522bd18f62d38575222e18f2353c6ad222e0dac27f852b0af615ac353836d1e62124431e895306da030405a8023002a24ac1d58f2b0776142423b8ed102c2026a353c56b0182008c00f8f411e5a12444a9863d12560eac79e8509077e3b5c23b816102a118f630786348b4f1ab41b5850101fe0dac05a86ad0a061144241853302f9127e28c844b08c90f969b4836b008606442be9385222e1b121f0d1fd0d41053e0a79299256d0f4e7a1836d1e650bd6030849f1de5010e006812f0085072e43f80c100c6017c9c94043801a04c402141ad8fc21dfa021c78b010a003407f80b500863cbc1b68f3f030605ec2bf85770ade121414e8f45092224fc1898317125625643099176828f18dc8c34043816a060c1b58191270a1e2c906403d801a00f4021812f02623c62021c03d010a017c75d8377207500f6006808500be00f475d83750c5a4d9201ec00d010a02d40978043007a124478d80458ad6060a021c2fb010a0dac789836d0d4e3c5a01ec00d025e18b478b9113001a04bc0218e9100e200f40308eef098203fc042836b016a0154011801507f203342d88da9067a0ecc9b4817b0ad64bd427a81551e3623a44b2808702ee1a8437c88270f3a1e0411d82e680870bec1b580b5028d00f6006812f05f60dac05a803d008a010c7488f131dbe051e0a38d9f0d8a15f40c14147804600541f283d2810b02140068147025e018c02f8135209502161b585a7001a051c17a803700c61d2402f81cb035a04bc033902f207a017c031806120461d240e59019030e08ec05a8023002a48740bd828f02aa072439992a7010a3dbc1f085ad07ce0cf2042c2150109072e01180151b5216c423a833d0c1e072a2d3c147001a169c097806300be410c82445a78c6e18f42d3462d8af64da22d3c0630e920dac06080b50d8a461c222853502f90bd631c85a700c61d24320863f05ea4da42ba892685eb0dac060806300460054805862d06220cf42d885db07560bd40f1888910e221ec1cd8df906fe44ea316c62d06fe0df4894462da2560dec89e45a780c61d2471580b50a6a36821f0c6c726d10f4e23a833a868f0f846ea41ad9fc2018c83981e32101051e006814726d2018c02f8ec101c606b479b82930e9214bc2bd857d0ad63cd479c834710960f4c4938f0887a7018c02f8ec102ee0fec0308ef5017e08ec069925d051e0b7c790434780c606b479b857b00be3b042b58f3902ee3cd41fd857d01c60a4c297874909ce0d1c769807307a6249c78480d324ba379c79043d380c601849c58ef4868f018c79a815500c23bd43a4836b00aa058474a86c500e200f406693731e5237cc31c86f91e1208ec3ce4293816a05ea0d6c06300be04c4760414780c6017c7608487028e3cdc2458eb11e71064601180150a5642220a3c063028e3cd49b4805f1d823c543a4811f023a15d42be856b1e721ab4362861107f601840318ef5035a064411d82431e1218b479d4191868e01840318ef5017e01540109283252a06441494347817e018c01080750527080478041ad816a018c00a80cd1b1e3a520c8c18d047e0dac0e885b70c1a17ba0a3d36900c6017c760856f0af63ce42458f3680cb19a4241400d86d6018c1498347001a01940a383d30b4e06b43a481911d5106b61b581ad018202d422286ad03221aa628185010a62114424145a787a60194006829300c6018402f8055002a0bec7518f151dde3aec789840502ee124417686310c82443478185bd06a61e5424b8df71d210f4e032800d00c60f4c78a8f1306da3c5a1e9c065001a))))) (q (q (q (ReplayFast.packedGroup 6 0x105c86c874a8f9f1f3c2fa487b8e321df23f6c87b0f691e6e3f6879b070542268449094a7c72c640d58a929ffb19cc7fe53e19e8216929efc0ff0982119a9eec4e1099632fa9edc53927394f6626d84c5199d4f5e99a846aa7ab138466553d388ae45e29e8c0f702514c2698487b6a79f0b4c94753cd882a0eb29e5c4570cdd4f261cb831107d14f1e15e91f8a78b471428653c3821606ec14551d58626108c26991d5093d1f363e687bb093d4f069dd804d02e14efe3408cd2a6c309749b053b3882a0eaa89cc6d70f0a0c723ded13927650f16225839b09a60c4c2118465078a1ea43de51138626444a9dec313093d2cde59b860b0c062d3a59bccfd0c0a2cda9ddc1712773035404e53b7889645929dac01b005e0cea9d9d3b30a42145c67a53b399ee146c69849918b1e26429c9d3930c06181459c52cf88964b3a9d8d3b10c06181459d53b19a2e182c5b353afa35612d29d6c4d709b6339a8c1c73723054eae28f85191add4ea663d84df18ad4e9e28f851919214e9628b8d38a747140423e53a189962d629cfc4cb1aa9391e26884e5199d01ee03d8e46a73719fc33e8b8ea73346ac09284bea72f05c406a81829fc73f8c1f85395a72a180c3028b42a72b2dcc3058d22a7272d843058d10a7231834936535fa6be1b2a9c5c44708f94e2622884eb08f94e1e09f85109fd311347f453858a3e145c69b53838a7e47ba9bec2ff075d3dbe2288f6ea6e7012404c536d8a42145c688536b8a46145c5205365949a18244e14fdf8a7a3f7a7b7c4eb1edd4d3e9a7851b0a2e34629a7cd6f0a42344a430c86102b94d3634a85970cdd4d166ba85171b014d062a2853d1ab94cee99d8d6f0a3a292a99dc5170a46290a99cc06b02794c6e334865f26354cce298809306660fca996c517134d4c964fb851713f14c6e0ea85d8a61715146ab53078622481a97fd16f22954be6028833ca5ef32842918a00a5e719c497652e78d2619ba95bc6010c0a270289bc601226d47c639591f0a5473b0c2ab91e7a3ce0b92522ca450a42148c50d4d159a2a31b429489f89a2b148429189f0948b34542948a44a533014c0278482a51f09748bd528d9a6a146c67d52318c36428491892a8a4d3180c3008cf8a46b2d1c28b8b48a45748ac28b851d144948ae69885231445487e92584fea42f186412c8644a40f18049519322a40718243f151c7a60e1fb28cdc527233546b628c85251a19469e1698ec2a107420c1d6519d8a32147c6b6519b8a32147c51d51998fd21df28c2c053067d457e30d86810d91444e2259112a2870c648a75141835645c289dc4391c1544e628c85250a3e342a884c6d50a5a442289bc6051639441e2969106a03340643f651358a4a203a897c5850cf645c2893c695056d44563c0881ea22719d4934471d8f821c7409e510d862202041f951098876487a883c43b0b0143d6349835b09691eae1e487ab0b4543ce33d869ca1b7186432250d986164ce2863c5e10bda33a2844c6012111420e06180b9210542862c4861b0be921ee3f4887aa12b42543048607168142565b6860b1a39422630286031679420e135900aa10345ac10d50738b6a17a419d506b801a22ca833c04b0135413e12c822ea097180c3008d14a087180c3008d1ea07b45bc350502f8c06180450d50198f7e11aa806d14f24250c361868598a017102c20b8644a013102c1d55005810208d2800c60701093ffe33c86811b113ff62c386011ff346842cf4ff784ae19127fac5870c024cca7f9c6930bb13fa62a2850a9fcb1a0c2a292a09fc71d2c20583f29fc3139467047df8fbe15727efc53f1a9d3f6e2988333234d3f5e00689229fa7003446e4fd1805600b410380c30e9506b60d682e89f970cac7054fb580463ed27e4c45700613eee8fe914a9cdf18047374fb98842382a7dbc6850d953ed6060874a9f3b0c343a54f838a6a207441287b90fc246127b7c68f09693d0e8e38e6c9e831efc3f64ec1805e1d2a6d4cec110811ffe33c8da90ffd3cf60f085c09e7703340554f338a7a14fc6924f3188964c6a795c4590cdd3c6e2a28d589e171164091924a9e03361c29e8d7a9dff034c0374ee58202371a76bc021017e081a769d1b50d413b46901914a8bfb162430d85fc9d8f10dc27c85809d8745848ab4ec19b261d0a75fc7e324993ace33c91709d6348d411a4855801a2152756c00d12213aa63398ea89d57186c6214de99bd21b2a754c6010b0e48aa6dac0d11b693a9e271933692ff1a144bf4ea1882e1d2a0e5c40503953a7e7ce8f82905305dc414487b8c0221ea397c2d10e5d3a6e06d8182838f00fc0e34e918c024c921f1c0d907c539c61248dc88a2711342894e138a2e39c2415c2411055157e28b855e9c1b14ac97f429f833e0a7a39cc0530e711a9e1fb86a69c1714d49c44e018c024a32405c0c9101537fe034919c9be701cc03b8e0d2356382c03a8e011bba37fc9778e130cc6196c6f94e5b8da64c2a453c60b114d37460248dd09bf30f641128df9013a006c00e820101860eaa725c5bd015137e605b80b9040200bc1d54df79bee3b940f290829bef07840f18f0a9be716f42ec815a9bcf106424e8e649ba701cc03b84470a2225a26dbc4f30b0136a66c9869c9b4313d43574d8f89d211f24aec1ab0c12252a4acc24703bd24ae0f5894b0fce1cfa14fc29f03b9) (ReplayFast.packedGroup 6 0x29e37780a7041e02929c9c56903e94bb60cb82049fdb3c647f6812f207545b60f9916ca29319c429e93932292519c16792eca93302dc06184450c89519e5a38b2b28ce2ce29dec2ff00613aae32284210ac22cee9d88b3b1d55451e8a38c0909b230928a3c4d529492cee33886a125da20743dc82cf16922cec59693bd16b53aae60b8c371d56451c6225149982a30f46038c3b0846186c8a45483875e164417f85b4a7a7006c0179072a7732b040e28d3ca653093c103409196862d8c5a8948301210f1656483c515d115a63778568a3ab0c2c1d5408d8c1a52640468533021e120c242866508a248342805113824e0ada41dcb6905a620ea231c463057120ee3de8d1919ce35046b7860b2225118ea4f93d28123475459a408da9321834048808d241a198c33385b5278606cc9948205014a118c25ec28305f5118e3ab87470e2a12f43c5837908c6300c66481f3164d12f63ab87470a5e15540bc856b09fe027441d848707660fa41cb87a505da0db41a684bd08494e365b0861b16bd4ca621d9144a523094c0ed462984ae18a2415c41906c50236046882b009602449dc482b9056526403c860d0b6a19ac46ec59327862372878c273056143be1668d90857309cc99442b185720ac2415c0911056023604681829e1b140c3c5482b803a4ee20fdcf0d21de0dc48784091a932176c3068209012e52b4048852f0daa483433185b5075e088c11394970e9a04b4052864503ea37b416d9259047238ec2f9828f1bde1d240c6882b252207ea048d4ad012201e49c6866b0b2606dc46ec28b020a2374018538d8c1a52649c654ada93218342c8938ca9571b04805d00b07590f1656b8aad078a2aeaa54c00d1dbe21ba820cb9f174a13545d64ff1a0823fc29add17929364d6aa53c695292219ba9adc105050d4d2e623853f18693c0e17e934a9dbf3c0c76f935b20dd391e2718e46a94b137c60150d7a1d6422c10590d6a9470adca50c0f70cdd527e34b8f2aa93b041401854998b625262a4dc27504ee00c2a4cc16928e9521e1939486a92309e4a4854978c5e522c3625495894e126c3375493a8aa4eb2a41cb690a7a2d8a781d4831e05524613d8030a91f0034437548d84aa076aa45d2110259522626e84e31985521e0879484a7ab148421185609e6714fc6aa4d319e6634c29d6d3ad27aa3502a42d31d051609d40184b979732186c5cb4eab9d5631121e2c6030789520e0f381e11ddd52061668ec2a8ff043c14648dd801a3f5c48d88dd1182517e1668ea6a8b7517ca2d547d8d2e116413d866ea8f714cc8aa8031020e11fa906c52f241951b63de946d194151d6146828b04e60afa982c1b7046937a604b930485930b346f482c8a7534ea46328c8309a632829d4d3a909b2135462e546da8ea51b2820d47b208134c669385451a6151ee0978f24a7bb135c9ee4f03a1364d6c781547780a251dc19d547982da1b12a3bc273060151d664c853d194151ce3b38840a8e314bc93040ef81de03c433754358cf250d2a37c5351ca946ce13781c5236551b663a8c9919064754632546b81ea12eaa33c42328cd51a656e81c51b09519e18984d322654e360db85b49b5336a49c64c7798ee136ca334c7798ee133c62b545ba8b6320aa2fc4dd28bd517626e945ca8cf131462c5465802a008c03183410729518e33c9206a8c319e4339920708c23afaa28c4dd28a1517e2688c76a8bb13446924d2f9a5e136c2628cd49cc339848c9545b898a323aa2cc6d323f5515e1f78e619cc20e9c367545589ba1394593545389ba1394664545189a234b21e7c3cf0d8934be69784cf1995513e09284baa89b161c990544b8a5e0ca421b920f090a114ca2586bf02d20fcaa25c52f0b0205a436783eaa893003444b544783e2511a8a3c39b228d511e1cb85faa88b0bf41b245f58b0e17d2a21c5ed057d510608793fca37315148dc52f18cf24bc2a1fc1a9286d46e622691b8a87b0c440424fe186323f82a1dc52f27dd4f169e28814a8734fa410e5437857e0a12a1ac6830d0a2f4aa19c6e10f5d50c605c8552a85f50bc28c851b19fd50be69c85251a253f8618b8cbc885f10f421780c49aaf13446ab8e171fc150b628c8d68a85714cc23f542989a2355a9e6c5890bed4e669e69398a84f146c68b54258d2619bc37dc5950df516ee30783290b75508e2a28b52a7170c449c554218646120aa0fc02f0379493e341811f23c212569278494a83b195c28652f18c0206ac97851418b0e18048a04ed18cf23b4281ed03d0b3d506e28f8abea833120c18885a4a6c30b4c9b054178c024bc2a0ace0107361f948e2850ea82713a4912541180a636faa07c7530ef5503622b859525cd502e304860116e53d067a0849ea8131e0c37c53ff8f724ffa375c6eb0d41053e11c814ea80f034c11e875a8fdb19cc3f654058c1218045a752f1a29645bc97853fb8fce1ee497893fb08cd4ff615f82869b5f0b4c6d7929a8faf0af49fe40b181621f5c2a548678d0611342a288670d993fa61cd8fe895672acc28d8acea8070974560479b80d61e6c987540189d648929ffc319093d24de49b86cca7fb043c14353fb81fe498a9fcc04f05854fde29a93eea7eb0c441f853f385a60ba29f8c51f24694fbe307926ca7db161c2fb53eba3424c8a9f4c7590fdd4f9e28f85171a654f960e285c0a12b)) (q (ReplayFast.packedGroup 6 0x125634184950d9952c629994b0a9cf4bd429584e729cb014423e54e384de0b12974c44d25d1538629984829b1f11446c74e3f887638fa725c4071c95537e064806ca9bb094410354db881a0d9a8f4d1e922a553662988484a9af03742c054d58cea149c3f154d380520cf2a0ac51b282953460d18200a99f172433754cd9c3a054aa64c0192991532e03a80731ee95326016833ca80f0ff410a9406a98f282c29e8a08849b067412681d8a98b03cc09354c388260c141b448358016004441a54c1822e152a9d9c2ff27650a6e02c805b053552fe35f822ea97b03ac094425584aa077aa5dc3f7085152e63c082e6a96f14ac22086d51b6d52d6293810108d51bae22484c30dd548ee08791f88d9319ec30d86c890032004366471d8e3a11aa3eac2d505c9152e2a5814924761f523ebc2730fad52ce29883f2a963455423e48438fee210aa55c4590975527e16887e2a75f1b3c9d7549780a641eaa49cd8b0c0e348aa43c0d308514bae02b92eaa907482c0ee486b80fa01e4116886aa8ef174471a546f80fa0934062546d87fe0bcc1a65467819e01b28dfc683237e4802a2bc39d03a14fb629087e2a79744142de90faa34309bc14b4f15a34206424c2c06100be19ac32e82b692fb149c961491b9dde16f478a48ef84da1b92467c8cf130a00342f6891a919f4f2c4be88ef0cf61a744138781242a233a9e9c6010fce48bc4a5922b035207c4117446f8cde11bc14553cb801a178c48d53958d2a4d5a763c52d1d8d4c8e04b946e8beb18042fa522b8c024fb22ddc5310b75466e8cd922aa4fb180499151af8c2646ba0e3c0cb038d18d6075812687db445c31a43eb87da1b0c1f552038b7a4aac93e81ce924319cc901455b8ab62484366535b8a361ed2976c0512362044a19dc05106754a4e0d485a4a2c3458434e50838a7a478279dc07900fe0fc276bc1231d5712ec41584b89677048c15b4267a922527a048c5190a4a24ba046cc610c36318a01fc60d011a02440db85db04664b0413381b70c1a08d429a83b30466176c104883d210600aca3386410c7e18cc1a183f5082a45dc90c8e5f0f1e1cd4965927b0e161d5c0a98175007e3cea133c08d0c1a02440db82332602099c59d8eab1dae0cdca434b3b811a02440db82670c1a14cc2d48b3b107948f63138206a10714d41f7863b247a04b283cc0b703053cce9a08f331add3cc685281e31e213aae133860d046601f411a85a90c7e2cec94986c484cf183411982350b6a099c2c982069c571a5c9e5483d846608d413382068f9b14fc41e47bd83764d6a1d6c7cd1e6102462ed8090814f09cc4ca4091875a1304048860d014e043c912847f0cca483483c8fd7001a246c2648916814f0eb42608091011a18340538eab0daa10eca2b8580814f0eb4046860d014e4e549d640a7875a0244046860d0f7a1b5490680692106514c715948b025a1d3438592ed1bda49c42f980a71df91ef63de83aca78707cc1e347bda7521ef4338949309ba0b4c75f860b19ef138c67b53bd83e6085a9d0d3a116d10eb630683ad011a4e56906812d24e24e321c0c06b07014e360fa80a70e1538ae3068e2b0ad2483296fc60b0a4a4a3a1d6c3ad26d2176c83cc60d0122043c03d90791f66023496f8170a0f3120c3349078a5bf0cdca4381b326b645e48aa947b01e60afc28081430d2e0d8c2a784bea0f33ecc24185b508aa45e27d9c32708a6120a795d15d0c8e1b32786c60b0c0a3072728c6510d9920ee09686c4875b176c1d643c58d263caa1d6c091011a183441d8f0d075a0f1496f483b875a4b7c9c683250122023430685b110760fbc3208fb290771d2c0618e190a06080c7c243c5a0f24e54a36883b1d360f1412e85031ca24f3a9c6c08d075a4b7c2d885a91676081474d85031f094b7e5878b2316e62dc4340861b22931b2c87bc84721a31e0490a508ba46e060a83cd0791a82148467f50798a3e149468c4b3b8c1a4f4a46ed21902e10eb604680910a0618341d688dd0b620fc42ed94970d4220943f0878b1baa1ef459d91490ab923761d694ab0122023430688dd07de3ece2b48dd491bb176ca55808d0c1a2374335827504e616d410282db06224e3474fce9f219e3e4c10a907891bb18342ed94ab011a4f0c281828b050a0afc2b48fb30b6a164446e8fbd8166060a7d9c0ff062251dc34b86a1103a1ee43de938d0a9a11ac6988fbc9e1b0fcc7868dd4875b0eb4048808d0c1a140c3c58dd507e60bfc0a1874a875b0234048908b075e00b428183ad01860b747d9508b8c1a520a83dc07f27793ece880921925bd3e9e84590eb042a3eca7c2cf8521a23e9c10890849f0b3e1410582151f313e167c2820f20f53ef684b8fbd042a43da9c6c6a11036457440e87b9273a52c45af938d255152c624f853d169115a60fa812d0ad21cd2a57c40f0aa152b624f8918a95702443068e2ba4e204b471554a5816602ec13554678c1a19043a583ad064a0fca048c5330a5e3aac048507383e60b12755d3a9275a1d0c41387812926137440f8ac109be2a7a048ceab0a5e14d4299851528ce4e54a36883b078a024412e90730a063942755c5db0d821454299852f0a6a519c30694ab0d4220943f085031d564d1c0c154678a5e3a6a839c5330a5e14d428a93cf28d93ea686e8fa9042a421a46ec60d11ba41ca938d23724e1) (q (ReplayFast.packedGroup 6 0x3d7c24380590e1a0e742db83591d0a3d4c2e886ad1e9a140427f88cd039e07342ba84551e9e07947a584830e723d4207cce8501f23d74959801124ed03e6016835706c203e47b0843f1d0903e6a9f802d06ae0d8c2db836108b2121c0088f47046e03846e2817707f6497403980071e923d3407c84ae8007000c03644a183ca519c001c003039110fe0088369893a49da1abc0111d0a0e3c93b40118bae00447b180a384ae3d52008c5d700223d4401ec2491ea900460088f4d1ea603d407b802b05520d5c0ee40118d9e54d41b48f6108123a14051805b01e63d240398237250649fc386839d09423d642de803d087e00441478353090e04aa250c0a301e63d2403982370bae030c07b80f5005a37141e4836b10650f2662792eb0b6e00eca9e4369805a0da41fe84071eba3d64258954686d354d474280a300b603cc7a48073046e4a0c2eb80c3005a0da47ac85bd079210fc1bb828f1b7a3d7a1b4c4b106d20d842db836b189d028e2eb80c3016e03cc7a480f701ea08dc016801f004a028c0ba8f611eaa37f473882531ec63a147a88f4d03ca1b9c7ac8e4b06ee3d7c25085528dcf371425891a506d1175e7aa82e1054a3d4a2e9cea11eb5152600f8025018e54fc06284111eb912be2e985d70cdd0d5e6e2812b0d26533a090c1210f2251b211bc2371ea909069408540833f049c7a34197832e37142578f61033e06847b58f5f0ab23d8c0ce8f4f005e09041b1947706d63d5c8d583fd08423d6c80395430be60bbca8e42419ec63d3c12080752a7e104c1ab8f5b0be63a142ac83fd00ae0dfc66e842d0a921b9a0cbc02f06d2530ca79836507ea10647ad8f631ec2065c7a6819d1e9e17cc1c783891ebe3a147ab92850ab20bbca8e882e832f10647b083f506d60e3c1c48f5f1d0a3d5c942855905de00ec4178db50f5e078c3708f4b0742065c2f98f4eaa8f0e346f0531b84f24c6c9a65545880e16f41a7546783ca519aaa1d53f08423d6c80383f7084d55067aa82491b8a125a105c07504161d6aa9fc0d11d0954f671a8f56aa770db470a55398c623d8a8f4c2cd23d154de0d18206aa6b033c74255338ba2076aa98c52b0905100e203840907fa100c7ac8f611eba3d6c1c594f4aa5f0a3c0ec54f388360da29b3c0db0c8500261fb82ef0741001e003800926cd4d5612983cb1e991c5e03a818d0d9e4d520e8c1d10e2e4cfa0a7c14f1e8d528607a94a0a50f04947a34807890e12444034dc382ee05d46e1513f86ea0ddc7ae85671ebd39e61808e789b873d1c72c8f4884c73d440f380d3047a4b04131820b1e9d002e005842c900f04a47a347a981a201b22a0c0d308590d461ba8e84829f0aa47a9400b86ea101c406928706a2002c7ad8541029e3d823a7c2410e9d105620a94f28f4f0a8c7a9476b80ea44fa367c1e51d090f2e17b8e84879316f4203927f252a0d3c008803c85ef034c12181e506ea392a132c3cb1ead000600080090ed5083616e8f54829f034c1fc814f069e49fc3d8842d0aaa15e20a7c2eb0d9d002e002800b047a034c1fc805d0e1e01bc3d98807085a053c31185b70b7a3d34069823d1eaa094c74292b125d6079c7a5414f8a420bcc17682f70022002c06983f900ba370c30183c90f4e1ea43f8880f0bf6083413282cd029d54b614782db1ea944ce2de82ed080e0d4a79fc3890c793cbe79f8f2f06ea44ca79fc36d06e23cfa9d6d3ad29131394a44552b850a47e40278112a9f71144a7d552989ba138c69d4f6b8946126433744af895212bc9054f678b0a170a108cf670422082c7b54f679ece083c80b5527a922491aa92c6970971548e29a83e8a00f548c80383bf1eb9548e1e083b51eb554862ea8496aa3f17642f7434180a60d02a8ec7af0dc20e82a5dc3b5297510a63818428aa370bfc19f55198aee20e2a8bc1db0575545616a82cd13b94efe34193be8abb181c59241ad835a1572a89c2d305aa26da47ec8fd093d54463838218aa1f1124261846692d7184c4b5550d8896470e08084669c3f455c8e19152917b1b5445e496b8a620cc479d4931865a363a497c96b1262145c497496b8a3614844b5494380f201f470f492989e62062048c0911286146c49447cf8736180c3e7850a9feb19cc7fa52dd8c2e45da7f3c12f1fcd01ee05981830a5e01ea77ec0bb05b93a2603c807d25b913de27b8efd1d12082c7474efd841e084476e4edb88f20cfa27bce8d1db6085477e42cb89ee0b2aa85c661050954261a18e3b07dd49b6308926c80cb14c41988065235d541e30185290fc54bfe97f927ca84f509c28e851913c1509e4f2852718454db69b68c370a4627929b6c51d0a2e279a992d3250a4614746484d6da6da509c6b655058466035c04d536ba6d6292428e8d6caa070b5c29187e2aa030c6493e516fa2de16820e6c18703c60732227c6ed0ff1004e22780128f0b48cc3c24e5d819a51b41dd8e5ca9ff161496d53eb8c024faa8b0c67f22c153f634a82baa9f712fc25c84e926914f9634493e4a09f0b348a982e303e2413a045c08b046953e6166917aa8d751aca2754f783564d8aa7ac49d0f3d53ce185874aa9e30adca51932b024d4ef616793bca9df453c8d44dcb8036372aa76c275050953ae298833108f9099e1338030a5a319fc8d092d10e8546860e291a0a57b51e41f38615257953a635d822f0ad1) (ReplayFast.packedGroup 6 0x455419194e0828f4eac9d28d4081f3036404c40938a66024c19983f0815b185c6f440a38cd61974159404584ae0312008c3d726f900161fd80cd077614240a487230e42187437f839f000a021a005c3d1228a007480440019eaa48dc0004007832a39e2000c0ad1d0a00047a381771ec2011493b400180020042001c2fd06c1000605680031eb23a140008f4702ee0da47b04001800e3d7400080031eb2002c7a6820b1d0a12942588f5f1ec20dfc2ac80f90f62028a056c0ad1e9e397c7aa40ad800e3d7400080031eb2082c0058f4d04763a140f2953500ae01d43b592830b6e1bcc01e8f5705fa02b41b180c31b763d52056ce850416002c7a681e5000e3d74379803d1eae000c7ac836b070e03e201ec03b06f61ea2003c63100063d6420680631d0a082c0058f4d03ca00f47aa91e31e9e001c3d0929504960e62003c0ad00063d64206814f0b6e0d8c17580071eb63d8c0318f5523c63d3c2f980011b8a0e841d981471bbd053e0038f5b1ec6000c7ac840d00c63d548f18f4f0be6002c7a68001041608ec74281e51c1244b201ec0031eb2103400080630416002c7a6823b1d0a0794a9a803d0ed6073201ec20b00163d3411d9535000e3d6c03b8e850002000c7ac840d03ca0f242db803d029d02b60018196800f3d540018f59060a103400080631d0a082c0058f4d03ca54d48f18f4f071a551c1a185b722fa44b438b8f57247e00ec378946706fa3d7c25294f51e8e05dc7b040019d0a001c93b80031eb2018c2018f6300023d841fd84011eba3d6c1c5925f0c4e0d0a000c4031ec6000c7ac8de7093a3d5c0008f5d071602a62e592a480033a1401d80ad00063d64105800b1e9a07941fb837b0f523d6c37880012985001e0018f59000e049c2588f6107f61024a9c8f5c8007001c00180ad0339000e003819f051e4a1c1068e850416002c7a681e50476000c7ae82372a6a02a40bb8f61227e060a125c28f000e046c943419f841a000c7ae8e85041654d40058f4d0476079411b86311ec602a41b88f57033e480c8be8f5a833f001c243811d033d0836003819d833a383c10642378b7a54e2106c23707fe10147ad820d1ec108de0018f5d0416002c7a6823b2a6a0d4ca9c420d80063d742078e85041a0dac1b8913f04ca1112106c0031eba082c0058f4d04763a140f295351c9654e20cec0031eba54e4742820b00163d347a380031eba08ec0f295351c96101c1a98377090e12447af8f610ace52ba001c00b1e9a3a1410581e504760fe4a9a8375015216dc17b8f63068a000c3148f5480170d5c0054197871a3d62019c27d1cf1002e030820b1d0a002c7ae925f1eb6065c7ac82370065065e0058f5d00c2103406280290ba20e3471d403380163d7403080331ec2103ca3780c51e9e18c4106403380163d74742803306ee053e9598f5e80670ffc03b800b1eba082ca9a8e850c623d8c11e814f24a64bac2db803925623d2a005c20b1d0a065c7ac819d0b6e17347b1823d001600cc11bc1e71e963d4c3b68f54806754d474281d90066001401d8039101a3d5c7a587930b6206543af92c90379002e1fc8e8506ea54d437886f724661ecc005419d832e3d6410582591d0a4ac47a5803903ce076437a875f04c6076c0ce932e832f17440cb85d108364cba106cf630be62232105d5411ea107661ba87a8839f38b43d440afa416076a008c007024d000e7ac8f4d04760174a9f83f5000e0f2c7b18417083a3d6c7b0807705e60d44008870d0f3a4a0c1ce86f124fe0d34403828f00063a12008c00702ee3d1c0088e8528da1e4c3ca839d0dee02bc001419d9ec610747b0805d2a7e0fd40ca819d1e963d3c11c820b029f370c0bb814e832f065ca9940f98476001c3799295094249dc057c28f0249028ea9a842c8003079411d953500ae16dc00081cf0f3900f61bb837d1eb20e147ab401f85fa3cfa008ce0f000f03e47ac8007080a0fe47b091811eb9001e106800703b23d3407c8f5901463d8c2de8f550492093c7a88f4f0d9e4d548968f5d0e761e5495591331eb645f47ab400781f23d640088f47091a3d7c24381d91e9a001c7b0801f004a15ac01e8e851ec608dc0578f5d05ee3d440a18dc8846f030c957403d883a4aba003c02b000e3d347aa82532a5e001c7a68f5504a600447a3817701f23d64248823701c200f492e80751bba3d3a01ec02b06b216dc0ed4007800e104c7aa40078bae3d4407c8f5904963d8c2de803d00223d1c0bb8491046e03841ac800724b9104e2eb8f51007a38f2125c5d71ea200447a3817701f23d64248823701c2092c2a485d324ba0a3c20945d3805a174a2ebc5d71d090d4e2de86cf06a5175ea9a80111e8e05dc07c8f59092208dc01681e506a616f47b185d70ba701dc2e945d780223d1c11b81771ea603e47ac849101c2497493b828f1bc90d4e734883506a510fe20e855288270b7c7aa440b80d607ba1acc0f91eb200447a380e1003e0094063953f018a3d74207840b1ec220a47ad435784a63d520ecc02b1eaa094c3d381d8839f0ff42e58f62839b3d548f18f4e81f354b40088f4700b208dc070802d01f20fd420c8413081a3d847ad8f5d02ee01dca9f870f24ba1ecc243848b1ebe07341b2836b070e52ec7ab41cd81f210647b080111e8e0fd40bb840d1eba54fc070823708263d6c03b925d0916)))) (q (q (ReplayFast.packedGroup 6 0x4736340853d0d9937166e282e49c5338a48d951b99b224b548d951a18ce64faa8c1c76f0f960b1c32b9162a2fb138499c4cd79416147466b516b85fa20aa8b3d1f10e5d451600b94d29fef14f47684e518fa61f443ba88451ca13f1607f92f49d4b3a940998fc484930b741248ff69ff70b94932874281fb048c07e4dc190563fea406c1450a3a20326d6c0bb29223702200c0530b6236b2058c0730a1210040584dc18d2e3704a93514388a2229289fd4d702f544f62e38e34a273148c6d2513381fa1bea728ce511a5d44b68ae92a8a25719ac3454cf789ba33da065c6011a7d02ae06580aaa25331fc30d8c80a22b1984333866d2a6d124e22685450925443e29891cc9db7181c76d441181ba1042883c5192a1939ee3408e7aa1ab18149de509d8a364ba2840c3fd290d41fe279944a80130ed40044f3f8a563cfa838c3f92a7540ce2989420a05348e49c642cb8a620b2a71fc60f1c7d409e01a94de9d8f1b4c76346f782d21bda810c0712995406e22894e6a02b1804a3043e58d2e0f9273fc6751cfd401e13d94a29fdb184441e47ed8c0e1fb23d5c6070f550fb69b4857507d93fae34191b89f93138c9cf4d2f859a0b1a65fccbf1a5d3f0e2aa93f09e6b14649674f2f84f24d32796c2fd060e120a666cccd0a7e335a36fc79f0dbe0fba794c0d51cc51b8e02791ea84a3094473e43738cbe1b8a1abc3571e5e0ddc1b9836f1e590d5e1ab8f2906fa0de479a4f29a2520dfc794435786ae44aa7d7d381221d043608681070df53da636a910684a7094c0ef4f63a4c616927b0c52106321354a774ed389c63b4c8f74f5fa4ca2ad21e9c4eb07a625ca2adc53f0ab53d763088e449eb71d9c14b4f598a7e3a8a2c6c5850b1a44e27abc38f0c791c76080871c9eab14fc9504f538a66363a1e8c3d112b93d4601f85ee9e9f135c9bf41a783aa069a7a6c52b07a53d2e32a82969e9309bc8e74f478d064ab49ae86cc9e7f13d423f4f378a3a05149e24edb8a4a450a762c35b0d26114425a4ebf8ce23afa75dc58527c910462088044900320044524c4f989e456a751d1e126ba1f521abc35722793a863f387b90b3e1ac49724e85a1aa3ebc10790e49d0318043048b209cf7162498a4e7185ae020c294916b043939a633986751989392e2cb82069bd306dca3a4d278bd200fa65fc4e509a2137465f4b2ba7ba4f6466184cf1a4d1cc603a87308f4f014476d42118f4e08447b44801a30616023b0c58f25cd1b3e25d80eb289d119e71e84668d170ad415b8253015d119e5958aef08ce297459386ad0bc22cc40e2868b165252f4262811f20363b1481381e712b240ca345c5e7165e1784598858515de1a245958a5d038a119c35686a5164e37a444d88970d16006c015802f0f420cfc3b081df0342030c129812506c61b3c25b8afd088e14e413788008ec337bc9fb8b2506323bcc85d8133024a4082345caef14ba178459881c508ce1ab4352827f1136225c0ee8def0d16041408580310e2e3904a27468b9656119c352827f0bce2bbc52e85e1166207146f7875f165e2c9c0bf87950ace47045928e4b063241c40f38ef288cf0a145958a5d08ce2ca417d868f0bce2cbc5938e5b165a147c2f08afd1bd219b4a418edf04b22ccc588860129f1119e5778afd04de1b445958b2701fe37a4224868b050a199c33086af0982179c2f08b2f166216143b086590fd61efc2488467164a14549f74e4b85b6427478281e320fd38f615e8e369657043c4db80ff0da2383c27a91fb15de2cac57e8e2d828a0b443978e811b21383e087817e9c130a1433086ae88e3199423886c49bd319cc59786710bce2cd26f2c58509210f4e228922508fa014419e802d06060bf425d875d024a0f4c096932a88c709cc2314dc5a3ae0a5a6e1c26f102136f63fa93e49b771a84627d0d1104d2ad627186a093b7186c9e648cd903e2a0a446c2730cdd20d614182b684ab173412a480da3fe20fc3b787cb283a0b1a403c807136a0b344d9480785a60b3c4ed47c585ae0b5458d47b385ae0b4458747918cea39ea39dc73b0f222ad23d3c0810422405410a90288f4739041b047a1803600ac0894795816e05ea3c8d2bb0e760c4c553476b8216041437d475f80a2380a39dc7a32575027e06a809e8e731004939472383b20fe49ba4721809e012c0b8471781e23f22227d1a1089e4f92387c6d112e51c368cf81b704c91bfe16891f70e5d1bde06a86f58092026a373ce4106c90d46361835124d60a2a367d49b025a19ba30ec60b0c0e2d72286c5170a7a1f1428645f3805600640de45d7a872167a2e9c53127dd159e30786d522cd152630386011a211286a4d828a89230c640c843338666003a209c6c107e5103e085828a880709cc1429247036a048c01843ff85ca1e0429486b687eb06ac304859f07a344543f743cb97ea0b444fb43c985aa0b344f243a18a4e28221cec43723150e6681c8feb025e3c5a1b4cd510a7e35aa1accfed06b23f0c09a8eba86b304cc0988ea286af3cbc1bd8f36800f0184003435388a253aa1a8c327066e11eca42434d85ae182c041852921010bde19494d884cb18542da42638c024fea125c26f023e1344969423783e609bc16782c4841b0a2c105c31125250736188913a833f14cc9d1419d88920c642928464832f0b4c490414f836a044414541498062) (ReplayFast.packedGroup 6 0x22140ce84c10b660014060881b103a209c3c081cf023e0b7c0818449023219f4338805505ca0b9c166823b031e072439982711022162c42486da839f0214a47936909da21e2060d14b12aa19ec4ad4005816a060ca478441010a033c0e78293001a00142478565025e15540608061004615ac8648fdd02d23e3c01a8db507660eec1d590c48acb01842b58efa891f0214067948f09da1592002c55502aa03040318061004642fc77a812f0ad63f64861815f02d205dc82b8f8b01ce00d40028db5217a0ecc1d541cf80c6018431681cf07f20fec2b590c2839f018c03090bf080a15ac86440e580c6018477d84051de9033e2d98085098221c433d914b104a1c6c030805f019e3adc0319023001a02d409c8183256600dc2aa88972049033e43788850b660214260867b2296209438d800d016a018c02f8139027600dc0678183256615ac2aa9049209a03441fd81ce819f021405a85b3098219ec8a588250e3604ec09c80370b7a16e40c1856b2566206c40e86710526523c006805f00aa0e444599051208a414c20282ed0c6640c411d9467019e1bc49198d991c2a40442478161031e20447b880e500e21b5a459c0b50b660214260867b2296209438d813b027200dc0c18555001a225e06883f9039d223e3048dae910719b42414085810a21c6442886f8bc6523a042c0850b67223c2f6948e810b0214a4785e91105021687988250fc20212009c5070025021604285b28f7f043c93245b380c6523c1ca8421088210e4467887109c614842b040858b0a0a74879881d0fce1ee434c83110b4202140c881a90d620afca47887104e60ca4145887501fe1374235457180c2079c0f08ef888b719b47d243cd812e185c11a43738c0e3d821acc6070b0a3c5216fc4c312aa207441387b90f0247b4a87429d86b20dcc4889117016a018c02f818302f614bc43780ff05be253c1e6896509da47c414e828512ea38bc2b881a90a32112c1ca86c5062216cc2ff846927c226321e6c91106b20b7c4a780b502f621bc07f81830a5e067488b83cd0f7e4b94292856712790f3688b877f2536116c45442df9166225c1478359033a02fc16f83cd023e24fc46388b589ba36ea459c8970cfe02d40c1837309da0a7429c869d23ca206a44bc0b502f6060c297835906e6445c031889709da0a747178571072a1b142d6856728c9225e05a886f01fe060c1ac8911033a225c9ab93951c6e19dc45984dd09a224fa459d14b103a209c3dc878105ca4a6c35986b51166371ca878952916706a44a4889f225e06dc4a24897a22e49dc45c88b71776452c40e87b92a1e14942b388b490df47e405f82d9244e0f3602f903486b30dcc05a805f030605ec279810f06b10dce1b9831112223f5c0ce80b5030605ec1e6842b821e4c34a7043cd801a3ab426e83cd116610ac8d3944888570c4488b93590856185c8c38e0a879b003499b86b305a6225c9ca8e37036e247c0d4912f12390dce1e689111182017c03083731fae02d40318023002a060c0bd923b1d5a0cfc26e886f22150f3646080b502f648ec1e6486f8ad6487a1e6c19d122223044c2805f00c20dcc0069117017e018c43782b9122e13fc24b83cc91830034460891d121624447eb800d1166067405a805f02f60d64087867f1d5a1374437914b2972209a437c259001a21bc482825d036e225a485c9111fae0034459867f0982452c40e87b9121652b4756490b816a060c2be92b302f60034460891d1166445c060805f0046139c48b811f206e40e419892bd243a242c7b683bb075643f2460c00d116624447eb819d126613040069481118124ce006859b12663ab44b789171166047c4888fd700be134481d496f92223f5c4b793db053925be2739368926702fc011801508ba0cfc16f90f89223427c05f85ed05be24442f0800d00c2247c4b7886e922317b4835490580c252a2215c9330856244247dc6d50882191247ac52b1b6d23a6295858091cb1474a4f458d8b161632471c1e71df10676060936911f6154c9b49281120a23ec47482930a5e3f4c22086d50b021304279915b11ca20743dc852f0daa445c2b3925111c6067447a48fb9fa617b4482911700c6110427688faa50317b47e948fb872a17a42f1831111ea23ec800856711c549de33e867f117149ce16782d1138949ae0298e4ea22b093c88a52658a661212924c3bb101543ae93e92490be943a60d5875921a9438e6ba853d1b0140ae4f7814518b53dfe03880771efd219e0a288668e0719cc33a8d4681130fdc1dd84270e060222715c4f30a5612121e7d0eb091a43a2133ce2b04cd0f3681590e286170f341e740a78616029a899c669226539fe5098a1f142a212c73f502ba1c21234815526385aa3692216c3fd0859497e36984ef0b01494e22083948887110c32252279fce3c428c8c671244d36660398d9899f732e467d83171a3537066e09190a47f14a42928a0497772eec26284dd17a52eee5dd84d1178d3bfe1fe8efea47309dc092520ba3f20b6a1ccc399050e09dc8fc8124a40701d411c9282a3ef121c72384cb19cd3e5603a80711f2947c6330866d00c63f5c27684ba8baf0b4c304825d0356175a80cc5250632406424851ef9c8e33542708d5c85eb0fbc17a83e8a3d747ac68f860b16dd47ae30486071685475ea058b6f0c0a362a8e7c7a30bb1)) (q (ReplayFast.packedGroup 6 0x33243008dbb0982479c125855504de19fc33885391ed232bc8a492cd0d3e369428d84091062530275acdbb202a514a6e4c52f198b1b545cf8210916b331445a8c5e892f0b6c1308c0b1b92125c6048dfd9da214f46034dc98a5e1b5433f8c0f173e2bf48a08a7a973f184441d4261974e2ddc5c48261131b517c5d2426196ee09844c692971b9109861309041174a3fdc5d1426197122eac3008b9f059a19e43388dfd04c24a849618b9d0a724422756c11f237d3a7629e937a8ed3304466f8c65021e14cc5d6891108fe13043b48cd5252e339c745c53d23cd1da67f587691e9139e60a2851d2605399e488847e931b043c299898c9c5f4a5c602498d898248944c64e1584de1a146768ccb1cd2112c28c91730b0e33c2660c4dd173d123e29a848e87430e846608a049bfb2e7c28c8ba29bef300c1668c569983149c28e8cc09b932eb45d18ba10a8a3b426dbc1a3040936b633992da99a339044194cb38c124f3a658c1ab225d2eee029873294071f24288499383e648aa4c6cbad09a22e824c2c7e50fe248aa4bac451119d25be399847e92cb14742948cb292b7146c501495593ba1474603462d8906018c22a8453036a06bc01845cdaa2a18b45f645c58b9a1714a784953817205ea46ec53308fe115446e494989062524932494f835e1cca4a4c4510a012516299810f00be499440c8053264d24fe67684d119a124f62688cb0926707cc8f44923a98a4e5a108c21117da0b4c57e491f9cb24e5a488c10f1221247608182ba923319a433691ce922f085452e49118cda4ff2485c7a105151d160d5895d04ba1fbc3a2914c800b00148994267800a099a371c0050dc524160028dac821b00140864411800a1042250c00509411c36002870c880700142014717800a1c5a37dc0050df5233e00294248ed700143b54351800a0d42463c0051cf100ce002803291830014a4b4045800a01120a4c005029122e600294a6916f00148cf48b3800a52c2454c00520f51ef600287bc88c7001423148a1800a51ea44fc005293510be002842e910b0014a424883800a5242122c005048921e60028dc890eb00148f14269800a09a2438c0051ccd21be002915090ab00146fe4849800a45e2062c005018900c600280308e6700148aa46f1a45e1fca36bc2d505d105360a68aaa87ff0b541ff4677aa2627bc16b8b108c5b0b3416889ee8abb18242ae45b98c0e180465d45b38a4e1494501458b83524d8a2b8c5270a3e282a1b9c52506320dcc326864f238e06422b2cedb235113de1888fb90ac1096e26e825a892f451c608448f812e4c8c0b88397270d1236304860116650e8628c83a087db47ec9ef93c685bf185c04b8232853b19fc8c84293859e41ca138c39b21d5098618c8525059a4faa12dcedb2425084616782cd1621078e6658fe119d9073e18c8c56839347dc8f741c3a3e615820cec60f2315063e19191ca82430014085949c8233025c29a81711b2e3fb2081d4a1024d03961b890b881830bb418d40bf8c0e4d6a05ac4491b85018e441828a80c3043c7d2866d29c1017e0878fa50cda11fa02ad0971e8a078c865402382364b4a010c26f03860a5a006c00d0515005633c8529232100363368818800b0a7402a86ad002a00142f18fd6800b015400284c1001a067488b86a1104a209c3f08781103e4cdc16a80210046215423b88cf24b62462011c5e30029008600a85e32891005605a817b002a445c05a84770305005614e80550d5a017c2f782bf04e6445c05a8023002a00840de818309da13cca3a859901fe4654337867700c222a444f8dc71141018688b80210046017c14e800500aa1ab400a81bd016a060c2cc82bf04e617bc279947509da4654337867709820674169825d1f7626341e8899280bf015430683ec80ab445c05a8015004203049b48055020605ea02ac055000a445c05f805f1dd215c424b8f0e80bf017c0029117017e079424b811880bf01540029117017e018483b84970ae2428a02ac005222e02fc0c7849700aa04640f281e71db1015605f9117000a063c24b806100be015475c8eb703c23ad202ac0bf222e00140c781c9092e02d40bd816902be05549b4819d00c6018402a81211dda3bd47658e8b1db2098412d807302e60ec437c879d07f203942b79074824302fc88b8005031e072424b80b502f6057c03181cf03c23c24767848d02420a3c16d8f048243039c0b980631e12001400681211f6a37da0e7c0bf222e00140c781c9092e0a7405a817b02be4da4060819d00c63b8c76e8ec9091a098412d807302e6039c2f682bf051e497420283f91dd615bc77341c9800a445c05f805f1f82073c24b81c903c23a720e7c1350266078c7df41c980be404a0c7c021018200549b480b502f6445c081c5e908ee06f2060c0b50306030488b80b50c2248340bd40c1820600140ce829d2892097405a80bf04d600840bd80c1050605a408c820109ed04660028061023204cc84281e321450466030805f202e078c80e4103800a0674a24825d016a02fc135800d00be005401081bd123a06ac76e901702664212060c0b5018205ea067c4f71f0a04cc10840c1818214bc88b939128e903062978005033a512412e82d3001a445c2d885af090a51c4756892309ba0f82042c6d524a10016042948f26d213cc43a886f019e523c042936909da) (q (ReplayFast.packedGroup 6 0x28763ea8a1c867719bc18084730675406e4948e0c919f114497a901b0212233a862d0c51625082e105842a88bf19c42c3920708be1b928f8d2fb00c245547d251ef83520a0ca0c4a219442147469251eda3da149c28c89d2a3db2ef428e89ce866719b48198332a3bb2f0428f8bdc8a0f0a745ee42c78ce2452c40e876f10220b1c162850703e62bca199c2751b920ccc44f4f4996023d245a2519d9f8647748ce81f31d9547768ee81f323cb308c28b8c24a3c74f9c69d51dda70a34fa8e7d1cf1482146c50e51cf8a3a14a46884929865e0c846e487331251121623e91cf09091a4e1ad869308a21b3c91651cf88a63722247c311091d471e8e389e905aa2fe28e3c2cd05a227ea8dfc52b22a146b62719428a09314cc82451a989a233ca87ac53921e941ee194862ca0a3043c03094e1037641ea6cec61b1b393cde22685451e6d3b162748ec4a08b414429490449e37138c78d4e7f909639fc294919f8a3a33d27c5cf8b233e268a8d3c5171431467e28d89a69f1714a428e8ab099fb33f45158525143933f6293852919f939fe35a884b1f1639fa73cc2d11cf12f362688bcc9fbf40d40998f109ad313a49164bfb9fbe35a2585cbfb05a60b34585518ba35a33e428d8d32a06f40dc5e05041984e149460c4fc1a0823f025a5cbc11a8a2d2c7578c7c9e3713745df436986d214f478d5049821e504a4e0c9c1209227ea8bcc10f085645ce1439155865e0c8444f51518d260d6c27484510d9e504a8a6c5251715450e8a18bb30a4a2efa8a1c5210a3e2eba22bc02d08ae513a89bc66d28d544ce142828d0216227a88bc121113e0a1a884d10905a60b34575510996ea0b3c57649cd939a148c2948bb2a1fb27242938b8ca1d71ad495150c9a1922c52865d1fd22ad2bde8658af50c022bda865c6050c122f92864cbf1046e3202862cbef046e31ca861ce81226e329285ed2b726c942e62688c2e921709d448549cd939a14844ea5025a80a2d2c3028d44a04740942939022a13f31bc29489faa12f2ae429489ac935726ac2948ab69fc33f84117479186261e4283dc1b30e6541d6299810f1f66017c23f8455109141ce8398b250c062cca839c6050c1632ea246c48d165e1814675506b8c2e3882833c32704ea372282bcb1d194a08dc5fc5053972a2f74a2f8b82a0a328f428d8a1aa0930b5c58e50458a3a3432820c2cd05a62c2281dc2db220140e60f98e1ea06f14645eb4fc39f8648d428c8b5a848f4b0412340ef81de044a818c4591dad3d161938f44a0571ccc23e5025955e14a44d250238a4a268a80ec61526093f5e2c88fd6a02f197433586630cd218d4345424783b6091c1174f458b1e0cdc7a250158a3a14a4687501399de181459850119ec204b27fbd4c307d53b5e34b8ed69fc3419c1184fdd8d2e11447b84fd9909216442314fd78b2637226e0c5911b813f4e09382b49a3b422468d8b3d1a3a186c2c485f703e63062694c4d109ba34a24e0c2d305aa27027e0cb1d059e2fe27dfc5170a3e34d25fdcb1f059e2fea7ddc32111413b6630393ec900f201c76c82d105ae2bea7dcc02f003a06f27dac451097d35a69858d689f1f14642928ab09f17146c511494f829e253a7b8c66f0d7a11fa7b6c2d513c53d862ea90289e8b1ccc45c4f1585aa541a725c24f1c953c1600d8f049e1f01441454f05836a0a2c77dc0491fd93bb614393f91c6d3bae33485951b9211fa75cc4d109ca30126e4c1111b9116e675c85b919d53b762998669021a11fa76cc2d5100d3b3e0a183aa9d97146428f8c369d93541c9ad8a229d7316e43018cb69d6f539423f4eb5a036139c19e91429ce310343d14e2f81da054270ac54523fd37f63058e709b9304240184d9184ba4ab2667c51d10cd333629385191479331607582b6995f401c8894b779f6e485c1714a09939614a45ce4a0588760f340568e0b00a6546a4dbc2d529a915c622b88ce8a9715c42a58a0492cb26dc2948b2492b725944ad8a088b6716cc91f8cae931b297424b89a092ff0b4c75f495585a2420c29e8145230620fa3b4c11719da25546328c11059a19cc5d68769142239e466f49558c0233c23b4c11718ca30441668bad19e21da46768601059a385466f480188a214ac40048b586222036273914290034bd427388008a9715c42918cc2892f0b5c4904117822e17344bf854b092e3fec2718c5c892f17343508ed1092e2074413876f0f023644a638145242a316a2a5c97f0b9a19c42a584c1116a3fec62f89ef101a3da462a86071cf2316a45ac5cd17da302c4aa88b48a971734350881d0ede125c2a58d9092ff2e9c5bb89cb171226346dd84c1242a19c43bd877922ba47fc29c8f69173a181c294949e901b14e44068c5a916b479c6d285390c0e3da460048318c0e3afa2a5cec32055125e2e68ec317d909861678920822f098408b8497106222d462e84e30a9522d645a8dba9223333429e8545199d22d6260853323ba0722418c261092e045c418824b252e3162418cdbb0982206608789111031125e130811705b6125c60484e31bf9125e5f68533198a3b0c2688e2e822f098424b811710624eb46dd4831a75231742a5c97f0a7a316a08bc49705b6098445a8dc90aaa09bc33f81551062315c63184dd049618048ab897f1b3a4b4c01192c3103a102408b85190ede152c6c848319d6a) (ReplayFast.packedGroup 6 0x49f407f8b8d06224064877497d913e0a1247cc1b71bd24d64833828491e710ac97d83270f7902d62238e0c802723cc93b80b511e61a6415f80130e4623e433f914b104e1e04a40881f136523e633f914b104e1e0494d899a91e719fc8a5881d0f721a6415f8013016a1c8c41187f711e623e44fe8605100e19fc8a5881d0ede25f486449fd962a441c58c48f98d320afc00980b502fe183494340a189ce20341a980a1218a020c7d648f3933e23342ed89fc919b071473d4723a60206dc6f49359050a419c391463f864e227a05ac0130d3200fc2f480138cfe004c8a5881d104e1dbc3c080b520ae3db431f4723a8ea242c77d8e1a89fb0b5499b40b5802602d427e867f2296209c3c091c705c913f6308867f0d32452c40e87b9057e27ec27e928718fa441c64944fd91e623dc47c8a9513f619fc34c914b104a1f8438d881b0ec6207415f867119363b4c291856107f6471c5fc950704de0084637802300de03fc0808287066631f2037c13d22fa034403740b58cfe1a64009914b103a1dbc15f80b509fa117c39182fb1f8248342b385ff053a410481c8b4b0a4a2cf2391c67f2296209c3c08fc1250a18fe4668b0889fb1a6415f84fd05f611da27ec013016a159433f86992296209c3c0881d0f721dbc15f8f49035e06d427e87230a6a18fc81d4723802619fc34c914b016a159440e876f0f72209c3c08f4909fa06d40d782bf0e460a1c336866104ee4e64869866b0cc219b434c911721d644dc941835d0bdd43ae34c850306aa0e4418750d381765484744503b850e19ac330866d1f7a247c81d91170a060e441c7830f0af212fa391c67f0d32452c27e881d0f7203fc31f85150e46158ca408c388e4749a461382cd053918fe1408105090e06d40d78611057e3ef481d82db222e140c72b82eb0ae20e441c783930d8a249c87c90fb1e2243fc31f90a500761c8c7f3c1e521b913f634c82bf09fa40ea7a4c61128ea413c07f8c270ac630e2757ce0b115202b22b2c699057e043ca20920b04da3c447f392d2816b19fc009914b103a1dbc05a905688bf51fc087926b085502d634c82bf0c2202d4178c2fb241902d60098699057e02d454a8bf90d3240ec968850303ef178c65140b5952a043c8bc8c5f241601ac7884013802602d40fb88071d8507de05a80130cfe452c40e87e726c6180440381f725e614749f141f7936a06ac4cf40b58c22004c33f8699057e452c40e87e726c606a4a3a82850cce09d47f680491c3622f40bf40138c0219fc34c82bf2546455c97f941710360c440d4842b286e19b4333826d0cc219ac13b92950026159c05a93990aca19fc97f83110856505c0d48601160607dc14e809123a244ca05ad15710361d8c40e876f0cfe505c30080b5053a117c7a48eaf035629f2009c6990cfe4a8ca0b81a9286e199c330866d252a36dc97f9157103a19c42c3826d10220bc4a3a80ff057e0c4421587b91036180486984870026117c2b19209053a0b345824013a2ae207491791b70cfe4bfca0b80470b0e1804581829d21d6004c61245658aca117c5f7829ca1a7180434c82bf09fa02d4869919d05394a8e33f8699057e452c94a881d0fce1dbc3dc9363035251d407f9363035251fc864856327c54a5634c867f229620743f39363035250dca3a827502d23fb2949c52325e54a1e17d88bca45707cc30d922aa1df0b7c5c54a518faa29425bbc43b16ed0dce1b98c4a9c3f319c1cd8c789b3b198489b4bef859a0b4c57f429b96260b3c5f741f7a2ae20743b78d9d169a3abc61440e9a08a0a72009d15710361d8c40e876f0cfe19c413790ef1c3e07dc6e1829b01d2004a942d0391d4e2d92941c661226e0d5444f528183520c4416f4c3185aa0b4c4dd49c785aa0b344e349b185aa0b4c4d84b5596aa3abc61851af8c0a540a24bcb1713ea322424b851d190901968d7896b00c9469e7868b0c80cb3f5c0324a17a34e285a93bc2d51d85497616d812c8e1b4c7438682650cd6053a6e0c58f1b81045e34c8116a3730b348dc44438daa110a216c0d30859124e3418492a0a34bec8285179a5f645e283ad2fb20e9067621d819c80bf14cc02f4f7f80e63dfa381c6710e0540ce2299032a43b1aec41e4f838a3e3e0a227c689089d0f4e34783d29edb0b348b04eff84e654aa5bec23d1dfd1c8e1ba87228f9f146c3e747ed8a4a1fb2386d3010e191ef63de913285bf0b7ca23932290ff014470d426390fe3db41314b7589ba139462b4b0396062c541678bf096070b4c1668b008f8b272416b8aec89ef1f144fc4373859a1ad43598c45243a0dcc8a784f7183923be5ba82d1139111264fc82d117ed098e43f8bf2816b2df48a5881b0ec6207488488070d6a19c497f94170b0e0c440d48061089202d41678bf104c62fca05ac6711e922c5c05a8afa8893201c5be92ff0622505c0d480610b0e452c40d8763103a442435a867105a60b347a48b0304c711244778262a4a348fc59082cf17f948fe16982cd161948d658a82d713e548ce91989f105ae2c4a919c2d305aa26e2912d22516420b5c4ff522585a60b544e14c2189ba1344610521f85aa0b3426889e296fb19f433f939b059a2df290ecc2b059a32028fed1fd17de0b444f8521393d62ff416889fe9233197c48c49eb85aa0b344f551fd85aa0b344ef51f78c2222f28f9c31f0739)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc011852b00de24c4588869d103a1dbc11b8bec80df17a462c4023963601bc30285150a6613dc8c8402180261394074867f09821a64338869d103a1f9c05a820b00422034188927d022e270470b9089208a1f8a010c0130cfe008c34e881d1eda134407482e300423ae2171c76f16a9008634c820b0cfe0082105c6990026130405a867f00461a744138781103a138c27284d101d2082c171929b16590b8e70b908905c62704522850685c719fc34e881d240e0c446c78515032e0a7416a89be8417004c5a991ad1462065c0e6c51d1a99008e00984e309ca1344074867f09821a64338869d103a1f9c91781cd016a008c24b880d062249f44e08c5f2a0e385c8df8d1c839b31746438e1723be31b427b950713f103a60e680e900261374105867f0d3a207427e8f6d0cfe1a74413878105c513f600986990ce227cc5ba88892a0e319c195845f857e4d620e6c013039a3db433f869d104e1e0407484dd04160b8e3ea89e0839b03a400984dd09821a645ba945b039a31f2074c2e30026130434c80e9036e4c04006870d20ce50da074c01309ca045c33f845f0d3a209c3c087d501d100863008587004245c4136943e81d319fc22f869d103a1f9c0098f6d05c6134410584fd13c6203470b8311205e49f407444fd8cfe117c34e881d0fce3db4171820b09fa2034188927d13d113f622f80130416487a22fc01309ca082c33f86710d3a207422f81b700ca0bc462a89ef0b9a541a22fc01309ca045c33f820b0026134417180230d3a20743f3867108be541c27e880d1c2e0c4493e8c6e89fb0b8c00984d10cfe3224010826f17e5117e011869d103a1f9c1688bf3101a0c4493e8bf8804727d401189fa85c7004c27184dd04160b8c63d84dd09c628941b9c2d522c10b8e00984e309ca1344105867f0ce20b8c7b6869d103a0dcc0db806505e232d478a8a0a86e719fc34e88270f020dcc3ea8a0a86e719fc1b98c2f1c2e412c14e8515148a4c1c6c7437385aa279a171c01309c61394268820b0cfe321c1718c5c85e306dc196870c85c7385c68a8c6d0c0611248c8424b88ee0afc17d420b8d32349c33f820b00263db426e84e50d3a206c8ae8699098202d43b48fb70c36178c614420b8d32004c26080b528b62dd426e81cd0bd231f20e6c67f0d3a2074338858717e2370c721939d088e43d489440b58a66043c73340a18c063afa037cc8712623172011c8b5240d008634e881d0ce2161c9038811062202d2009c01300422e646dd8b84804319fc8a588270f02004c0e68021244a008c27e82e3135a09744e14023839a004c33f914b103a1ee44ff820b00de004c5fe8021164207344ff867f229620743b78699057e092c0508022849707340bf406f8026008459081cd13fe2a64912867f229620743dc87e7194a430c98781ab2526167c1888c9f0ca601bc4068c810a4e470a037c01317fa008e1258c8c80430734010801313d63b0a010c1cd0cfe452c40e87b900261a6415f89ff24262ff410589030d32008447c8ca4804319fc8a5881b0ec62a64010826f0cfe452c4ff8901120623fc54c88250fc21c6c3089287193e148c76992930ac2008c30383fb18e601bc07f8333050d082e6409107192d07360098699057e0734105837305e219fc8a588270f02207ca408b0c85e348fc178845e86e71a6415f80130cfe452c40e88270f0207341058373247e206c8ae860f05b6159472b920d21960974586945f16cd1596307845f0daa2dda1b9c2c70aca0dcc570881f16d90dce1b98edb103e2d022b2cac7103e2d3a105c1cd0cfe452c4138781103a1ee43b780130d320afc1058615260223cc0db8de926b21ef482780ff06220c946158c1d0a4a11aa105c1cd04163b0a22fcea715b50dce5638edb1571082e34c82bf0026082c0e6867f229620943f0881d059a15941b9420b88ee0b6c72b41cd8cfe004c34c82bf039a494434c8d2704150bc630682f084173294861820a858f23cc22f41cd80261a640e68d27194907360098699057e07343088013120619fc8a5881d0f721a6415f820b0d62181c6398097058e320439184651f060c440ce8c9e8e47112c64b42c7821e0ccca20420ba29620743f3820b19023afc28c8c96839b19fc8a5881d0fce1acc35a820b19023b6c98f914f18e60734631420b841651fa009c0130e460b1c3e289b1266d1f160098723058e27243e28a6b15da18149498b930d320afc9788b9525e6183494390fc858f1c8c0098699057e22c459e8699058e349c57b42c78d32349c22f82c705a64bc481b92f2858f2bd42c3903d03524424575828525e609b433c82c6967b1a6452b82d30c0a4bcc693845f14de146453848b18e46004c5358aed0d324bc46938b948e47004c4588723138e4cda391c01311621a6415f86110e462e543008b3d250e47b447792f2967b004c34c82bf11621c8c5ca860113922e4c477929291631a6469388b093fb00fc21c8fca916322c40098699057e184417886a1103a1f9c4fe8b3d0d6618047538bdc967b2cf48ee92f3059a2e0a59ec6a1103a48bc3f38587207a49f40d4831105be450c97982cd16f63b6c5bc49fda8fe06a49b190529163004c34c82bf11621a844fe881d172a1ee44798de926b21ef45c680ff06220c948a6846a93fb161c3008699057e1a8481e881d03521f9c917947528fe) (ReplayFast.packedGroup 6 0x2f965f48be4986329f45354bfd898238e40e44bf9822240aa5e4cbfd17f22f22617c5190a4e28ba5fed1191e3e0ddc88e463f866e18fa5fcc37d06de3c825f7cc4d03e62dba5f4c2cf05a62ffa5f2cb0f059a2c8a5f0cd4b0c363522597c64d253d0a6e5f7829a93e31a143658f5b108115762ae8cb70c162cba49dd505045d23e65f08be51a8d229e4f88d390a3a28b2074c0e911f1227649d88a711392f9618983171a3d2f8618a831719fd236e45681f311b52f7e618923497bb1b0c2c04bd19fbe44025e6c5231a152f2e3398ff897933c941b891209777361c29f8d66976f13748d44bb39a92135c6c24b9989a2138c6814b97a26606bc0da9116972b489c81a47b3a4e61ecc4f64b938c820faa5c5c5b10bdd2e161408e4097070dc48484b7ba4324f025bcc45125892dde23c92ec95ef19cc57b4b6783562cd2576c5c71ed52bae0298aea87af0f5c7e882308ae315c4576837106f6447a2b8d11b1e3e0dd488c43c5878a15c40184b5586f60dd48764351805a0cfa0e6c35103992d3e30685b496972cf419c91451b96043c02f8bbb08fd2cf6299853506712c8608783389603443c19e45698baa15a257fc2d71d7d2bde0d58dfc95db3c841b68f22941318aca8f49f395da3bba477c60f11dd072650481c8913f227c4f94a099c8e28224efd0af0266407a1a4c34913bd2bd677a836f1de52bb685483752159238e471936f1dd2079484248e3a146238c83b4a6b80a20cfa1edc3db0671173ea6d85cf2a8d28965358ef881cb03945124aeba83e0cfa56dc2d11e6d29f6016801d022529ae85d83712181294672091a30f45173e2e78e409493230417f81b3067d291e7718ee706da3b82512cef71de60db477a40e581ca0dec1ba90b681cb039485f4a1d9d263a641b68e9494333c1c1b68f08942b0144029828c94271d5c3a3836d0e91282e6b185451ae927ae7d789eb271e3c5a504c4e1099e35724ffc28b0cda12024f9cdc9050d277e4ef910a93e3149c28c8a4293d74ddc1b68f1293c70a14143804f2319277e78c8371222121fe9ac81b710fe0a321d0c4e50741275e45b888326552756680851d1429274671f89cd92a61d2a4e4c5210a3614a451d45658d6a15948cf8a12938f3da493c8e3e8e0b1c1447744898b12186c8af84890b7d1e1e45294b70f0e494a4e1c4d11a0926c64d885290a3626f24d8c9b90a3a2ce2498c9310a52146c4f24931982a14744ef44f789ee31ac28e89f091ff269c28c89a491f327cc28e8c788beb1f9c917927d279217d2479cccd1a66147451348ef887639847b448b58a3a146c50c48b1948e14746b548199352147456747c5932a1bec45c47bd8cf619f4645472389c6137463d44df89be4f548da91588d27271c477467f8fce1ee42ce865308d1123e2b1849f01fe123a119c07d00f208ca074c52701d1167e2c3920725024d8a2b2c6031d91141e3018c6e839f0c540e744f78a52146c4fb408b928609a404580c489432b940ce44978d6239fa1b9c60318310d4e335827704ea16d4192833500610a768f193e7285909c63018afe839b3ecc0318337110903a628c89f6816b530c1ca40a1835e1282011c5870b3a4e2c37240219c5624a40d7800c8027004c010802309a2139426e84e317a22eac5e28be11c2e14ac40691bf176e24c41888be920022f92011c0210026137401180a119020dcc51540a18046028400984e309ca008433f80b50d3a209c3c080e9039a1f5450741cd901a0c44295867f0d3a209c3c08e17237e24c450e8a5120021f5452640e98cfe1a7441387810faa292205ac02118c6327c70b91bf0a5620346398ca912620c4405a402380261374010802319024584010801309ba008c64084e31a7e1a64169824b169d02d68008ca48143004c26e84d1004219fc34c8c8d1a5a1a74413878101421f5451b40a1898202d200ac2d500290086010801309ca13740e680a1171a330407486010bd22f02074c9cf05aa47b475f40a1839a004c27184e509a2008426080e904e20a741a984970a5624c44e58a09173a0b54050449786a627545d289cd17660b5419686030d26464433d8bde853b139426885e9174109c65c78b89172614ac49840e9839a004c27184e509a200842608271053a03a44068311092e518c5d34497901a0c443388e170cf21a74903881d13ae3c545da40e997ba27545d280e90c020b5428a91a123220c4433d869317bd0a7626889d1053a14745e4429d85aa2f343008ebe84e32e3c5c48b93172a203470b91bf06222e2c5cb82711721073600984dd09ca00840118cc1039a0a742ef8bc2853b186c72141cd80421a640098f1b0cf22f041258af1228229ba074cbdd17962e9430091511b1e50f45ef4021804203a433f801309ba073434e881b22ba0a7427b849689fb14e47b444f78cfe1a7441387812535125ea2a8fb70c36177c5a642e38d3217a465f429d802619fc074802109ba07347b68b01184e450453e420ba2822af20e6c01309ba0084074867f0d3a20743b790c8822f130483a40238026130434c80b4804303a433f801309821a6426884e509c600840118f6d022e14ac0e68353126241cc40c867712b646420e6c01300463db475c85e90041045e2608c2f06a64ec4604832d12623d4c28a829d05aa0b4c4df406f839a28c2011c0210026138c27284d101d2)) (q (ReplayFast.packedGroup 6 0xc6423443bd877a3afc7fd84f6877b18041de8ffb18e51c46388933e906306ac10d43bd9062146c29486070e8620743f391cf15aa51341de923112b6178c51f4b1f81064c5a56ad463239d2b4e18883151c1a277252cc5290a95285e18a8cc68cff03fc33f4a039392285a050c01b0141275e1398d9c93a300b481841a78b2e069a45ac51711691c360db870c831f114c0c745c58d2a17124d5c2d122cd25163418f54927b147450140b182ea02c244ec5971dd521fe83a89448ab71a0c2ad47cf889a1f3a3ccc4e31bd11936080815c8a9719348c844d986321692250c345096d0f8628d8cf28743048c3454089819a02220d2c04903490e0670a8cdc8697075415d43378cd2198c895427988a20c9c76b8337064e275a0d3c279034d0aa627284d1140d09c6272893c83b330dc24f8c2483431a6469380f081f31a5c33784bb054a04b2078c69901e209cc07c93010cd6099431f887e81e303e414585db0d3209c403285e91e0a004c53e811301e2068407c828b1e0a09c40328013022603ac078890b1fda18542ed82470bd229f407f869903b20994331865d068e159c15d850326523b5c380836504b20d5c2e683e083b31d0c40e87b901e2004c07f869906220f7c0ec92d923363b5c2358d311da109c607c828b0c2a3c1415487a104e205fa154c1a51fd909c645e85d5040f1bdc11a41d98daa159ca4585d50c89069649d86f5016e081a0d0c4c11dae32fa07cc0f90d32349a07cc5db0bd2201c0d080f928a6515430283a11d7d03e634c81a5169e164432e866901f2068400981d904e227442818dc11dae0e0408980491c6e0aa49d78b9311c509c635088270f021a640d281d9169e164407c81a1002613fc1b28381202e128413883570c82238c151806b1e4909c633c88070a963afc80982710c0a186c57e9149162109c6607921518c507660d088070d321a8440e87b90cf2076426c9073166e0c4ca3a80ff0ac62ce43028d10834b0d2c00981a10d3209c419283350702044c0788ed7034a140a26cce1b166e127c59c860316c10d2e34c81a109fe32fc3c582710677159c0bf42718d324bb4a3a41a58a5a0cd4306843b1a1a27341f740f98bd2068440380f928a6515430288ff1d7d03e60d081a5100e2d3c2c886a1103a183413880f911fe4bca07cc6711df60e0407c852d1b762962138c679100e408c78692c2834b06843068271034a13043829488834b23fc403867925860c4435886a1103a1ee4403867117be127c56a8ad3034a298a138c80720463afc8398b3709b23c320d0c5db002609cc138828b022204245a788b7034220347de427180260cb403282730d3209c434a858f0ad20cea138c807065a01943a188270f0226ac138834b09ca41ca138c9ab0e86209c3c0880700ca09c41a5cb1f1d7d09c64d58013065a0cdc188806504e62274138834b0f324c7445b47998ad24caa1a5c74310461e646dd834a93571d0c413878110364574403806513563afc77d921504e126ae4d590971ea7186c9544f0d900e4cdc77d4b1f9e1a13da1a5cf530c162c5c58f834b16213d4e6388c69069631527a4c6d502fd0e0634c9474834309cc32e88b703423bf4998433b867651d21a5c34b07013cde29e8ed29e1b207c4d84271a34e3c341384f3189964e0a5e9cf31210d28e651c8c3512aa2f4a78dc25d219d3c662f98f089e2b48649cb4f09a4323b0a783cd631aea362c84e8d1e9df7296c3028a989def0c0476447bd80f2238c3de41a1834222dc05d81da90d701e47f647bd9f0a21aa1f0c3e10f7a316c6e38c569deb009c0148598885f21c42174b5396a64e82774c9af1576020c5344ee785aa44e210bc2d3042e3b8ea07881e930b26149b14ee198ea32b41cd8c9897bf2f7c99b8a8e9d9306647244ec38e424eea730d2fb021e18b419783211567028401842c18f9648bc3f182c1276d022e308808a8bf3398455942c1858217e234fc2cd0d3d3ae682194929ae73b946b94e99859a0b544ce4e959d2a290c28d8a1e9d2b14a428e8d129d27138c85c40058cd6001273fc1ab1795296652c8a81150e46bc4ce487f857e21fa73dc1dd124e53b2518c4e314610d6618c8358913f053c14281af113d28c62688a309ccf46cc61c4b5389c613445a94e618a2e148455848ff91fe14742938abe9c7305148dc4e1b966e182c302849f1a2137a62688d5a9b8710dc8044d059a820c6468c4cfd822225d25aaca550a46361a50cccfd14020b445ff41fb83f62d5450c442f885e464a37fc51d0dfd23e612c900491d3341447441e391f2078a6d5c6731b55369e274845122e612025f7cbef1b1534fe16681c29a3b2d4467f80831459168e2d18e010b0a363267ec2d5059a27b238bc27f06751596018871701d612e207ccfe3009203e404c83e901723e720ecc6712586452c67e884b103a364c2b240398072076268ac0490225343604c80d7198126e630489b8927f1a64272893e97f30424088803106022fe2685c77710293416a18817a968f4a3428c85251a1d19363268bca8b8316142e049bb9376149c28e8b46816b02d41f449bb937614644de4d039f7e35ac28c8d3c999b181c35b4cc1a68e110a65bd15f0c364f4c41f4cb58c3a3432654c67329fd327e3078439065252ca636c52b114a3adc6d34c5d859a1f8c35b877b0eea413a5f4c4791861) (q (ReplayFast.packedGroup 6 0x15cc31d400d857e178492e82bf0d5a003415f829f00f60a0c97d80bb002e009c0ee80bd005201f42f3808b067e52943de8b2b04a6157214fc00d026302cc0bd40c58a663c62006c2bf0d5a0034141812b05b60152006c2bf0da2003406293f700c2043c7ae8533263a2dea062c17f057e1b44006852b09ea05ec05b80b90189003600682bf115a04c49fb8339053e13ec1e78471828620e21e7c35702860d9a14fc8ad02620afc9fb8339001a1ab4129c52f28e21b44129827704fe37544c4835684a718dc46d413182fe0afc356800d115a159c19c8bc912a60d9a067c4352a323752006c00d051609dc09482db057e1ab402ac1311fe1003600682bf0da2033c93388ad297a094c9fb8b3d08ee05bc59584fb0a9a244411680550dcd094e006827f057e22b4352890b14fa4654724400d857e1b4406792670a66094c23d84750019094e15f82530d5a27fa129c0cf057e1b44933853320d61844088893b08e21a945a740cf915a0afc067825327ee1ab45a54253819e22b4129833b0671094e12982bf0d5a0032098cea5026a04c475e400d801a05fa129c0cf115a0afc12993f71641094e067827f115a0afc5f48c3108f6174c6e586a517f1033e15f86ad115a0afc06793f700c2094c1458277053e04a437383cf165615421e7c28b04ee04a436882db042251c429786370c7226242c088e30a7231dc1e791e715dd094e0678061057e4fdc45694bd08ce1b9c2d98b2b0aa209344ac825321ad15464718e190aa2244402a46e7953e29b4550873b023e131482345b3819e01842aec52f057e51c423394bd04fe1b4435286370c721b9c2c088370a72084416d8fa718ee0f3c8f38a6c879f31dc12e9361205a0f3c5d040cf857e1a9445688e913fe0a2c14f817f051609dc094866d1cd2159c2ae85b30f2a470404f8f8529a2033c52e4f858cee1e548e08f8511c62c9c2628b2891d30afc23388ad11d205fc48581dd1cd2159c2d9855d1f3a26849318a8a9f3b15742d98e690cee3e163ca91c111c64a3c63b48e98da205fc2958dd511d13e0e299862c845b09344ac822c9e371b4c8b4435180320d42662ccc5152926264c485811e29389e05b8e2697930b6c5e448db86ae1a9437348ad8bce0afa132d257036e19ac13246df8cbe1b7a11fc05b047d224ea52807d112624244568f1b11b626621d0d1f9009e06cc1d084629edf397c71982309edb16c471b4f5b98ca32f45088b351bfb09746fe4eaf836e38da59dc86718991cc61398691167647e40848eaf1c6d197632e8336847f063411f87309eab00c47a6ce1d01f90e8633486630b221a5c44183a10061164e30a8593036216d2786c19903453c1692d91d30ac5285e34b8a1681fb09ec07e46f198ea14a450045f78de217da77dd1bd0ac5336629e8cd89dd74e4c39a4335864a0cd44414ed984ae176270dc1951c3539fe54d82d5135d33f60848cfc9ca31a5473f4e2b8ce63b626d0c53d1726051472843ad9c1602b41888397075932be3488caf0da63682657c273017a1a44657897308a2153c35c86c10cde3dbc89e9388995f1a447154b3b84e632bc8fc8b3b035e38da76bced7158214645674ed78a2e506a768cedb0fba4f52662ca8f062e2a2a657c273198a32bc14485f31d5f444c90d8fd2998b09cc71b91f9021604141619112995f1e8459dcb3b25222f366629112967718d415a42ab89360aaa50bc27b16750ebe86c83ae940736142908d208dbf19a43368cae86b319cc2928358890337c419e848087e31e7c36f83f0939342348478375148d154e2cd8cfb0632285a062c55329ae03120d1c1a312751436226850c916b272445a44c98a46145c2648a2e916b280c45a8bcc9cff449c07591129a234e9c68847858f0a030207ec45901f939be03e8079046138ae13980251dfa3f4a70dd48d257e1912201c69704e60a140d791f914fa278c2018de9a4360ada051cefd0b92028a158d2b1056137060828eae9b3b4ca46ee82b298cf0c5c18a8c669a63005c014833f1e7522ce7dd88b28d531aa4a6c4d1198f2145c63d4d0d8a6a4bec087907a99e70ca43df48a1831e22821c9c3910726382a61bc4e309ba30925efc6091cfd2e4e0a28f3491eb0afc44f4415886e0ca447a8e0d1c56105457283ea96eb18642fa4b3793762b56194878690332064291932c937b26f428b851d137d26f65ad852313791e1e279878691f3252c89687e48893068413183bd18de286c16a8ffa877b11240d08263208a0ef2224c01304e6112413181a10d6617fc3588603211229343a1828b103a209c07f87270f021b5c47c815c8f9f270475f444984c6068484f8ca50c060ef68e38ebe84c70ef48fe83bd002609cc1458ad502221f3c224880704c6456c40e922f2426184449d81f11cde0e6c1e447cf877a004c139828b15aa044422486b3100e098c8ad881d245e484c2c38611127607c42fd839b079511261de84490f9e2b52569c31128c51f3e22882d5059a484c33c8743240e209456987e113ce138c92d83c888931f3c59b8ad500260ef4139828b0222114434b88070892484c27186a1103a1f9c93e83111b1e1b0c35e893b169f068c0d2c1a510792cde1de8ad5101a0c44a31921295ab0ef412d88888f9f05fc00986971c6e06843e784e71e991f3e1de86b50d66073c5ba900d111113de2a287ce88d3) (ReplayFast.packedGroup 6 0x366482a83fd048201b21feceef01663b7c0798e231cb2531434b84a5095a42bc37181351fa90ede07880dd215a031c3d68427085a0f04859801f214d0c9677780352136037485683fb01e202dc1dd80891b6a08241078edf05c339f484c42658f3a1eb4132842681e3037485680f1215e0dfc777426587660eec1d490aa81e3099406e80b905c2172c07842e184ca02e47118325076e429c71a82fd1cca16dc57684a5203e0b841f9c0db21350b8605b80b307e63e24026888305c242921f9c0dd215a42cc11e90b107fa031c05c8071267a1f648528623222a1d2c98943b781ba0a74856432581ba42b41328de7214e0a761bd8eee84cb03744f9422384a242620a8c38d1065051e043815502a103c677790ad13e60dec71a90a681a7034c68881471dae17842f380f11a060a746c8919912b9088621c8dc081a7034c0a3c1470d6a3fec688421f8b2617ac9da40d381a63f0a078cecb23c9034e28a926d01574974047c2bd05f5016e42480f080231af40c983b30c2a08241328ddd002206c410f85b104464ca4a6e8e5507e64b2c1cb91ab08421e9493d8747299a07d43858ded080e010434d80aa802309940c98e1d1be6199c331865b0cca1854474832b064a533400885d5046900466ee8def00b601f41d98011011e0f7c110812d0e9a1d5c0fa83f701a608ec86d8ded0c7a21543a4878f05e61ce40ba83b684cb06dc2ea87008327179c4fe40938a66043c316406598a22b9c132806514a6024c5b881ab0325024e655809304271dec90a409380ca294c1098d89088619cc65582cd0fc6024c6c28a030a3e151c6a444438c023632109c0651a4e294a032c21308861dec3a980651a422b9c65582cd04ba182c041821903e63632221d2151955019603282138aa22dc2032c26503522b9c65582cd1b2206ac3bd8d890ede01946a494d5042623e41e3426595ce32ac132844314a6154665580931b0a0b3490a877b1af214f40a291828887110c0498d271b0a110c6c485510c0e34842a38d490b4603fc4c445a3812e14d46c28cab059a05c409f82e50ef61f2c79a8d788aa336242218d851956265c6c685511a92043c7c183110b4643443f745519b1232ac166851f1ff9151e68685ee88872b9c655826596e2364412e877b0ea643546c641939a4e3622049c6d50c22064c9088093088618442a3863319820992049c09314a619446a485270aa1194636a86110a5620ea2a8c5e91b1211743398cab0126294c16a84430c32151c690878d0c0e2cbc6d645479af2024c52986d522d2314470e8550812714bc221812d0125110e36a86110327064c3228443088210ec132c5ef007e407437a8e6304c9064e62886d50c22082465582591af2151c21a8249025a11dc529819322d234822a3c99704d1064e956877922ba1dec3e5876f059a05141e38d2f0c96195c32881932a0e4d7c2a3874e91fb23f484149899af22ecc78248f9828a35e2286c4cb0a1923a62da86bb0cdd238e660817a877f0bbc1df87392812021a2b0c5230ac1236e814812c9173151420948ad8a7a24da437c685052e51cc8f0466b89ae3c12312d0f7240110c60db81a08827104c218886f05b618943358730911b186c30088f890df21bc21886250cd61cc42f7486f8cd62a842188cd31742071473d90a48c4b19ac550843119a618947578e7b1742071416d90a48c4b2ca462c8aa10862334c40f877d0bce364c312466b98b210c49df8aa1001a0af466a869d104e1e0433581a1036e2ca412e86d7007e281a335c431001a0af42f74627857a0032312d0f319a910c62f0841399aa1d0c4138781180a485462c434b8cda197c1a543238c064282187ca8b1d4626820cfc6bf082504660098695001d02b6029804d1079029e299942b24ca11545bd400f821e003c299859b0d3251d478c8699021e004ca3a81a904e648ec97d800f0b3606bc7c1814f0e660c44a1584c1014e19bc2c180ac814f14cc33185e3025a0cf492182dd1e5a3b62049c62f2375003e04986690b06198c3358fdb25f63b7408684c1001e0c440538119035202b68b786a0814f166c6df8fa481271a6404980ad087610e431280a7033e4bec7ed88b90025067e191830f06ba067a053c093015a1894218874b014e004a312c12d1ec20f7c96240ad81263f6c2cd80130c4e21bc31280ad037a15a2437c093111a004a312c62505f620e6151812c8c4b46ac2cd85d925de1894319874b26320c8c7dc80608c4f00bc79781d50c4e1d2c8d5882f8c4a1762313c6b91b2e14cc30787fb025a02b437781a70baa0bec32282830c4e189443793968127183c29986650cda024c99987fb00261ccc0ea86dd0b7620ba36ed0950db920be30793330a661fec39981d508a219b4332952308e645dc906862f124624641d294fc8ff701e403f83ee8127114c228866d0cca183c21c8e7108621d2c04987fb25f61cca3fdc0130c624c6a3decd7917b6071456b46e7a4ca2de428046a78c0219cc8d08ffd101e0c440d487fb05bd027e04f8dce8b6719d489a43c3865a414210ec6730c161f9c3a987e3261e0f0c10e455d859a203a2a8c1451c0d11d60d58a76879f10ec36a852d0c1e2dd4322429f89e60bda115c22b28661a9a019d1452992372c01942538f02485453d422b87ee0ed4417421784563b0a05dc5ed0019022e12e821680f7)))) (q (q (ReplayFast.packedGroup 6 0x7ac39f873d0fce1ddc2d0836f1ecd0216296852f089101b66a5810114a9017620e8628809b0f8c6ef920d0135010620681508077468c2a740378da24b1a01ac5ef0c8200ea00fd07100820f043c240098012060c0048eef009a277c85781351faa03ac39b8e5320aa017431a8697006e3e2401a80c9003e42b4711856f0afe42c40bd8155230e01b471b828121e238cc77e909b1fb2104494490b3214e08f41df81cb215642a41858305201101b62bb856f101a11441ee84b5010a31b202eceef009a277c85781351faa03ac729808921363bbc02689df003e42b402e84330012429443a9099047215bc8588555215e04d47ea8635090e1cdc01b8f890192015c7119055016242ac1f28dc280bb00240c1404d803e4acc85640398dce140a01bc03702da007c8568e231ba900de00f90ad00123bbc0be857b215e04d4043401f819a00240c1801f02d23f547778135215e03440b0905502da01b485483f900ba0024711856b0afa42c43628175006e429c0268d9f07ce08a404e8039213608943799203213100de00f816120aa05a47ea8eef026a42bc2b590b10afa155401b806d084227cc8548897016642ac284822a8167388c00f816d0d8a05a40b083d9042e022476f406d803e01b4043c8371fa901b6777812f203e04d485784a500da429c1c794c520aa0dec3cf8e05082642ac20c90b10a1214fc115406d803e002471192751faa04bc09a901f215e1294059838702561b7c8d29444803f022403690a71f123bbc01a80cd02aa007c85789df06fe04d47ea86350e6e021c2438e2307ca0bf48558e5d2151021e066806d214e3bbc00f90af026a3f540af905513be18d439b8697090e0144075837f02aa3e2401a8057213601c47118087071242a472e90ab00fe220c063845109563db48589133068205d41d98b7d212a42ca063c07f2152388c25a86e3018e0ecc9d9408781ae043c535401f80da429c2108e23003e407c043836b13e60bf405984a506ca04ac36f91a4810f03340aa8f891dde00d484d808720de3b7c1d881e90f51021e07080cd00da429c04390ab00fe0bfc02985b1172e393a043c0cd02aa3e24777803507760fdc04340e1803e407c06681551f1201b48538eef006a1084711863501d61cdc0288487094e129424d8e37033242a44f988a91cba42aa00fc0cd02aa01b48538eef025e3f540af905502e611e47c48eef006a10841c8801f215227cc1fc80d706720ecc043401f9dde015c84d8071003e1004859906f1dbe501a06bd09b1f1216c42d6906f1dbe08d448b40cd801205ea054c55502fd021e0668429010d01b614e806d011338cc852406d9dde3e2484d80a90f123bbc84d8f8901521bcc81381e724fe015c1e08041062201c4210806d00fa005c012807f213242ac1f580d7041e0bbc48780f101120c6c85484d7071e42ba054c3c10dfa1ec440581c721020824107906f044642ca036d09b1dde015c1e0804100e2388c93f86f3204e3b7c0f380d71faa013c07080f1215202a439b86350d2e01b425684a503322e142b240a980ae388c80f89df071e03cc5be90b31eae02a418482811ed503ce0bb811d2162127420940f19faa0bb41fc834f018241c418e868708ba121c2c281130c6a3a840af901f0fe641540b98b7d0b8103867ea8057005a038407580ed203e277c82a817316fa42cc7ab90a905da0fe41a780c120e20c74343858d0b823a843f940d79c4603fc09a812f215e407c06b90a9071e02cc2528127005a03dc8d2836481af41c424391f9025502ce07a935080db127425889de8013429400480b704e60b62004c2411dde035c857800901ba42b403690a713be04d412f8fd5215212c431a406d80da02cc05c8009016e21e477780d7215e03748568e2313be04d47ea863501d612cc25884ab06021b8c06390a880db002406e90ad076601b206bc009017215ac2a740c7a13641bc01c81e9038d01b61dd90ab07824ecc853403b8b623b7a004c0dd215a02e471190b100121564857803b21520e3c01e80a906ce24648d2403d871e128c24c8cd0807702dc05c90b110e23e2401d90ab007a02dc05c80dd215a21c47c480711dde015c06d909b01e201b41048215041e41bc84c82512166150c5be406d816e02e406e90ad10e23e2477783fb01e2031c214880a8077037485680db213602dc05c88711f123bbc1fd80f105e60eec01d92490dfa1be493f878328da14ec1cf403b816e082410a820f05c241ba004d0b1001242a406a8f8901b600ec19290aa80773bbc01a80db213600ec06e90ad07f603c4063803d084e36d43d78edf254e202c104820f044500f606e90ad01720ecc1e09343214d00ee85983f300e2017406e90ad07f603c406380b91c46096411e842d0f621ebc3d686f3254e1e746cc803902ee429482a8eef064a407c01a90ab01e6051c1d983c1024a429c15791d50332230201cceef1dbe00e48374009a16201b400491ab2155002606e90ad07f6035c3d887af0de61e2437083f3047a08e477790b301e20374856801f214e00ec1da803d05de002418e81e71309035e07880dd215a031c21383bb1f12035c2a0909a80db01b4120c0d51f1101b606e90ad21620fec07880c700e201b480f805902ee0992036c0dd215a42c41fd80f1018e02e405b80b326ce3bbc84d8057006a0c948558305076e) (ReplayFast.packedGroup 6 0x161c75981a900bd0f8e1ee855701a614542608193012e185c0c784d11aae3f8c5698d5a87bb49342ab83dd03661dbc2688d4d1ab614149e18c8687bb508c5ad42439172337a070c24301c10f5e8078f16879b06dc14243c1859a36921dfc4510d9d0ef60a2869e87770af42f684ef00190ede26387cc81274bec04943b58d1e09fc180875f0ba64be21d8c52b125212121d0c6070fce149418c867f1ec50e7e0b98df4871f06dc71e436da48604b21a9c6050115032e15e80ca868314f463c433789c2136c04343318da613d41988f3f114a14ac35786270e2e16a41e943318cbe114431386ae864b17b427a887f1f1508368f891790f7e043c13e820c863b0af4398431b850a0e842c78462861f11440cc8bf8804313cc010430d8c260d4a044c6850111007e1b6801e86170404335422d924e08b2182c52508d10bfe2998e608143009c05040238c02008a179c61707ad09e6196827885df1a0424442e98c1e1c12170c27325050b660c98a04853b199448c419d97fa4eb20a6c053149102ae26b849106323d0200ac19d002a29ec05587d724ba094a055ca8b059a0b6412880ab153a05340d48a9f0fda2aaa129c6d114ce3d7400682c6815700540ce80ab27ed05360ce80151c7a053492e93f6829b0b641288a9d0c0e2aac00a814d24620a720cec25314da067471e801484a7094c552830f0a7a2a8a129c253153e14ac00a84f513422a2c36982d5227e14e48f391fb14d9094e4d081011546094c5368e2d14f5094e00a945913422a2c00a84ef08264c4412987c0833b067416c82510c022aaa16cc5e7002906760d4819d02fd0abe2f38250833b00540ce829d8bc22aa20cec1cb04a22a2c4a582530fdd0056556819d153a2a2c5558603053a00544d0429d95562ab414e81a90e8620743f39363007e094214ec19d15562ab40d082510cf2481c18880610e750676556829d154a06744d082af0e8620740e58251131a147455142af833a268455686710e862074218825114f62a8c555860111c9067655682af0326094404b8679053a2a940ce8311240e2aaa157ca8b155a29741698ffa853b15545568aa509c62ad441287e124b62a8a132c6010b3d004635c801084c7339c608862518c909466058c5f059a09447fd8cec84a317841288ba7154e33a48d986ed108e4aa430d8cea84a31b4415e91fb0bc21cc486384c11cb61c3c3408ce101a6336449b4245a8d22f8a078c7b90f9603c20ecc60325c1067e1948437082a2b940cf4039807205fa0e3c617079a345411a41b383662fda0ddc2d7038d051e73d8146836706cc0dd8c468367004c0ec8c410bd206ca0ecca810376311c3a188270f02209438d881d0f7209cc0d98245035206ac583828b01fe07644f382630dae079c09e8c371c2e3a4a0ecc1b323e2021c0698c3704b6076423542458376311c3a1824510390766188913b182d06ee2f681b395020a7462381b3228e06ec621867b2296209c3c081d9034206dc5fb881f160d06ee2ed81d883670a746238c09150209440d98c430cf6452c411920503b210c40d08bf7160e06a412e840a8367099414e8c47150209440ec88d1034206a43508823240a10c413981bb03662fdc583873304ba264403481ee84cb0a74132425184a2311c14ec5e703b109462728c0883b3076414e825083b33024540806b1882311c27286a1103a20940ec871b055e0c4418a8c170d5203fc09e42af988e19e49038c4483b313943dc8c41010e0c5c0ec429d857a0a7491d817e853b0af46048a811882021c18b806b1e2609a615e869104e60bec50a8e0284a32a045c08013188e09442f08c4284cb004c623425fa63a513a128c223188909163f39363188905b60b68af88483161c6d5423987660ef2115c53109e647c408785f31e2908a621b80b4844b179c69342238c3623344218fb6841f1a0430d820e811707cc04542178c0a3afa0e5c5e70395085688090fb06ee3c42107c5890c0617dc2df41eb8d024d7a0f4c5910b69072e0e580db1a4e05ea0e5c5db0bd2183401f88e2838f14a430587b4837f3f9c788417d9682186c59f417586620ca42f7416d88ea2f9a0a8d3f727220ce20a3c1c50011047670c824481e73bf444940f18896123a070d5450b7a515c3c940d79c8212d2068c52d24c103365809184819738dc0478691035e3abc8fc82730da2178493691fb0e62032c744840302de367497e40cb9c6e06bc75782730c66190495f82b3056e285c1559245094a0c3477a841f04d1021e063808704e60af414281a9019902c673d8008810f031c2f080d11a76032c5a480b10352021a068c5e7018d033606685e1018d033606686d1018d033606385ed019a021c56080c7198601ac06882bd00110346063921b057a3c42066c087018e06fc15e80c70bda031c34886af05f634f45608cc309f601ac2f380cd12363c7431889eb00a609cc70140cd85f6129424c83370571021e5df89272772032c5a481b7019a2b0469d8009018e330c03586ad010e3be2066c5ed018f35040638c7a819731ec0658d4105a61d0c413878128060ba2065cac105a6034c2f385e11a7634f4064c58517bd02c663d80b11a82031e61280b3859a3fea058ce3d18f62efc308867301a6032c62e8c2481130b4c12e935e810f130456093ad198617843688d3d23f616145df81c50d12)) (q (ReplayFast.packedGroup 6 0x13a400886631ee204b402e8697243600ec41a405d83fa00ee0918304802301641398011000a00ec34b8451033213a477b81fd0246231c029832123463b14995854f25ea0a0c34b85c91dfa0aca01dc4e90d2e11444068d8f1ad21af4027819900763b241aa80d722fe0e5201dc4e908a207f47628995024600ea002c011000a02b42f7400580b206d40738177000a285c1418058800b09cc02e932b0d2e01642288199021a05dc0918107004a38740024107804a185c2988107029222820bbc05d021a185c298827312ea05d63fd863b1cdd0436073845104e601744ca869700b2004419e810d0906042430886e3050639bc71982b2821b0174139853308a226540088eb502fd039e02e82730b924caa02ec05d04e61144331810d01ce139c07c82fa821b198c34b82fb107220ba073c6970a9e3c2c1828fb480bb1af4228835d00ba120c41b901080bb114402c86bd25321aec008833d00ba1fec3208e6e80bb114402c86bd2532004419e8273113e06bc8088283012e3d5202cc0592092016402e84e91c2e09cc22880e708fa3adc1908177265605d4086859710d505de35d81a5127607fc84941759c2e0044139869708a24cac30882f281cf016402e8e170d2e114436186bd034501762748e17002209cc34b845128260aa46b48fdd28561b0c35e832f04f608cc4ba82f280b309cc145861104e6053c1398059265601741198011015a37242cb85ee80bb09cc02c932b002202b42ca85ee80b305d4127880d051e121c39a87470e3e011c02c805d005e0bac41e8d951be6054c99f80e70e261b6c0c381891bb237ba02ec6b904e205dc096854f00ba17540fc41778e3e0bec34b94fb0f1e05dc0968df50baa07d2138c71f05f60a3c24385b7025a0a8c6fd8def0baa054c0c381f504760742127c233002209cc34b845108f212eca9282fd0a721064415833d021a17540968dff045e093c217854e821b114499587c5021a09c20bac233002202b4139869708a2048c13c8051060a0c043e281750679068e0d181a4860b0bec3ae812c84f3024c13c42ef9392291c1bd8b8284f320340bf401184e6495c1398011265618540db82331fad0046139801124ae1bdc80840ad84e6114427582ef015a0c9c19682790d72198c4b985dd025a03e4152882084f302b430a82ef09d609cc228932b0ec216ac1198278815b02b4139940109d61a5c04782bd1c7a32bc18740ad85de13ac139869708a21b0c35e85310a6611ec995830105e63cbc2f280ad09010bce2cc8ec90347006c0d142ef89d64e2436091fa85530c846b4414988a2120c97a80971f7a05249598e9b05e60fba13dcf4d04e309c4091869704f60e24a55427b872209c600c802500560aa413d8be916ee12f4138427b8552274434b812329560a0c13d42a9805a0aa40848a6a84f7116413d8a1705f612ba154c01908b2048c13d802d0d2e0aa44828a1705f61d8405742a988b209ec0168025005637248d882a913a22644171c0110ad10aa615e81cb25b109c619a85ab04cd09b6a4a9246849b34e426b8d6e84530e347fb41c9849a256411740f581ea08a4a648dcb039106e62488653060903d6228944f097603d40dc41c983923c0a0dcc459005a00640dc922c8453114491684bb22d612e204dc0990e02026a105c5b12511072600c812483733dc42d4848083630cdc67184d7198d045e6ea835680df289457a837d06ee42da02dcd63167635d2011c02309821a64037811700b606c48d69075086228c45a9860515fd06c60e5805b022e01bc01181c91d7e13940dc8ad50361072608b84e5037201bc26091c720fe043c053805f01264bec0d789288363180c4e1405b80de1e6426084e50372045c02d832d114a115422981a109a2258c424411780de008c08b879909ca06e40d884d11d7e181c56a8d068363045c27281b900de134435984c10e8620743f38c8d05aa083451b41178c0201bc26081171c8e06c43a1881d0fce08320d8c1170c02008c75f8a3105a23a4a08bc06f28c613041888787138e06e418a827080df008ca2882e31a52180475f869928b60b34610405b89a23582011c06f022e008c28d81b10982016c2688d0715a61efa037c06f00b606c483f84e503731344209411783621304037805b022e41fc83a893e822f06c4260805b20ea008c28d89c28047045c260805b0cf21a7440e87e7103606c428a86710372008c9b1826d226106e62688d52822f06c402d811709a2353a0d8d45d0a362edc0d8806f0a2a130434c8d29197e184c19585df045106c6a2881b108c2518a0d8c1b109a20f8469241b180b601bc26081b1012e23ba0d8c1b1168a19e410541b180de130433e92070622271a02dc06f0982016c0dc81b1098619f40e4920706221a644e38496839334dc28e8a2a8373134403781b90a52147468084e515aa104a0dcc06f145e146c4ea8ad50551016e26084d1036206e45178a330a36016c4ea41b9836214a428e8d0100b6353a0d8cc2f1441016e0c7896b29d6115402d406f80de391c06981b1098213446a6851b19e62e620d8c6990a2e3f22037c1b1099201bc2668cd71b524dac30d81b88363155c0d8936b00de19e4266869d1222208c40d87f722ba0bbc0dcc5e3116106c61ee80d309821a641f1892f07ca2fec0d081b1037222cc0e443e587c635b406986b10982) (q (ReplayFast.packedGroup 6 0x217406a800b0da6000442d818900e601dc736851310ae216402cc52b00b10586000807300ee058442d8e1301ab1f4c3ba80d482c3058416882d5117d0586291807300ee01c40b0816391da1f247094161a32e059c392415f8bce23da0a8c673199903ee1e388d481ab0004039807510a20f1c429400b920e0004432800b130e465c39291c502be25da005c9770daa241c000886505aa01cc038851d0f920004432851d00e601dc736850f0a22254429c844d0a56259c273913e8003000403b807301aa1d448e2897701f600044bb80d50ea2471403b80731cda254494b800a81ab000406a88ab0016241c03881cb131e4c5c44840d58002236406a87730fa225dc000807300ee39b44a880d701f7144c4b340d5920e01cc03a83c6801700044bb8001130e002c455807300ee384c29e850d0f96259c3ee805d1e9e2542005c001130e241c039807712ee224412e8e1324de4fca000c00101aa0af406a800b00e601dc0388fab01f6419206ac00b05b601cc03b807120d205847d8409d9c2623b2005c57900ea027406a800b00e205847cd40d581aa068a07dc165278d035600581610016027406a868f0b6e01c403a8f9305b603ec7c8856d0972492c278834281ab03540fc807300ea14fc34088c9059223aa06ac5b729860274005816100e201d47ca85bd1f0e49647c9409d8332002e0a8800b040608140618ec0801701cc03a906102c601d403990630016260430d81a2801701cc03a902102a2002c82e8df30ab2417c06a81fd28f20f6404e801d1d9d07f603980750d5641620b1c6d102a2058a0fcc07300ea23c40d982c90d02068e2f0815a82c7105c8108df301aa51e41ec809d003a0eaa0a8c151034601dc0388f7f1bae058c93641a383f20544810807100ea37340d18e3305b63a0c98c8691075d068e0a881a283f3397c0cc815100e601c47bc41a380e201d47c9415182a237cc3688f5d01a6025c0d181670f6e1f6c0fc892d11da232c4a082cd0cea205430385e712d907e6368807300ee384c29e87d1108a07e447391e108960fb445741f980e601dc70987d30eea14f403a83c71e9e23120d1c07300ee01d447889690366021c7a183c682cf01cc03a92b502ce05e647683c71195059e8e2815f80e601dc709415182ce0542000c52f00020546936811d80ee01c403a8df3023a37340cc8dd6823b49046f9400180e201d40008df31b360e8a000d4710bda183c0a8852f000213bc313828d050e09dc784400182a251c42ff807300ea21fc0ff81f9000205840af8df920be416c1be8ecc800351c40a885ff10fe07fc0fc852f00e201d400081790346047410e85e1022e08a40ad834510e6083c44541f98b5a0ce20d1c07100ea3a3409a8f9882bf01cc03b906d1daa04d47e74151a8e207e40a881a302d20f540af8f7e82a307e4087852f02a107e608780ff28e217fc0fc943b03fa05940ff822b045218e410e422b90d221cc43b886d05a6149426d8790845308a403580710c6e2872114c07700e201d41d48f971d2e169c0f28f8c843b01dc0388f9f1f463a3c1b883a91f4107fe038807511be226400a8913121a0b4c12e95110b6507f6a1d81f900e601c403a81fd1eea3dfc7bd8e8702f2169c1d4811d1ee63df47bb837103ca00520fed43b0ded07e62f284f9034610dc763839502be20dc11484191efe0d543a541a38da613e48fd86f702be01cc0388f811d0e1cdc0998f6483333f4490c41899c3a37ca0c3c07100ea0b5c4184177804a00b444f85f282df092470d82b282631cc436891fb0d220bec38782731c6e47e402781770cd219746df813113c614d493641318d221b448fd82fb1c6e05dc2c191f901fe1c3c260816f026105de139826d055637a20b7ce3723f2013c36891fb0d2217b417d870f04d2396c13986690cba36fc07584a513c6184493689eb02de389c7b782b0826317b48638cc7203232e2086c1310c12082434c810d0e8620743f381770a66166c08794750352169418887bf045625220bbc131021a052629982090b361a640878f1928e9043630486790412201c8c893250e86206c8ae810d029226a44ce8dbb0aae47fa0a4c743104e1e046c8936c826304c4169872302620b3c1698a79029204c4350881d0fce08244ae85e31615052606986090d3205244bf93a88293034c30486a1103a098409882d302924bc45f6881d01a6182498f8c808293005498f8a8e826319e4069860923210436304810d03560b5c75f8155103104360aa82d70c12152c3a188270f02206440f9324820f08e40d481070c0e04c408682d714b1043609882390352041c08689a913f20b4c12e8743043a2072086c2390352181c290810c8263041c3038131137e19e42908807232104c63038239035214a4086c8070a95041e0838b65163a137c128810d242a2c22086c77d1b2643cc2f18b6a820f182c1d98a450f9d039e307922281af035c002925d23ed035e0bf805d821e017429992f5272d017608780051cb20172056c617012e3a6c83c8eb12631017600282db0a66500415f8b9480b341ac008937107a500468248131002100ee6bf8ed3149900460088005035e00ec1908dc92886369a008c03b065e0c844a1888512860044002931d007613a42288389289e1a3c15f403b902e363a008c4e902220b84142400588a21a5c1398059000a) (ReplayFast.packedGroup 6 0x48dc1d280450bb1006e139814f0006006c15180250cc600ae90885d8804b0af400281531be1006e15e80051be2140409685668033014c0138efd228a06f409685310c2e05d2003c27300321a5489382b51dfa0a140ea869505f609cc003820b04e63d140bb401984e6006415a86911716542a00cc0190bde00fc91b817a803309cc34882b7243638f2001c02b003600f417e87c704e6029400180191dfa231c7878030803300f417e82730f8e006c0158019004a037a00cc00305fa02943e3827314a2014c04d400385fa1f1c13980190006030c1d295330575006617e87c704e60064012c0c3074a0d7ca8b401985fa0294a3e8019004a09cc1b1858f06a2001407e931c814b1f1c13982fb06da0aec1d2836306c2121c052402b807a0bf43e38273005602f409180f7000619bc1d2812c817b049c2568305057100ae01e802b0b8e5112015c03d0036048c89e866305fa1f1c13980bd01da468a00dc03d05fa1f1c139801b004e00ac06d86630b2e22dc0cd836506860d8c71d8e031b963e9405c80050a62183c17a40db80560bf43e3827301b6049c25683050cdd036e015802700360bf43e3827301b605949da833f109238dc15e84ff05c63daa0b2cde7005611b423c866f050e04b490c85d503ea49546fa82572125036e01382fd04e6036c0b2853323be043c23f8003288a0e941a5416592a61e540bf836306c20b7409688ce81b700ac013801b05fa1f1c9da833f109238f406d8165038e02820b2c2fd004e00ac00d833f10924ed4309947512162b940b583f12a120d7c0d386ef01bd036e1398e3301b60aec48581d3032609aa0a9c5670a0103b6463809b80a2010a01ec03d005a0c2400e8273005200bc04d812d04ce0c1c3e283670172390434885ef0396060a04dc03d06120c1c00e802d005200bc139809b05f6099c3e283a506cd026e016802904e60a9c1528e410e3e48642ea9237074a054c0fa8173008a37d201ec09b01da0e940b282a504e6059c01e836082cf1c7c2ea901103ea490431e839f02a5026e04d81670eae1d1c1bc878a82cf059407682a50f8e09cc0bc8167257212e20b3c1790952026c31e81850daa059c06d8bdd0c89061684580ec82f303b41d2836082cf1b540bd852f0b0103b63e3827301da0d9409685d10b8e2472076c165057a037c1af85ef007e254a06fc363025a037a04dc1651bc238ec24380a50136037e13991a5095a1744a7e409b8c82037c77e81651c76378424380a504e6026c0b3817901da06146cb80fc830b18447b740ed881a037c0bc88751dfa059c0b28e3b057a069c01880ed28e905e60b280df01363bf471d8179030a0a0c0908e5f034d06160b88577211505e606f817a82cf037c139840d1bd605ec20787210a6a546204dcde1013638ec24380a504e605e490c40fd878a163c0de409b9dfa38ec6f08487014a09cc0b380fd00920a0c09083c51c96026a07ec2bd1bc2059c77e80fd0062012ca3a41679c76378424380a500360d1c02640a58b6e0a3c1b6812d0baa40446f782a503ea1c7c11d924102a605cc0e88df5030a063491e80a481bf036406f88db02cd05e622c804082cf059c71d8de104e648dca7e84ad0081059e2e88e3a82cb1f1c13982fb02ca059c13985ef06ca0d8c05e831a82cf1f1c13986d10bc247ec1b284a509321a2a0b2d1a50b8e17448039127095a049a0b1c927039105862a4894b02c20c5468741619c02252c6bb415fa2f632620a7c14f0e65056e150923882b329cc5658ad9023b047c756853f0cae125207dc40d007a173a06ac1cb1d710276008809d0a7252dc799409d828a004404e854d02a647da04ec14502aa38448fb817e80ef0b4c064407581e20eb43ee918e80e7178c03240718fd6540202cc60513b5002e1888092800301c4000805900024934005807300ea1dbc07d40718002002c0388743103a1c9c4c581cb1302465c112886280e300043ff800100e2056c039807700ea02742ed89350e86180c40e85fb0f96194c8b2896c813b0004038815b0bb6493408e860f00e601dc3e5896d1cda384c4a388bd12f501c603b80750bf9002e00581cb11ee000448080598e8639dc8db400b91e2000403980770e8620743e5809c800301cc03b807100b2000406a889505ae002c478852302c5002e00580d510da016444a8001039605642f088f702b6061c9f4895c82b3035402c8895001618240af40d581aa016400082d500e601c43ea877b0e4e056428e88a281ab035400082d500e601c40b081590a3a21f20b0c72b0efe1f5400040d580020b54039807100ea097477182190d620564395877f103d0006000884d10a60164427800b00e2179c2f0885f02b616142eb405982c2002c039807701aa01644b4851d02ca021c0b387290e4a1d9c8e285130a1e14446e989570a72193c32b868f09d6001425c88bb022a0a620b3c16100b203544b4851d1cea23c20b2c96911e20b54039807700e2112c49e405981aa01cc03b807102ca2014401872d0eea1f440b3851d1cda144c739800b0da600040c488e700b223aa0b3c07300ea05e20b2c00b0da605940b3807300ee25c428e8e6d0a26143c4a689610a720014400416780ee01d40b34165801601dc03a87d1039605940b3c5fd034505960008189120225c44c582d50a3a19cc41686070ace24e206ac00102c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c440028c57039e315413285cd29aa27ba00cc007057a000c00c801b99e202cc6074019800e0af400b800304a2005430085870036096412e801918222bf475987430c22001411781e103ce20746018ddd136e096c26e8ef913ba300416c80448033006490a401b8006001c15e827300321b5c9568c1113ba3e941458c0301fe221c6034019800e0af4001801704a2161c30080150ef61df43f3922f1b2616743a183110036001466581e3136e0b7c50840178bb6001c15e802a800f09cc1428007009e47e2003c027032a052c00180330826005c00a80510bde4afc0ed92c1003200fc0db80b704c602643a188270f02014c0038e8480a3014401381d705b9014634a8273056a00cc31a82868067005c00182730d2e0144142923b05f6082c030807d00f201fc46188e1124a00cc48a92d726460b3433c84dd0b7202449614061804e09cc0288285032a0bec8fc81050216005c1338fd90b9217ba028c697004e005c8fc80511d5e001471b85ef036a172417d80ee80a347e4013800304e600cc0288e37009e065490d82fb01f90146001803323f2009c139924702460bec142804f1fb20b0a019c0151dfa238444d94a504ba4372013c273050e009c13980330d2e0acc77e8a17002e0bec77f94f119fa044445b85ee804f09cc019869705663bf415b8a17004e005c14291f902160bec7ec85ef1b7e1dac2568ff3141218bc3188248806700cc02891f8806709cc00b806100321a5415980270006005493883a505ba095c17d8edf053a264436a80e7006501868fc805102fd014e588921515f9014600b82731ca23d42013c01704e60a1c7578e37009e17bc0d78695224e0acc0758efd05f600c437d940d0205005e00b8027000a032a013c2730d220a1c5e686d10d2209cc01392590569009e34886af002e38dc17d8273050e013c15680eb0c6a396c002826d0936044c2e480af25ba02dc06184450c22386a00bc69104e6005c36885e1050a18e4320827302dd005e00185e704a20054028801704ba17840988bed12ba1f943f8922b18c5005e013869104e6005c92c82b6802f179c0018251002a01440d5907d1f7217cc013923705f60e9400b869104e60ab432180091cbe095c86690e5031a014c0308db90f450186872828f21c24c6c07088c705da437a029c363026216f4870405180a2000c233922080a3000c2f385e1026209440d4888d1665009e2f3869104e63bb41594017804e005c03c8efd113652940de8fa8808b14040028502807b000c00a87431d66209c2c38781103e2cca019c00304a219cc246867703520054019854b1eb500ce001895a805308440868b2d1d4e2c4200dcb6718ca33c459a83531821001e40f808c800700a401e80030ae600cc6ea4003807a00cc01486d500a2006c15e8007000600a40228283039617bc0198567007a09cc315931b00a6112403084ff281a048477e857080a7001c001801b057a0114141863903f618ac01481cb0bde1a54019856705de03fc01e84c100a6026c2ec80e50b0607845718ac920322aea04dc2a30ae1014e34a8273101a11bc08786350b921e5416e94fc808b00cc01e8029008a1b1a028c5750d89011600d80450066001c00186c31baa01443b6857080a3000c003802900a600cc361801b057a18ac6ea803d00a21764334953109fe15ac25f82a50ae1014e00d8029057a0062028c65f0d2e54c427f404580360af4a3a403d800e000c1ab80290876001c00183570066033c0144033800e000c3a4874700660dbc3c540338052001c001857b142500a600d82bd000e00a4003801b057a00cc35e819d0f1500ce0bf8033000e000c1ab84710a6a045a019c01b057a001c014c5010a062de40bf401b800e000c4f592b3069100660e585ee800f006c2ed801b0d2a001c0018273003200a417d922100a203ac3af84730cde028c3e240298006001c00d8019057a09cc34a82a5025a0c0401e8033005100f630792f928e900ce1398003000e006c00c8fa5054a04b47a4828b08f61b12014ca6b0515006602282a5025a011415e828300a61a541398301041600cc01e80190a62159c317931b037a00a44b7404580a61a5413982fb0602082c2e28177263600640184029800a140200dc01b0bce00a2021d411051500f602980cc803717bc15e86d104d225cc3984007800e0af400d802b8bde00a60e58025807e05fa00dc01b000e0af400182730d2a0094a3a802b29fa07542ed8611046604b4180802880570af4a3a869504e60a8c77e85db0c2200ac2ec8633106e08d2015c6630b2e0c0c014cdc90ebd009634a801b000e000c139802500a200a47d281050056529437d85db0c66380c41c85d8805700940018007003600a41398fa50d2a00ac2ed875e805709cc3328eeb005653f2014c029007a176c618403d80a21a54139810908e600ac15d8efd1dd61f12015c69504e6169c2e494e90cdd00a6028869504e652942ed86331862042423986fb0f8a0db42ec40258086006e00382bd00361a545c5401b800e0af45c58053000e0a0c0018273051e16dc2d8801b06a20cfc19c8aeb1c06053401486170d721d2438f8715025a40443a6923701c6089c1ef864510aa20a43c7401b8b62000c00d805304e60b0c0de82bb0b2e00aa00dc0070b6200640298283000609cc0d7801b2992231c37d812d0546) (ReplayFast.packedGroup 6 0x1c403e925d28e101fe98893350fa90066003801880eb14f403a401980fe02340518251003218046774019811a2ea467180a304a2318406180bd0ce601f47738a0d0a6601740878627123e006205ec6730d0a023459882d30c1202f2061c0d3011a2ea4671868519b606c445640bd9d3a336a057c67319650236057808d0ef602f450787d518c502be046883f1ea5023605e85cd00fa179c1288673000e02bc04685b700e21f8c2dc86011756318c00a816319ba07146f791e71e3614f467240bd800e01c40658ba3017a14f45d2925d241902f603e8071015e032c5d180c30c36179c1288585017a1acc34087fd196e0e6c2ea93f71739032e06182230029030e03e85b7015e00542f382510b0a01c40b186d1175633740e28def28e24fdc7ae8ce5197602ac66440bd817a2eac30d8589015e023403e85e704a22e8c7fa839b0d4e2e7205ec0710b6e02bc0b1801500fa07146f7800928e202f46318ce523ce14f466e40bd80e216dc0578163002a07146f7808d00fa186c313805d0bce4fdc12885b91cd2342c75d40b78c0e4a7a057c07d0bce00540468251015e01dc0038aef04462cca057c0a304a22c44046801504220322051c5e700f9023628a807d011a028c0038aef014b0b6c3688b9e81470a3c28a807100fa1b44048d25d0d890236046801500fa179c12883d1000e2e22046c01500fa0abc4ae87450fca1d8c8d98bec80ff178403e407180e201f435d86c324d901c600a808d04a2084436186bb00fa4fbc0388b1118aa318c5f6803d035601fc0f98b891c021dc4a7140718d861aec03e93ef011a094433982110bfe02445928b3301462c9c03885b2814701f401e86c30d764fbc2ff825312ca3692048c6c30d7601f49f78015011a094433981ab04ba028c65d8dfd007a0244507852504a63322051c015011a09440d586c30d7601f49f78673042200f404d8c011bfa1fb44ee82531805026e0d58352812302341288673042217fc8bd86b71622318c8748bec811b1b0c35d939100f901fe63185870766166c36186bf00fa073c1e984130bc2023427b8c5a80fb001c009807f00fa2cd2042c6d50c32039a03fccdf000e00546328bad0ed24d840e5853d19cd01f601a80070ed101e62838ca480df00a428c8b1880c314b469884370ff5014628e87e2809f072c53b822515ae39fc7458adc808b14f40d94035836e17a42f38615006a08cc1868007057e0f3201ac5e9000e179c15f86150396176c2f48035258209540ef8959297e526201ac5e90bce00fc2f481cb0342179c2ed804500120914027800900ca071401a8bad1772108c1eb404f8342072c2f385db048a29dc54d8e7f23ce14f43de40458bce117a012c045009e357c30a895f036e10c403280510e1a0bc4012863f0c4e227a028c045009e357c30a81b708620194028821f048e0e3c56580610c4e0b6c5e94061809e357c02284310bd60192028c04f1abe01144af81b708620c3403283cd071e02ea027c04f0c023592027cc8b009e00f403280b31865013e3398c8b179e1a14009806500a220fc0278d591aa23a741668c32809f013c16d85ed0c4e395a028cbcf008a47841b48051146a014e92e847680a32f3c6a886731cf230ca027c045191611dc8fb8a35136e34aa022cb5719162b2c40f877b0fce2d5c0228d5f29ee3592022cb570bce01940e580451ebe3562022cacb1916364461940298066021c1a08045190600cc391802918fe01146418033010e034c34087de808b00cc0438341005231fc547803d171a07145f8826f10dd00f62f680068067072c63e802918fe00f464180330c221d0c40e922f008a06a4042802b088232048948601214217d470f4045807a320c3a1881d0fce072c63e9363190100f654780330c22072c63e86d5005231fc2f68c5700d600f4277868f000e2e340e2804f125606a4028804524ba00bc17e8f1b03ba319c7794051800e115c4eb828b0d9e29ac332806f06ae1b146e8822c809f180464040458daa0d8c71d934901865484322403d951e17b40e5802918fe0c740068147171900ce0e58b1518fa00a463f8a8f12ba1f943b18033000e2e348d98bf08067072c01985ed190500ce63e8b150c1200a463f8cb1151d00ae0038012805317846418013004f178c0034025864e07a200dc5e9000d006616d8b94800300043ad401791fe26ec007c81f01d1001e1398003002e104c00c915b103a206c3f3915d003610c412880070daa003c0d493630701003e308841322b6209438d80230516021407f86c500d204f2003c007057a006400d84310bde000c12880170046104c33e8273004a1804a0b81a9051603fc00792f30dd6173408c8df6801f006c00382bd003210c400182510bde1a54069800f02fd00966318c0f28be339200dc003000e006415e801b00520094128401b802e0064001841303960944246801b1622313c57e401b802e00640118003002a4bc40d5803d18c5006600b8003000e0af46788c650826304400c862519cd00662098c651822006412c82cd0d06072c66f824304a211343668673107e45d41e78cbc80333044632841304863d1a00bc003000e0af4013801b004e00640d48003002e09449b187ef0f02161c3008007057a3acc90a8c10804f000c00b8251000e0af400a8c6518c61d0c33c8601103a450490387e7245e)) (q (ReplayFast.packedGroup 6 0x14c06986010781038e0458bdb187e3264166826f0d0a1ef46e240cd987e32640458bdb019a08dc6bd40cd8ede1dec40f8ad68117326406680e316c6182461f8ad71af606ac04540e3801e01f400340cd987e3264339800f019a2d8c0038d0d01a60f043008d7a819b35bc64c8c3f001e03340698007209218946aa40cd8c12326433993cf15ad006618b8014801f003c2f68018801f003c64c800f15ae038c6ba8673148600640668b63035637f468980f70206229c05740f7801e2b5c0668b6304ba038c6ba86090ce603dc99d815e819b003c066877d242a30fa066c0cd00d2041c8fb800f0032041c0088d551ade189461f4107801e033403487bb0fd2290c0718d751a7204040dc833b1a2503363f4800f01c635d4066810728e9033607b800f14860b943bc915d0ef61c9c3c0871901c635d400c80ff026e04f426080cd022e0a0c0908d55000a229c3d0824d02a205746898081243a159a090c68309161b3208bc7e91c6e041e0d493631af5033608a8bdb057e479c08f85391aaa12dc1ad80cc8033003c003801915ae028e15f80548033006400a80e30146041c51e8c931a6601ac26d8101027a21ec3ea41078032028c00a806b020e27dc07481170051041e00a8019014601ac003810713a647b45de8117862e136c38e4107802a006407b82e50ef61f9c0838a231d222902083c0f705ca1e048f385390032005408b84c109b60cdc08381511ed233d2083cf69020d045e07b82e50efa1c648f38539002a0064051806b027a04ec080811f1a4a045c28a80d3020e497c21e817a822f005400c80a300d603dc172877d0e3204f4080867324c6180469b40a3802a038c4d38ad115262afc47f831709b604049eb87d48033001c071801924ba05fc003800d101a028c97a40198bc2001c00a817f09ea0b6c00c40e3806a038a083c84b19ea14a451140e3801e179c5b18ad70bd200540038c99103e09743be87410bb61ef403581ec819b1ef4058400f8026001c2f480130e86209c3c0881d000e033407180f701ca041c08689210206003c47f4107960a485458c40e595a230e40728b5c820b17a4015400f819a038c0098743000e209c0828781021a040c00740cd819a11240d48107116a072c822912f0056178c0904107819a03dc75f40cd8056038c2f480cc81c7041c07186010e86209c3c08c3d242a325a083c013000e041c07b8ebf022e24c456a9426822f004c07b8ebf0a2a038c3a188270f0220743f38007020e048c2f18116824711242c591ce822f11043088ad5022e0f3c2fa82590c364ab464a4121a02a28fa08bc0f71482535469b410b800e10dc30b87fb0d2a09cc27983b1113a483c19481d50cca1b7437440e38862038c61c41078026041c07b8ffa820f1d0c41287e10e3620743dc8727051e082407b810701a627dc648802909aa32442b08f31020252d40ab815d02721c4472641078e8620943f0800513ee32447988c84820b26f459b89b08207067c14f40fd9e96170a07bc3c9079503be167821681d7038407140e59b22324a071c0e3059a324a071cffb1925038633c869d104e1e0430080e101c6039407589f728be4ab47218a3b01db096404240eb8cf21a7440e87e726c606a430088270f0248bc015826523e24f8c16692ad1d7e09641e780d281cb19e434e881d0fce4d8c0d480e3240e1804015844923e203ac18c80e518d503ae01480e5859a390c75f861b0bc62d1a071c0130cf21a7440e87e726c606a413986010f7200ac071844923e20a2c07f8c150372308a071c6790d3a20743f393630b0e48bc0718265160a4f8c1fa8a7e81c72794070c6790d3a20743f393630352209c3c0802b0ce2055422480e10a2a3afca4f82d517e9038630784390bea186c2f18c95242a30ea06fc1011a8d036e4dc8a1a81a3041c91940cd996a18743048b3881970a3c00940c380b6293a051c3b50c4d023603e800700a501d626b807480fb025c1c988ee80e324240468a19140201c465092f700fa31d429883291c2e323c64f808101462c8c31680ff10c23cc2051c07d18ea385c647808d00e2328450085e9194e19cc3049503013b1f74798407d811a28042f48ca70ce62a6c03e8b2303560d340f98cac80fb17a465380711942023450c8e2b0fba28040088f31191d01c60468a01121201f404e8b2300e2008204ec5e9194e31d45008a9b0356020c3c383110de231d46568ee10b0e1eaa046c909021e02342798021053e029a046d049191e043c2998ca1272e04fc2868c9880fb13cc50082f7033e01c6717809d1931015600a800700d60b6c7884019a2020854788837f06fa43fc1c290f8802b01f42f0801900fa1b4c038801505f61b142958e5b0826028c0468c61141a01fc6634015819a19a403e80190c4e01c4003868f0146497446980cb0cea0054068805505061c5c3d085b504a2030c0d2858708ce318c65d8a0f019f06ac6fe405580fa189c066845900fa006431384ef000e0b6c0928054819b001c03e862705b601c400c868f09de497446980c30b0619bc13f815b00a9030e03e808d0196030c2f08c0c8197023403e85e1198d030e05180cd00fa023406180cb0202178450640cd80fa02342f08cda819719d4225826f01461a1432c86e50e561de4397921513dd030e05180071712272c5d180bd820226aa051c0070032) (q (ReplayFast.packedGroup 6 0x201a06fc4410055030e14d8ffb162619e48a08c728177181c26c409789e6017a02dc3130029009e653809700b6293c05d8b6f012e009c6c0409780b6025c52740a1805e028202dc0030186313402d80df1355030e07280030a3a05546c090e31d460c2c5f38d47000e018c8f580d701850396001851d05aa039487180ea81cb039402dc0030a3a313402d8fc513550396001851d0e060f046264097812e313205dc0e50176347c02e80d30e06351c6268d81242a0f043bd877f0f961f8400190e30896142c1dc855e8177017405d8d8081d70b946d28f2b0ef103966c08d630a7e480442388450f021f8426591da81c71dec3bc87cb22ba47d2070c5170a7a3a7440a864f238a458a02fc10f0f7e017ca1580a7169645544a740bb800615540698d47061601d452740978006329c05d808d1a3e0354109851b1b16329c166922f0fc6191c324809703b102ee6c58ae316de475c12e881f06a624cc3bd81a917ce1dbc13982931f4a192c6a3851929f1025e5f780970a364d1428e8d1f011a293a04bcca7012e438c87b86cc812f2fbc05d809717de329c16680e11ac6030c7f2870908ed025e6c58097194d038636a8bef0006035c381800717ce0b6c096847722d2293c06a8e78817702ec2f18ffe8177184422086d50006329c05d8d6314163d1c3668259107e19143e5843f1e0e092473585668177362c65380d71a8e1c0c28c82cd1b4a025e2f89148804f329c571881f0ef245740019083239a009c5f3400f812e018c087800f11b902d60d7890a81630d5c1ca80148133026405a80990162178401240b1952207142db828f013202ec05840b5807a2e3a04ccc8f0d3202d43a1881d01c2322404c802928b63b6c6348bf30006146413080f1162d026607080991911038611280b4813302d401591f103521d0c40e87e7013102d64fa80b5005202e633c8ee5000502d601589f500c611246348743103a1f9c6c981a90ce206ec58b8431191202669b18c8c80c717b404c80630d7e185c20a40638a620ca479d8e0d0cda13cc0c7806311ea040a04cc0631c2e153405a82db013102d60098f3281330afc88140638872018c30b83291c2e14c404c80b509e6382c0bf409980c614c41948e0b021605fa031c5310206038464f85bb0e9617a405c809900c647c49b940638a62040c64f85bb0bd203843a580b901320ca403140998be6012c04c810f1e2903868198ae5193d029692d800280a719b40a7403f8a7a000a007c05d0a01000e01f85e701ca00fc0018c9301c2014c00a80a500520c5c26d800f18d60ce42118c9105b6447427780e2801f00fc36880e1001e183c16d812d22ed02960708053007e003c052810f04a6189c333828681cb000c6498a9301ca0294075831101c503ae07080031722014c00a8a93007e1b4407280a5190a047c267800f0f362c647ae812b0e3d0396029801500d6000c014831709b60e0c3cb87e724fa325a071c00300a6005401f800f0c4e2a4c215806b26f200a2052c03f14ce003a001c0e3007e179c00180a5242a30e2052c0031ae203845eb8ad10efa1d9c7334003800602940708b7e800700fc01e80a5000600fc5388af307a217845ec40e1807a00fa029c5ed007d000e01f80ef014a0dac001805317aa00fc16d8a71059a003c03584e1242a1dec7158bb101c23c443558f2480a70dac0018053001d038609692dc814b0384007803f0da203ac96e80a5156218447228abf051e014c56784d701c903ae147925c814b0384308800f051e03ac2db81c502c6029423b82db1c4902960708611051e003c07585b702c600fc11181c50da2029469b8a671eba153417c8e30814b00fc07580e1038a0a3c2db8611001e058c2cd85ed002a029459e831700d63bca075c0e301c200fc147800f0bda00540298d6b014a14d42998d0f1a6a134c76840e58bda3b4400a40e38bc200fa070c03f01c6298c0708b6081c7038c14780e5103e06ac3bd87e70a2a00fc2f080eb007e0584077c5ed002903960718515007e0a3c07280eb1f1e0c9455f40eba4ba4fba072c0e3007e003c069810f058e299c2fc82cb0c4d038e0668a6316c200fc070c5e104462d7a066c673111d01ce2708014807f033401f80e100e500fe06680e500e6003c07580ef01c6072c01f83c301a5038e072820900e6038c3a140eb801e349c61c40e581ca0334039843101c201cc0758c3881cb2c1458c80b300e5038e413878101c9033661e80730166325a045c311062a1e1c00a40738116003c03980cd269e50bc08782c7252e029c27980a2819b01cc5b18ad7019a097464c40cd80e62d8c61f82cf019a35d456b81ab0116344c303867322da35ea051c007001901ce07b8ad70146038c03940f781c6009e013806481c730fc56b808b1a2603346ba860712f2003c07181a9035e252c3f2915d0ec646cc5ed8273000e03dc02e814f203635549008d6e81ef30fc0458d13019a35d430380e30352252c3f5867301ed038e56b808b1a2603346ba86070ce6003c07187e50fd61d8c8d98bdb04e63e9407bcc99285e1572071c0cd1aea16140458d13001e4c846f2801523e234e2066cd27001d022e007808b1a4e35d2045cc3f001e14d4339808b17b61a141378c99059a03345b1809715ae038c2db92150d3e479c8a48dc50ef604fc20481c10ede05c48a9810f0e9e) (ReplayFast.packedGroup 6 0x3462082c00b135d040e0058a1e81ef002c52540f180162712077c00b14a903ae0058cac81cf002c6a540e580162faa06fc00b1b0d036e005899881a3002c6b340cb80162e6a063c00b178d03160058adc8187002c5a840c180162da205fc00b164502ee0058b728173002c5f140b58016314a059c00b183d02b60058b0e814b002c5c34095801630b203ec00b140101e600589ec80df002c544406980162aea030c00b16b101760058acc808f002c534403b80162a6a019c00b14ed00b600589d88057002c5644023801628b200ec00b249e2faa00bcae90017041400540138a3a000a005c02b0046007400980170016018c84490451d7d008e00980170016270200ec013002e002c4e08017003a002c4798ebe803b004c00b90bd01724092009c017002600740058d7f000614f401d401d8016004c00e8d45002e293433c8d72803b005c00e80150f0e018c794901123ed00761b5802a8027184400e8017002600ac22480030cf2002c031802313d23b946134023889210ec00186d50cf2002c03780331dca27ea009c0170016471c00981a9005a411475f805d004500b636a8743104648142b3806903de096407386191c85007600e802b0016390c30d802c803b007479b8002803b005c00589e90016517c4fd401780161d0c40e922f0006011c625801718320e6c191802b0bc6312200bc047003a000c00b807d0055005e3a18d93001619c47e0801726b6032c60c80e5184d011e00e80470016000c3a1881d0ce200ac03e80c3231601743f182cd0066329463782c10c3607da02ec00b016601e2023c00b00063f04023805d0166430a02ec02b00c6032c7fd8028808f1d0c6c9800b0ce24224061935b019633e2016c5e31af90076005801d036602cc64d402386e6312a00ec0030e8620943f0925b0016130401191df2a51005e62586051611004e082800b152a02cc541400b8e8620743f3801d001611240d493631b26000c0238671242602fa005c00b0352004a005c0470e8600b400b881d0fce181c00585a48027004c22d802c8027004c01680470c0e1d0c40e87e70056017400e8449035216941888e0d02fd017629991f123de48ea023c047005a007400b806100ba04646348c710e86206c8ae8c73000615143644061803a11240d48743103a1f9c9b18c73008f1d0c40d915d103a1f9c00e802d002e035c03080471a0e480468b4061803a005c0308c1d0c221b5406f806e80c31d0c40e87e7005a007400b8047a4fa4d8c18881a901261122016c0130e8620743f3802d0352011c05d801700564d8c30888250fc2007463984dd00c21b54220806f18390186001925b1a2d011e0158743103a1f9c01681a926c620943f080170d3200a402380c709c60292023c6110daa11040378c2a805b00ac00b801d04e60a2c01680ff0006011c3a188250fc220743dc869919ee158c92d80c6808f005c00e8273051603fc02382590e86209c3c0881d0f721f9c0dc82e70051011e3088273040e0a2a016c4490c224834a4585d511f5007600980170c2e00ac1398047003a01840bf831f005a47cc2b382e91c7e4a2c32d84ed074e23ec2f18ddb0c524cc2030c31f2275007600e802f00c609cc145822114f9011e0098273002e1d0c40e87e7008e4d8c0d4828b245e18042c3927d06220b7c0158063139a03fc71f80d300063afc4438888808f00ac06084370a5a005c031801300c202b405a80950c2e011c4e683e8808f000c3a1881b22ba20743dc80170622011c011849f1c2a34b2060c017005602b40bf40b58056018c00b86170026018405680b5107a03041ce817e8183005c0da81a90e86209c3c0881d0f721f9c18880470b42169401186530d6211946159215190102b603e80ac80c300ac03180170e8620743f386170b3608cc03081a926c6235c4c1945f120501be3a188270f024ab490b8e42808f09ec0898ab2802f031402380170e861554413810d0f0201bc1728afa80df011c00b8555021a03140378ffb136901be02380170aaa00ac3a188270f0220743e5921501b6018c0148b930005011e02380eb249a031433880c11d0201bc3f140c1818a3fea023c0eb249a1f9c062810d00560dac22080471ff60342023c10d0c12159c001804724fa4c3c0658ac6808f0ecc08685550c120c4471f83970eae1e941fc82ed084a1ec493f8789069e252c02380cb018103ae07281190292000c3a18d93018a19c405f817d1c8503a62998fa5021e3c6206dc0c5021a2c6c3a18b131c562072068c59b0056004c3a18273103a1f9c028802907422a3458994f718e5030e0158051a5f6025a00bc0eb018a00ac00b8063018603443a1881d0ce2014400140d18b364222061c02b002e018c2cd80c30c0e036a061c671018a1d0c6c980170056018c06880c31345005e062859b0006005c28e80e921863afa074c51d00561d0c40e80c50ce2065c02885ff0c0203c4586401780561d0c4138781103a031407480171d7e24842ff80ef136503a60748921136903c63a188270f0203be72192ad0c32096447d40eb818a04347fd8b1a81cb018c01540d1a6b6000a065c5191d7d03160628b0301961d0c40e82730cf21f9c068828b01fe371c00140d183524d8c92840cb81964422062c59b0056018c07280d123e2043c06240e58cf200ac279802b0d661a7440e87e7041a)))) (q (q (ReplayFast.packedGroup 6 0x2e4063802d17260292018c25d26c2036c0224027818602b40608da101e1007e2f1801880230904007400581ae00440d480270062002c00282bf058e003409e8ffd001d004600f8011004e001416d82bf28fe3c4406e910109ce05fa00fc0270062002c0088005003e0b6c15f947f1e2200340a786410c62015c035806721ba44140828033007601bc11e91e70d3e050406684090001007e0138005057e007a018c031004e00e42d880d1039900e6008802700624bd401c922c8063072c707401f85b643fa008c5e90bc6009c00884e923be04f401384e923be003400580650b0a19cc03180110276001402081670d6e1ed4416872d0fea1f846d6802709d2477c00686810022018c22e848706222034916800301fe00c40d581c5018203c47b3855f003e0572018c00d00620412021c00d1b55010601384e923be003400580650b0a018c008813b179500c60b2815c804f17b42f084eb000a1a3c03b83bf08a2009c17e8042804f13ac002868f00ee0efc92e81090222299c228938923961b0c3608973050609fc7208833008200c470c802680ef023c2f08076811f500435e84eb245a179c347800508a200441c4941104bd01de2758fc7245a179c347800501e9010e39b8eaa806308cc7868030800b006c34b800508a2010c088808f00160014003904908a21a5c0218111011e04f422880050d2e09cc02180070222042405584e9011e018c09d80f300ee0d6c37d80f91c6d01de0328673209200343da87e900ee363c1888fcc815712f46df408f811e36fc71e40438d2e00142288273000e504c6b486bd008501de03280ab00ca14540a78077000602f430380c5063232a205ec00300ee0384295852d023e042c05e810281c301dc00186bd0d821b0c0708e21020e042c081853d242a051407140e180ca000c03b80e100fa03dc87b91cc81c3000c03b814501c200a4043853d01c64852070c30b017a0482062c14f0ce6181c0a681050056051429580e1018905363038673029a14ac01183ff005105361d9814f0a2a14dc06486070ce61a0474e92a10182035c09b40778006019403c80770a6214b404a830b036501de0378515024601dc0568079029e19cc059860706b220b404a87e101ae14ac0938f31036502ae2c28515000614d42978533029a05540d980ab012905560a6860702aa04840ad82cd1951055634086070ce63a748e682cd107e00a43f38de4829b047c083853d029a47320a9cd270015053642287e11e9d04e60568083016504c60b78124823b132c08e410d8a2e146c083404f8bce013a00ac371002903ee1ba801481df0ddc00a40eb86f60052033c0670029039e1be801480d701ac00a40e589b6005206fc36f002903761bf801481b3134c00a405fa0ea017a028c5e900a1013606c804c81b70b3471440d5871603ea068d30101e500360ab801301a205340318105000e003402a40d1829a04c40ab84e705d102ee33a8b6b1946346c16992de816b0c5400a404f809e00ea058c4230029023601a800a804338cc010808d0daa48dc0c0408d811a0084308824901ba10d421d88751fc102360bf80218c220234001802101ba4acc8c081831ed211dc8058f6f24822022046c6d52115009e322841b016100863088248803b0edc00a4017898248a2007c017006a00740868017004e0084077808d001d008600180b5002e009c28e886701ae034200ec027002e035c068800b0c0e19cc00e80ef00062b6c05a401d802e009c06d810f003a037c010806d800e092a00ec0eb0c4a02d200bc0bb003a03bc03684c101aa009c03180eb000e005c072936109fa04e206ac06d003a03bc05d810d01aa037c073807280db007407780bb00da043429480d501be055400a80e781d617a400b800b04ba2bda06ac52901d60b4c0e5800b02a21d6458f801680db01b400e82e9004e018c00e80e701dd01b600e80ef004e01b40a980d500c6039e073813981d604e475140d581d6037c05d82d3004e04340aa801509d2058406a81ac82ab03ac1698423038501b601384e701a2072c00586730292007407780eb01760b4c001851d1fc9007605d80271a4e002c0a48673000602d403685170a36037c086806302aa05c427380d10a8a1134003801c82e3183c36a88ef0f1651e20aac02700c6005426084cf11de03440b492f481cf001c07240d584ba005a036c0eb05a61f8c3bd8d91002d009e00180e70cea03ac28c8027078202d2013c02701be039c28c80d50292057c03a802701be01b407340d5804e037c073822500db0c2c0774027804e01b40e5814880db03ac01380bb05a6039c28c86750fc61dec00b8d910169009e05a80e70a3219d4075802701de0f0404680d4804f03ac0aa806d1355002e005802682df002c51c4071801601c2027c00b009d035600580d482db002c9a5416b801634720b3c00b02d903ce00580f280db002c0364065801601920b2c00b1dd105860058bba82bf002c75c415b801634120abc00b1d29054e0058b54829f002c50c414d8016229a0a5c00b17c1052600591d6828f002c5f2413d80161eca09dc00b23d504e60058f00826f002c9a0413180164cea095c00b1211049e0058c34824b002c6ae412380162ffa090c00b1941047e0058cfe8233002c5dc411780162d0a089c00b1a1104360058d228217002c63a41078016) (ReplayFast.packedGroup 6 0x1e5416d8de304023a7c530899b14b601fc52f401f80161b4c704401d8e7643e200bc5af0d89004640b94bd27a211fa007c5e7001500362f6800b80220014005800d260217a4386863f01460f32006c00b039605fc008800b0bd200c2005c027001a051c0168003001e008c00f800b0ce600440028051021e043409b80a7102a130400b87c309260492006c027027a00340168003003a002c3398011000a3f9401c8060804f00b400e800b0ce6009c006814f1b49009e00780230022014400892fb000a000c09b854d0a66003c011801f021e024c02f83872006248c79c812f2099003e0198007029e0034015801d0046002c0088005001e181c0898103020e3d6408c400f8056008c0058673101e009c3f580b524fa003a019c0110056008c00292fb0a02017a010c607004100ae36a80110a56001400382db025a499c01980a300063c44035802b00dd0076008800b0ce6001404c80230216181c01d800d006a053c020801d024214ac30886d5000e024201dc0110086008c0288011000a028c02a803a8087008c0858011000a026409085210082204c058855a808300440388122806b002c011810b0c0e004400280990ce6048c0a3803502421484038801c806b00d4011812b0022025c0184035817e002c011810b0c0e0044006813d006a00ec0458082806b04f403e800d0c0e004400280990ce604843f1809c804700d4011817e806b00d436a801100c614c4002918901460bea01ac0230022018c0058673000a04f400380a305b63c4403580470076182402040238022018c00292fb021e0ccc0518286803b02c400e401f804600440028035003e0b1a01ac0350022008c00580930622010c03191f100a201c40d482cd0006003c0af810d0481010e0118011021e4bec050805328560014280806d004500d601a8023001602b402180070496004408792fb0142014ca1580050a01010e00880930622043c299800500c647c402880b3035205b49cb813f0006505400740358022008c10482c7000a007e00f80a280670044018c2c7000a028a00fc01123e217cc00f4023801a002c3398011000a008c018814f006a049c0598033102a47140018fe9001d00d60118011000a00d40898103199e000a01ac035001619cc0188033002201c400683c0806b00c40058673001a053c019881522ba203c3f581510eea08240088005016a001ca1a8fcd25421b2c6d691a10b4a101432a818b0e9e0b12018c023006a04ec0184039801a033400540358276002c33980bf022e0ffc0784023804604f4006800b0ce600440028149006a02fc03080f122f61a0c7738259253e0214060403580460524018c00f0016161c09e800d0ce62f7c020803a80570044002805d199e0412011c01100c614c4002800705b604b48fb8dd50006008c2a2854d1e4e03ec8924027802200140898945020d008e00880050261008605a8ca8803f00442f4806323e20bfc8bc827d01d1006e2628efb1fd5004600880350e06006c091801f001a053c03c80270fc61dec3ea401f8022006c04a80270042034c00180210366007c03a80b2803f00840d9803500160c6400f80070062029200fc3190bc601947e6929d2399006e008801b003e008623b80210259007e00d8003002200d4381800b01a6009c1e080290242135c03a925b02164ffc3ee401b802200d43818027001a053c3f1877b0036485403e401b802200d43818003029e009c00687e30ef6006c90a80288037040437f40118072006c0e587030016008c00f8147004e000c0088519009e00aa008c00f0396002c21d852d0c1e248440a880f0ef61fc4383801100de4ab40768992802306ac98b910d002101060068da48073006c00f80ad0186072c3818027008a0f0200dc01f028e009c069801b018619d43f1877b00d1006e069801f004e006c01586751b5d006e00f80d3004e4f3c33a87030072006c06340398112176c0a5401f828e009c05f80290cea007c00581cb01a620543f885db00ca003c02c81f30245007e01d8029017e051c01381ab001e161c01c800d0086032400f40398046051c0078039010202fc09181f3007606ac014860f004e14d402080458a32000a020c00f1d5200441cb93f4807302fc01d81ab0052009c09181f304361d543f4895d1c02007e00f80648047009c01c8045001a04f402b800b0e06008c03b810b008202fa041c1ab002101de02b8703008a04f40068039004e1f8c3bd807701e2364403c4077804e011409e800d00ae1c0c3f1877b0072002c03486b70eb21f8c3bd8d9102724c5a011c11f018600a4067802280af011409e8039004e072c03b80c3005205ac12e80571836027a03bc0450072009c03b810b017e01f4041807d001a04f433a882d0e56193203bc00d027a19d43f1877b00ae01a690a80ac80af00349474045808a08943814045828e00e4112800b009e015c022404f81860254027802880af00e406985250396045c08580b30016013e04d800e808b009c01c87e30ef60114056881f0245011601387e30ef601141e080be808b009c01c8d910216054c020c1ab0632004201cc02b0cea009c01d80690a4a0f0403740338c0e0232018c0d911f9009e013802d801618040074027839608942f48007006a176c0018065009e009c090812300fa25540654027804e207c3bd80310f96)) (q (ReplayFast.packedGroup 6 0x11c0268f1e806700ac0078047006601ac78f403380b6012a009c013006501160098044806b004c01a402d802600b2003c013000d0076009801c8063004c018404f80263312026c0130aa5012e0098cfa8093004c39d4037806e45da023c013067100a600980288087004c557403f80262eba01ec013008d000e0098002804b004c5e0402380262b1200fc01314dd005600081c51f6e27c442086551b7900262c2844e800b000400d80050c1e18440048adf0176002e0098d428013001400d8001001a184430786bb0012007c16d803f00160ce401e8553223a3c7c31b8022800b006c0248001004a0054021800d003e0b6c002812d241a011c00c85670039005600080490036009400a800d007f007c16d800501a600fc01c8029015e2d3201fc673152e223c5324025802a2b7c6518b6b26c214e401f8d7d023a0094002800d1a860b6c01c403f95be010c0068f6900120b6c05d812d0016350a00ac01300962b7c6a1803f0086003416d8014807f004c6a1868501a635f426b803e80970134025800d0026034c3428073007f00fc49b404d802600dc021800d05b604b48b4920d0aa60074023404b836632740258013800a004a025c67301a60f043008d828093000400d82db14e6009c006801f000a00545e14001801a186c0008017009201ac53a4049802e009c000800d0092007c16d80051e4a03945374049801a005c01380010c36007c16d8005002a2f1201dc01f05b6001400a8bc08007000c4f040018c3600040068027003e0a3c16d8a99000a0054014403980d603940138f248003003430d8001007200dc169828f05b604b401d8609003e0014563801906b232a455c85270c1e45dc4d6403b8c36000401c800f15c100e640f81c504ba1df43a081ed001a01aa000c61b0002494430d8001059a0a3c2db8611001a058c16d8a87038a01ac7784001801e000200ac06b0029000630c86210c3e186c01c868100020714013828f0b6e003400f800500762c24613861101ca01ac0b18ef88077036c8d982590eca1d9c3b7877d29c607c45b6828f001a0b6c096801f000a00dc013861124ce08c4322904f07b6012c1a3804d00210006013800d051e007c16d8005001e2a0c561888104de03949a982971e4a0a64033811b047e00048f44039804e186c34086730b0a00e401d800d009e04548f3935305ca012429c877b10220a4407e84a1003d013e3409353053209bc543403b838a4d4c14a80130b0a0714340803b0b8601266d187f8807704540138345096e14e48f340398cae1a048ec800d088e00ec013811523ce14e425c801e801300e400440438086002201dc03b0011008e06e8022808f000c51440398072028a022c0290032016c637400b8662002a021c3bb001501069fb800a807b13bc005403b8d4a002a01cc68f001500de368800a806b002c2f38bc10c022f12019c003144d00c600189a4805b000c4e7402b802e0b6a013c00b0d5a0022011c00b00121ab4010c01705b63c8c8918133026a40fc39b8fee803f028c004401d85b6039419c911c802b039479240038006121c009c009001a028a001c01300060054007801700162f042f08d43038a2f04342802905aa37141378c26802f00f400540158006001e00585e71585000e005802905aa19cc0548087000e0af40018abd24c6180400a8016800702a40438003001600a400382bd0bda178400e8bc3077a30a200ec00b000e0af416d812d005202bc16a8021003a159c71c8c12803b002c00382bd0da62bc48b48bae802f002c55785ed0bc200845624015801613bc0148f690a72479c5e24009801600f400585ed0016178416d8f11003a005c00381df0012007c87d8015000a034c01190f901ce03ac87f8641037e2a5c5428d3f15b1008e16d801f21f6001c0a18db0803f005c0ef800905b63c4400e800701de03ec87f8641037e2a5c5428ad9059a056400280d30385007600b85b703be002400682db1e22007400a801f27950056a2294db002a43e200ec00d05b616dc00b81df001200749e58f11000e008c87f80eb21f2050c71a40238016005c2db81df0012003416d801d279600dc36885e7000a0bec1c286410c6e43e40df873b22ee1b6200ecf110b6e007c6d990f901d6007200fcf1121f603ec00ec63121fd005e0039078802b03ac87f40118022005479080e72241005606f80151e49004688e8f1f01de4462003c00705b6002c00380111cb61b4c00b82fb001a007427a8f11003e0a0403d839901d603ec87c840121f5007e00586a31e22082c87c801501d643ec06a90fe803b002c357868d1e22440407780e721f6511487c400780161b4c8fd84f9000d005e00580111cb61b4c00e801f297a2f4417d8575002d00760058e5b003a007e0118286803b002c00e8e5b297a2f4417d857524d9007600580111cb617cc0948b95002247240ca801d037e002200ec00b00223ee472d85f302522f4427a84f90f4e0bec2b3801c8023002c369801109f23822008c00b0bc2004200dc5e100150046005800705b6396c00d84f500222f4200dc00b05f6001c16d8e5b004e03fc00f828528e219b433082751cf62f4c0b480031fda0b6c00d8db70c723a7a00dca6114be006c52b40278512008e13b81291729007e005801f05f6001c16d8e5b0f4229f497181dd17a615d44be804924da) (q (ReplayFast.packedGroup 3 0xe2004c00f002e005400480270075002630780190b0a005400086810056005c09686cb006e20fc42086930fce1fd40f58f3d0b41000e0158017025a003c3078037005a004c018800300020022003c01700160044007801d000e007c02480430b0a1a240008191253a1b2a00ec0170d0200043658015107e009401f80350fce02d47e640118016003c023802b002e007401180191e3e009c008911d01ba00843208e3b21ce00bc0f281dd2169008e00a80470056005c5da806b00b63c7a00ec00f002e0124013801c8017005c005802314e62a1455b800f0cea001434282cd0a4a02dc56f400b805600cc007806b0016) (ReplayFast.packedGroup 2 0x1a000c0158029025a003c07280010082011c02280272239000601480e50036003c005899f152e013ca5a868100024c22001c01b0056001c001812d000a010401e4005802e001c001800f001629cc54280050d0a4522001c0030056183c0048681000204b43658037108e3a646d1400b8056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35026 : (runProg 6 (evenMask 217) (s35026,get4 s35026 0) p35026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h63 h64 h68 h76 h79 h80 h84 h90 h93 h94 h96 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,Z7154,(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),(R Z4989 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5521 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),Z6248,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,(R Z4165 u84 84),Z7515,Z247⟩,⟨(R u90 Z1322 90),(R (R Z5108 u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2186 u122 122),(R (R Z5613 u96 96) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6700,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4455 u96 96) u117 117),(R (R Z7737 u28 28) u31 31),(R u12 Z453 12)⟩,⟨(R u65 Z1694 65),(R Z5225 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2293 u76 76),(R Z5717 u109 109),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3378,(R Z6822 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),(R Z4659 u117 117),(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨(R Z1842 u52 52),(R Z5424 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2501,Z5841,Z2501,Z2501⟩,⟨Z3619,Z6928,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7219,(R u65 Z26 65)⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨Z2030,(R Z5542 u93 93),Z2030,Z2030⟩,⟨(R u63 Z2843 63),Z6408,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z298,(R Z4222 u109 109),Z7583,Z298⟩,⟨Z1370,(R Z5129 u84 84),Z1370,Z1370⟩,⟨Z2222,(R Z5636 u96 96),Z2222,Z2222⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6737 u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4495,(R Z7778 u31 31),Z519⟩,⟨Z1740,(R (R Z5243 u96 96) u117 117),Z1740,Z1740⟩,⟨(R u62 Z2362 62),Z5745,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3446,(R (R Z6849 u31 31) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),(R Z4909 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5445,Z1894,Z1894⟩,⟨(R Z2584 u52 52),(R Z5960 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3665,Z6985,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7261 u31 31),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2073 120),(R Z5566 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6476,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4374 u93 93),Z7614,(R u71 Z329 71)⟩,⟨Z1455,(R Z5150 u84 84),Z1455,Z1455⟩,⟨Z2242,(R Z5664 u109 109),Z2242,Z2242⟩,⟨(R u126 Z3202 126),(R Z6757 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z602,(R Z4559 u109 109),Z7826,Z602⟩,⟨Z1763,(R Z5264 u117 117),Z1763,Z1763⟩,⟨Z2408,Z5772,Z2408,Z2408⟩,⟨Z3510,(R Z6875 u68 68),Z3510,Z3510⟩⟩,⟨⟨Z919,Z4931,Z919,Z919⟩,⟨Z1937,Z5467,Z1937,Z1937⟩,⟨(R Z2635 u52 52),(R Z6028 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,Z7040,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,Z7340,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1199,(R Z5064 u84 84),Z1199,Z1199⟩,⟨Z2147,(R Z5593 u96 96),Z2147,Z2147⟩,⟨(R u121 Z2957 121),(R Z6572 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4424 u96 96),(R Z7690 u28 28),Z387⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5179 u84 84) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u12 Z2260 12),Z5687,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,(R Z6798 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z680 80),(R Z4607 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1813,(R (R Z5288 u109 109) u117 117),Z1813,Z1813⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5803 u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3555,Z6898,Z3555,Z3555⟩⟩,⟨⟨Z971,(R Z4969 u93 93),Z971,Z971⟩,⟨Z1965,(R Z5490 u117 117),Z1965,Z1965⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6128,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3762,Z7120,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,Z7163,(R u1 Z13 1)⟩,⟨Z1076,(R Z4994 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5525 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z6264,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R (R Z4174 u84 84) u117 117),(R Z7526 u28 28),Z270⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5113 u84 84) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2194,(R Z5619 u96 96),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R Z6717 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4464 u96 96),(R Z7743 u28 28),(R u90 Z476 90)⟩,⟨(R u65 Z1701 65),(R Z5229 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2310,Z5723,Z2310,Z2310⟩,⟨Z3385,(R Z6832 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4675,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1847 116),(R Z5431 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z6961 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7227,(R u65 Z30 65)⟩,⟨Z1118,Z5016,Z1118,Z1118⟩,⟨(R Z2053 u56 56),(R Z5546 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6424,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4246,(R Z7590 u28 28),(R u7 Z310 7)⟩,⟨Z1375,(R Z5133 u84 84),Z1375,Z1375⟩,⟨Z2226,(R (R Z5643 u96 96) u117 117),Z2226,Z2226⟩,⟨(R u116 Z3115 116),(R Z6741 u68 68),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z543 u76 76),Z4516,Z7798,(R Z543 u76 76)⟩,⟨Z1749,Z5249,Z1749,Z1749⟩,⟨(R u62 Z2368 62),Z5755,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,(R Z6856 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z864,(R Z4914 u84 84),Z864,Z864⟩,⟨(R Z1919 u109 109),Z5449,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2589 116),(R Z5980 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3675,(R (R Z6992 u28 28) u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u84 84),Z7273,(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z5038 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5572 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2935 57),Z6504,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u93 93),Z7624,(R u7 Z335 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5155 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2248,(R Z5668 u117 117),Z2248,Z2248⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6765 u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4570,Z7845,Z621⟩,⟨Z1771,Z5270,Z1771,Z1771⟩,⟨(R u63 Z2417 63),Z5781,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,Z6885,Z3519,Z3519⟩⟩,⟨⟨Z938,(R Z4953 u96 96),Z938,Z938⟩,⟨Z1949,(R Z5473 u109 109),Z1949,Z1949⟩,⟨(R u116 Z2643 116),Z6048,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z7046,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,(R Z4123 u84 84),(R Z7364 u31 31),Z160⟩,⟨(R u120 Z1224 120),(R Z5071 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,(R Z5599 u96 96),Z2161,Z2161⟩,⟨(R u121 Z2961 121),(R Z6588 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4434 u96 96),(R Z7698 u31 31),(R u1 Z405 1)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5188 u84 84) u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2270,Z5693,Z2270,Z2270⟩,⟨Z3333,(R Z6802 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z689 80),(R Z4623 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1817,Z5296,Z1817,Z1817⟩,⟨Z2486,(R Z5817 u109 109),Z2486,Z2486⟩,⟨Z3578,Z6905,Z3578,Z3578⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4973 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1971,(R Z5499 u117 117),Z1971,Z1971⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6172,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3778,(R Z7130 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,Z7183,(R u1 Z17 1)⟩,⟨Z1082,Z5000,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5530 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6284,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z290,(R Z4183 u84 84),Z7547,Z290⟩,⟨Z1355,(R (R Z5118 u84 84) u96 96),Z1355,Z1355⟩,⟨Z2207,(R (R Z5625 u96 96) u109 109),Z2207,Z2207⟩,⟨(R u121 Z3048 121),(R (R Z6721 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4474,(R Z7750 u28 28),(R u90 Z486 90)⟩,⟨Z1712,(R Z5235 u96 96),Z1712,Z1712⟩,⟨(R Z2320 u61 61),(R (R Z5728 u109 109) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3422,(R (R (R Z6839 u28 28) u31 31) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z827 1),(R Z4695 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1858 116),(R (R Z5435 u96 96) u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2541 121),Z5878,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z6972 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7243,(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),Z5022,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2059 120),(R Z5553 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6440,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4320 u96 96),(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨Z1388,(R (R Z5140 u84 84) u109 109),Z1388,Z1388⟩,⟨Z2233,Z5654,Z2233,Z2233⟩,⟨(R u62 Z3191 62),(R Z6745 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z550 12),Z4528,Z7803,(R u12 Z550 12)⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u126 Z2391 126),(R Z5761 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R Z6860 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z897,Z4922,Z897,Z897⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5456 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2602 116),(R (R Z5996 u31 31) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,(R Z7003 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u93 93),Z7284,(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5047 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z5579 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z6517,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4396 u93 93),Z7639,(R u7 Z341 7)⟩,⟨(R u62 Z1510 62),(R (R Z5166 u84 84) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2252 12),Z5674,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6771 u68 68),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4583,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1790,Z5275,Z1790,Z1790⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5791 u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3527,Z6890,Z3527,Z3527⟩⟩,⟨⟨Z943,Z4957,Z943,Z943⟩,⟨Z1954,(R Z5477 u117 117),Z1954,Z1954⟩,⟨(R u116 Z2649 116),Z6060,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3739,Z7088,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4146 u84 84),Z7493,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1256 u26 26),(R (R Z5094 u84 84) u109 109),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2169,(R Z5603 u96 96),Z2169,Z2169⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6636,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4443 u96 96),Z7713,(R u65 Z422 65)⟩,⟨(R u1 Z1668 1),Z5212,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2276,(R Z5703 u117 117),Z2276,Z2276⟩,⟨Z3351,(R (R Z6809 u31 31) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4635 u109 109) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1822,Z5305,Z1822,Z1822⟩,⟨(R u80 Z2490 80),(R Z5823 u109 109),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3593,Z6912,Z3593,Z3593⟩⟩,⟨⟨Z1023,(R Z4980 u96 96),Z1023,Z1023⟩,⟨Z1975,(R (R Z5511 u93 93) u96 96),Z1975,Z1975⟩,⟨Z2723,(R Z6196 u28 28),Z2723,Z2723⟩,⟨Z3784,(R Z7141 u31 31),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7208,(R u65 Z21 65)⟩,⟨Z1100,Z5005,Z1100,Z1100⟩,⟨(R u71 Z2021 71),(R Z5536 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6376,Z2825,Z2825⟩⟩,⟨⟨Z294,Z4207,(R Z7568 u28 28),Z294⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2217,(R (R Z5630 u96 96) u109 109),Z2217,Z2217⟩,⟨Z3071,(R Z6726 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z497 12),(R Z4482 u109 109),(R Z7769 u31 31),(R u12 Z497 12)⟩,⟨Z1729,(R (R Z5239 u96 96) u109 109),Z1729,Z1729⟩,⟨(R u62 Z2354 62),Z5736,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3434,(R (R Z6844 u28 28) u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z845 65),(R Z4716 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R (R Z5439 u96 96) u117 117),Z1876,Z1876⟩,⟨(R Z2556 u117 117),(R Z5918 u31 31),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,Z6978,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z5027,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2068 120),(R (R Z5560 u93 93) u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6460 u31 31),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4334,Z7607,(R u71 Z322 71)⟩,⟨Z1392,(R (R Z5144 u84 84) u117 117),Z1392,Z1392⟩,⟨Z2238,Z5658,Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R Z6753 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z4539 u117 117),Z7818,(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1759,(R Z5260 u109 109),Z1759,Z1759⟩,⟨Z2401,(R Z5766 u109 109),Z2401,Z2401⟩,⟨Z3505,(R Z6866 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z909,Z4926,Z909,Z909⟩,⟨Z1927,Z5462,Z1927,Z1927⟩,⟨Z2629,(R Z6008 u68 68),Z2629,Z2629⟩,⟨Z3708,Z7017,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R Z7333 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R (R Z5059 u84 84) u93 93),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5589 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6548 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4415 u93 93),Z7660,(R u71 Z364 71)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5173 u84 84),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2256,(R Z5681 u109 109),Z2256,Z2256⟩,⟨Z3318,(R Z6793 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z676 u16 16),Z4598,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1797,Z5283,Z1797,Z1797⟩,⟨Z2459,Z5797,Z2459,Z2459⟩,⟨Z3534,Z6894,Z3534,Z3534⟩⟩,⟨⟨(R Z964 u84 84),Z4964,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,(R Z5483 u109 109),Z1960,Z1960⟩,⟨Z2665,Z6084,Z2665,Z2665⟩,⟨Z3756,Z7100,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4154 u84 84),(R Z7503 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R (R Z5609 u96 96) u109 109),Z2177,Z2177⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6664,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4448 u96 96),(R (R Z7733 u28 28) u31 31),(R u65 Z430 65)⟩,⟨(R u1 Z1677 1),Z5220,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2285,Z5711,Z2285,Z2285⟩,⟨Z3372,(R Z6814 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z799 80),(R Z4644 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1829,(R Z5420 u93 93),Z1829,Z1829⟩,⟨Z2497,(R Z5830 u109 109),Z2497,Z2497⟩,⟨Z3614,(R Z6923 u31 31),Z3614,Z3614⟩⟩,⟨⟨Z1044,(R Z4984 u96 96),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R (R Z5515 u93 93) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2743 u61 61),Z6224,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3792,Z7148,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z7155,(R u1 Z6 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4991,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5522 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2780 62),Z6252,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z267,(R Z4166 u84 84),Z7516,Z267⟩,⟨(R u90 Z1328 90),(R (R Z5109 u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2187 u122 122),(R Z5615 u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6708,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4456 u96 96) u117 117),(R (R Z7738 u28 28) u31 31),(R u12 Z455 12)⟩,⟨(R u65 Z1695 65),(R Z5226 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2294 u76 76),Z5718,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,(R (R Z6829 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨(R (R u80 (R (R Z809 u76 76) u79 79) 80) u96 96),(R Z4660 u117 117),(R (R u80 (R (R Z809 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z809 u76 76) u79 79) 80) u96 96)⟩,⟨(R Z1844 u52 52),(R Z5425 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2507,(R Z5843 u117 117),Z2507,Z2507⟩,⟨Z3620,(R Z6950 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7220,(R u65 Z27 65)⟩,⟨Z1108,(R Z5013 u109 109),Z1108,Z1108⟩,⟨Z2041,(R (R Z5543 u93 93) u109 109),Z2041,Z2041⟩,⟨(R Z2848 u56 56),(R Z6412 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4223 u109 109),Z7584,(R u7 Z304 7)⟩,⟨Z1372,(R (R Z5130 u84 84) u109 109),Z1372,Z1372⟩,⟨Z2223,(R Z5638 u96 96),Z2223,Z2223⟩,⟨(R u116 Z3105 116),(R (R Z6738 u28 28) u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z535,Z4506,(R Z7787 u31 31),Z535⟩,⟨Z1743,(R Z5245 u96 96),Z1743,Z1743⟩,⟨(R u62 Z2364 62),(R Z5748 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,(R (R Z6851 u31 31) u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z854 65),(R Z4910 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5446 u109 109),Z1895,Z1895⟩,⟨Z2585,(R Z5964 u68 68),Z2585,Z2585⟩,⟨Z3668,Z6986,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7265,(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z5034 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2076 120),(R Z5567 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2924 120),Z6484,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4376 u93 93),Z7615,(R u71 Z332 71)⟩,⟨Z1464,(R Z5151 u84 84),Z1464,Z1464⟩,⟨Z2245,Z5665,Z2245,Z2245⟩,⟨(R u126 Z3207 126),(R Z6759 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,(R Z4560 u109 109),Z7827,Z606⟩,⟨Z1764,Z5266,Z1764,Z1764⟩,⟨(R u63 Z2411 63),Z5774,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3512,(R Z6877 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z922,(R Z4933 u117 117),Z922,Z922⟩,⟨Z1942,Z5468,Z1942,Z1942⟩,⟨(R Z2637 u52 52),Z6029,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z7043 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u117 117),Z7342,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5065 u84 84) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,(R (R Z5594 u96 96) u117 117),Z2151,Z2151⟩,⟨(R u121 Z2958 121),(R Z6576 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4426 u96 96),(R Z7693 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5181 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u12 Z2261 12),Z5688,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3326,(R Z6799 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z682 80),(R Z4608 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1814,(R Z5290 u109 109),Z1814,Z1814⟩,⟨Z2481,Z5805,Z2481,Z2481⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨Z973,(R Z4970 u93 93),Z973,Z973⟩,⟨Z1966,Z5492,Z1966,Z1966⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6132 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3763,Z7121,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,Z7164,(R u1 Z14 1)⟩,⟨Z1077,Z4995,Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5526 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z6268,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z287,(R (R Z4175 u84 84) u117 117),(R Z7535 u31 31),Z287⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5115 u84 84) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2196,(R Z5620 u96 96),Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R Z6718 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4470,(R Z7744 u28 28),(R u90 Z483 90)⟩,⟨(R u65 Z1703 65),(R Z5230 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2316 u61 61),(R Z5725 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3386,(R Z6833 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z821 1),(R Z4679 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1849,(R Z5432 u96 96),Z1849,Z1849⟩,⟨(R u57 Z2521 57),(R Z5858 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,Z6964,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7238 u28 28),(R u65 Z31 65)⟩,⟨Z1121,(R Z5017 u117 117),Z1121,Z1121⟩,⟨(R Z2054 u56 56),(R (R Z5547 u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6428,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4247,(R Z7591 u28 28),(R u7 Z314 7)⟩,⟨Z1379,(R (R Z5134 u84 84) u117 117),Z1379,Z1379⟩,⟨Z2228,(R Z5645 u96 96),Z2228,Z2228⟩,⟨Z3116,(R Z6742 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4518,Z7799,(R (R Z544 u76 76) u79 79)⟩,⟨Z1750,(R Z5250 u109 109),Z1750,Z1750⟩,⟨(R u126 Z2386 126),Z5756,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z6857 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z877,(R Z4916 u84 84),Z877,Z877⟩,⟨(R Z1920 u117 117),(R Z5450 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2596,(R Z5984 u68 68),Z2596,Z2596⟩,⟨Z3677,(R Z6995 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3939,Z7274,(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z5040,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5573 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2937 57),Z6508,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4391 u93 93) u109 109),Z7627,(R u7 Z337 7)⟩,⟨(R Z1472 u61 61),(R Z5160 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u12 Z2249 12),Z5670,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6766 u68 68),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,Z4571,Z623,Z623⟩,⟨Z1773,Z5271,Z1773,Z1773⟩,⟨Z2423,(R Z5784 u117 117),Z2423,Z2423⟩,⟨Z3521,Z6887,Z3521,Z3521⟩⟩,⟨⟨Z940,Z4954,Z940,Z940⟩,⟨Z1951,Z5474,Z1951,Z1951⟩,⟨(R u116 Z2645 116),Z6052,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3735,Z7048,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4124 u84 84),Z7372,(R u12 Z161 12)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5089 u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2162,(R (R Z5600 u96 96) u109 109),Z2162,Z2162⟩,⟨(R u121 Z2962 121),(R Z6592 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4435 u96 96),(R Z7701 u31 31),(R u65 Z415 65)⟩,⟨Z1659,(R Z5208 u93 93),Z1659,Z1659⟩,⟨Z2271,(R Z5694 u117 117),Z2271,Z2271⟩,⟨Z3337,(R Z6803 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z691 80),(R Z4624 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1818,Z5298,Z1818,Z1818⟩,⟨(R u80 Z2487 80),(R Z5818 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3579,Z6906,Z3579,Z3579⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z4975 u93 93) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1972,(R Z5504 u117 117),Z1972,Z1972⟩,⟨(R u116 Z2706 116),Z6184,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3780,(R Z7132 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z7202,(R u1 Z18 1)⟩,⟨Z1083,Z5002,Z1083,Z1083⟩,⟨(R u71 Z2016 71),(R Z5532 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),Z6292,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4184 u84 84),Z7548,Z291⟩,⟨Z1361,(R (R (R Z5119 u84 84) u96 96) u109 109),Z1361,Z1361⟩,⟨Z2210,(R (R Z5626 u96 96) u109 109),Z2210,Z2210⟩,⟨(R u121 Z3058 121),(R Z6723 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4475,(R Z7753 u28 28),(R Z488 u76 76)⟩,⟨Z1723,(R Z5236 u96 96),Z1723,Z1723⟩,⟨(R Z2321 u61 61),(R Z5730 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R (R Z6840 u28 28) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z828 1),Z4702,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 Z1861 116),(R Z5436 u96 96),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2542 121),Z5886,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z6973 u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7244,Z35⟩,⟨(R Z1127 u94 94),Z5023,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2061,(R Z5554 u93 93),Z2061,Z2061⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6448,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4322,(R Z7596 u28 28),(R u71 Z318 71)⟩,⟨Z1389,(R Z5141 u84 84),Z1389,Z1389⟩,⟨Z2234,(R Z5655 u109 109),Z2234,Z2234⟩,⟨(R u62 Z3192 62),(R Z6747 u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4530,Z7808,(R u12 Z555 12)⟩,⟨Z1756,(R Z5254 u117 117),Z1756,Z1756⟩,⟨(R u126 Z2393 126),(R Z5762 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R Z6862 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u90 Z899 90),(R Z4923 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨Z2605,(R Z6000 u68 68),Z2605,Z2605⟩,⟨Z3696,(R Z7005 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4071 u96 96),Z7286,(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5049,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z6524,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4403 u93 93),(R Z7648 u28 28),(R u7 Z344 7)⟩,⟨(R u62 Z1515 62),(R (R Z5167 u84 84) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2253,Z5675,Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R Z6772 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4590 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1791,Z5278,Z1791,Z1791⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5792 u109 109) u117 117),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3528,(R Z6891 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z954,(R Z4958 u109 109),Z954,Z954⟩,⟨Z1955,Z5479,Z1955,Z1955⟩,⟨Z2655,(R Z6068 u31 31),Z2655,Z2655⟩,⟨Z3741,Z7090,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4147 u84 84),Z7494,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5097 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2171,(R (R Z5604 u96 96) u117 117),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6644,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4445 u96 96),Z7714,(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5214 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2279,Z5708,Z2279,Z2279⟩,⟨Z3353,(R Z6810 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4636 u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z5308 u117 117),Z1823,Z1823⟩,⟨Z2491,(R (R Z5824 u109 109) u117 117),Z2491,Z2491⟩,⟨Z3595,Z6919,Z3595,Z3595⟩⟩,⟨⟨Z1032,(R Z4981 u96 96),Z1032,Z1032⟩,⟨Z1976,(R (R Z5512 u93 93) u96 96),Z1976,Z1976⟩,⟨Z2735,(R Z6200 u31 31),Z2735,Z2735⟩,⟨Z3786,Z7145,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7211,(R u65 Z22 65)⟩,⟨Z1101,Z5006,Z1101,Z1101⟩,⟨(R u71 Z2022 71),(R Z5537 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2836 63),Z6380,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z295,Z4208,(R Z7578 u28 28),Z295⟩,⟨(R Z1365 u28 28),(R (R Z5125 u84 84) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2219,(R Z5632 u96 96),Z2219,Z2219⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6731 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4486,(R Z7771 u31 31),(R u12 Z499 12)⟩,⟨Z1734,(R Z5240 u96 96),Z1734,Z1734⟩,⟨(R u62 Z2356 62),Z5738,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3437,(R (R Z6845 u28 28) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z847 65),(R Z4904 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5441 u96 96),Z1879,Z1879⟩,⟨Z2560,Z5930,Z2560,Z2560⟩,⟨Z3658,Z6979,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7253 u28 28),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5029 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2070 120),(R (R Z5561 u93 93) u109 109),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2920 120),Z6464,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4343,Z7608,(R u71 Z325 71)⟩,⟨Z1393,(R Z5146 u84 84),Z1393,Z1393⟩,⟨Z2239,(R Z5659 u117 117),Z2239,Z2239⟩,⟨(R u126 Z3197 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z4540 u117 117),Z7819,(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1760,Z5261,Z1760,Z1760⟩,⟨Z2402,Z5768,Z2402,Z2402⟩,⟨Z3506,(R Z6868 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u90 Z910 90),Z4927,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1928,Z5464,Z1928,Z1928⟩,⟨Z2630,(R Z6012 u68 68),Z2630,Z2630⟩,⟨Z3710,Z7018,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4091 u109 109),Z7335,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1187,(R (R Z5060 u84 84) u96 96),Z1187,Z1187⟩,⟨(R Z2131 u109 109),(R (R Z5590 u96 96) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2954 121),(R Z6552 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4416 u93 93),Z7668,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R Z5174 u84 84) u117 117),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u12 Z2257 12),(R Z5682 u109 109),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,(R Z6794 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z677,Z4602,Z677,Z677⟩,⟨Z1799,(R Z5285 u109 109),Z1799,Z1799⟩,⟨(R Z2475 u64 64),(R Z5798 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4966 u93 93) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,(R Z5486 u109 109),Z1961,Z1961⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6092,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3758,Z7102,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4158 u84 84) u109 109),Z7508,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5103 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z5610 u96 96),Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4450 u96 96),(R (R Z7734 u28 28) u31 31),(R u65 Z431 65)⟩,⟨(R u1 Z1678 1),(R (R Z5222 u93 93) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2290 u76 76),Z5712,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3373,(R Z6815 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R (R u80 (R (R Z805 u76 76) u79 79) 80) u96 96),Z4651,(R (R u80 (R (R Z805 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z805 u76 76) u79 79) 80) u96 96)⟩,⟨Z1831,(R Z5421 u93 93),Z1831,Z1831⟩,⟨(R u80 Z2498 80),(R (R Z5833 u109 109) u117 117),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3615,Z6924,Z3615,Z3615⟩⟩,⟨⟨Z1046,(R Z4985 u96 96),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R (R Z5516 u93 93) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2744 u61 61),Z6232,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3801,Z7151,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,Z7157,(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4992,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5523 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2781 62),(R Z6256 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,(R Z4170 u84 84),Z7518,Z268⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5110 u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),(R (R Z5617 u96 96) u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6713 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4462 u96 96),(R (R Z7740 u28 28) u31 31),(R u90 Z472 90)⟩,⟨(R u65 Z1698 65),(R (R Z5227 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2299,Z5719,Z2299,Z2299⟩,⟨Z3382,(R (R Z6830 u31 31) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z811,Z4666,Z811,Z811⟩,⟨Z1845,(R (R Z5427 u93 93) u117 117),Z1845,Z1845⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z6955,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7222,(R u65 Z28 65)⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨(R Z2051 u56 56),(R Z5544 u93 93),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2857 120),(R Z6416 u31 31),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R (R Z7588 u28 28) u31 31),(R u7 Z306 7)⟩,⟨Z1373,(R Z5131 u84 84),Z1373,Z1373⟩,⟨Z2224,(R (R Z5639 u96 96) u117 117),Z2224,Z2224⟩,⟨(R u116 Z3106 116),(R (R Z6739 u31 31) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4508,(R Z7788 u31 31),(R (R Z540 u76 76) u79 79)⟩,⟨Z1744,Z5247,Z1744,Z1744⟩,⟨(R u62 Z2365 62),(R Z5753 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R (R Z6852 u31 31) u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z856 65),(R Z4911 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5447,Z1897,Z1897⟩,⟨(R Z2586 u52 52),(R Z5968 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3670,Z6987,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7267,(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),Z5036,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R (R Z5568 u93 93) u117 117),Z2078,Z2078⟩,⟨(R u120 Z2928 120),Z6492,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4383 u93 93),Z7620,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5152 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u12 Z2246 12),Z5666,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6760 u68 68),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z609,Z4566,Z7837,Z609⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨(R u63 Z2413 63),(R Z5775 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3515,(R Z6878 u68 68),Z3515,Z3515⟩⟩,⟨⟨Z926,Z4935,Z926,Z926⟩,⟨Z1945,(R Z5469 u117 117),Z1945,Z1945⟩,⟨(R u116 Z2640 116),Z6032,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3719,(R Z7044 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4115,(R Z7356 u28 28),(R u12 Z156 12)⟩,⟨(R Z1206 u56 56),(R Z5068 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2157,(R Z5596 u96 96),Z2157,Z2157⟩,⟨(R u121 Z2959 121),(R Z6580 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4430 u96 96),(R Z7696 u28 28),(R u1 Z395 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z5183 u84 84) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u12 Z2262 12),(R Z5689 u117 117),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3327,(R Z6800 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z683,Z4614,Z683,Z683⟩,⟨Z1815,Z5292,Z1815,Z1815⟩,⟨Z2482,(R Z5807 u117 117),Z2482,Z2482⟩,⟨Z3574,Z6901,Z3574,Z3574⟩⟩,⟨⟨Z976,(R (R Z4971 u93 93) u109 109),Z976,Z976⟩,⟨Z1968,(R Z5495 u117 117),Z1968,Z1968⟩,⟨(R u116 Z2700 116),(R Z6136 u31 31),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3775,Z7123,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,Z7166,(R u1 Z15 1)⟩,⟨Z1078,Z4997,Z1078,Z1078⟩,⟨(R u71 Z2010 71),(R Z5527 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6272,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z288,(R (R Z4176 u84 84) u117 117),Z7539,Z288⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5116 u84 84) u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2198,(R (R Z5621 u96 96) u117 117),Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R Z6719 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4471,(R Z7747 u28 28),Z484⟩,⟨(R u65 Z1704 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2318 u61 61),(R Z5726 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3388,(R Z6834 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),Z4686,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1850 116),(R Z5433 u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2522 57),(R Z5864 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3644,Z6965,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7239 u31 31),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z5019,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u56 56),(R Z5549 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2908 120),Z6432,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R Z7592 u28 28),(R u7 Z315 7)⟩,⟨Z1384,(R Z5136 u84 84),Z1384,Z1384⟩,⟨Z2230,(R (R Z5648 u96 96) u117 117),Z2230,Z2230⟩,⟨(R u116 Z3117 116),(R Z6743 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4523 u109 109),Z7800,(R Z545 u79 79)⟩,⟨Z1752,Z5251,Z1752,Z1752⟩,⟨(R u126 Z2388 126),(R Z5757 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,(R Z6858 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4917 u84 84) u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5452,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2598 116),(R Z5988 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,(R Z6997 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4051 u84 84),Z7275,(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z5043 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5575 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z6512,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4392 u93 93) u109 109),(R Z7633 u28 28),(R u7 Z338 7)⟩,⟨(R u62 Z1504 62),(R Z5163 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2250,(R Z5672 u109 109),Z2250,Z2250⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6767 u68 68),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R Z4575 u117 117),Z625,Z625⟩,⟨Z1787,Z5272,Z1787,Z1787⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5789 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨Z941,Z4955,Z941,Z941⟩,⟨Z1952,Z5475,Z1952,Z1952⟩,⟨(R u116 Z2646 116),Z6056,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,Z7060,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4139 u84 84) u96 96),Z7384,Z164⟩,⟨Z1235,(R Z5090 u84 84),Z1235,Z1235⟩,⟨Z2164,(R Z5601 u96 96),Z2164,Z2164⟩,⟨(R u121 Z2963 121),(R Z6600 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4439 u96 96) u109 109),Z7705,(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z5209 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2273,Z5696,Z2273,Z2273⟩,⟨Z3339,(R Z6807 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z693 80),(R Z4627 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1819,(R Z5299 u117 117),Z1819,Z1819⟩,⟨Z2488,(R (R Z5819 u109 109) u117 117),Z2488,Z2488⟩,⟨Z3589,(R Z6907 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z4977 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1973,(R (R Z5509 u93 93) u96 96),Z1973,Z1973⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6188,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3782,(R Z7133 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,Z7203,(R u65 Z19 65)⟩,⟨Z1088,Z5003,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R Z5534 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z6360,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,(R Z4203 u96 96),Z7557,Z292⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5121 u84 84) u96 96),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2212,(R (R Z5627 u96 96) u109 109),Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R Z6724 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4476,(R Z7754 u28 28),Z493⟩,⟨Z1724,(R Z5237 u96 96),Z1724,Z1724⟩,⟨Z2348,Z5732,Z2348,Z2348⟩,⟨Z3425,(R (R Z6841 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u68 68),(R Z5437 u96 96),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2547 121),Z5890,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z6975,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R (R Z7248 u28 28) u31 31),(R u1 Z36 1)⟩,⟨(R Z1128 u94 94),Z5024,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u120 Z2064 120),(R Z5557 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2914 120),Z6452,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4326,(R Z7597 u31 31),(R u71 Z319 71)⟩,⟨Z1390,(R Z5142 u84 84),Z1390,Z1390⟩,⟨Z2236,Z5656,Z2236,Z2236⟩,⟨(R u62 Z3193 62),(R Z6750 u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4531,Z7809,(R u12 Z561 12)⟩,⟨Z1757,Z5256,Z1757,Z1757⟩,⟨(R u126 Z2394 126),(R Z5763 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z6864 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z907 90),(R Z4924 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨(R Z2611 u122 122),(R Z6004 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3706,Z7009,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,Z4074,(R Z7322 u28 28),Z88⟩,⟨(R u71 Z1174 71),(R Z5052 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5587 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z6532,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4407 u93 93) u117 117),(R Z7651 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u62 Z1516 62),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2254,Z5678,Z2254,Z2254⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6773 u68 68),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z652,Z4594,Z652,Z652⟩,⟨Z1793,Z5279,Z1793,Z1793⟩,⟨Z2454,(R Z5794 u109 109),Z2454,Z2454⟩,⟨Z3530,(R Z6892 u31 31),Z3530,Z3530⟩⟩,⟨⟨Z958,Z4959,Z958,Z958⟩,⟨Z1956,(R Z5481 u109 109),Z1956,Z1956⟩,⟨Z2658,Z6076,Z2658,Z2658⟩,⟨Z3752,(R Z7097 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4150 u84 84),Z7496,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5098 u84 84) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2173,(R Z5606 u96 96),Z2173,Z2173⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6652,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4446 u96 96),Z7723,(R u65 Z427 65)⟩,⟨(R u1 Z1674 1),Z5216,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2280,(R Z5709 u109 109),Z2280,Z2280⟩,⟨Z3357,(R Z6811 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R Z4642 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z5418 u93 93) u96 96),Z1825,Z1825⟩,⟨(R u80 Z2493 80),(R Z5826 u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3596,Z6920,Z3596,Z3596⟩⟩,⟨⟨Z1038,(R Z4982 u96 96),Z1038,Z1038⟩,⟨Z1977,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1977,Z1977⟩,⟨(R Z2740 u61 61),Z6212,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3787,Z7146,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7216,(R u65 Z23 65)⟩,⟨Z1102,(R Z5008 u117 117),Z1102,Z1102⟩,⟨(R u71 Z2023 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2839 63),Z6400,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z296,Z4212,(R Z7579 u31 31),Z296⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5127 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2220,(R Z5633 u96 96),Z2220,Z2220⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6734 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4490,(R Z7772 u31 31),(R u12 Z500 12)⟩,⟨Z1735,(R Z5241 u96 96),Z1735,Z1735⟩,⟨(R u62 Z2358 62),(R Z5739 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3439,(R (R Z6847 u28 28) u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4907 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨(R Z2581 u52 52),Z5950,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3661,(R Z6983 u31 31),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7258 u31 31),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5030 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2071,Z2071⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6468,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4351,Z7612,(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R Z5148 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2240,Z5661,Z2240,Z2240⟩,⟨(R u126 Z3198 126),(R (R Z6755 u31 31) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4546,Z7823,(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1761,Z5262,Z1761,Z1761⟩,⟨(R u63 Z2404 63),Z5769,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3508,(R Z6869 u68 68),Z3508,Z3508⟩⟩,⟨⟨(R Z913 u84 84),(R Z4929 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1929,(R Z5465 u109 109),Z1929,Z1929⟩,⟨Z2632,(R Z6016 u68 68),Z2632,Z2632⟩,⟨Z3712,Z7031,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,Z7338,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R Z5061 u84 84),Z1193,Z1193⟩,⟨Z2136,(R Z5591 u96 96),Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z6560 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4422 u96 96),(R (R Z7688 u28 28) u31 31),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5176 u84 84),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u12 Z2258 12),(R (R Z5683 u109 109) u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3320,(R Z6795 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z678 u16 16),Z4603,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1805,(R Z5286 u109 109),Z1805,Z1805⟩,⟨(R (R Z2477 u16 16) u64 64),Z5800,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,Z6896,Z3546,Z3546⟩⟩,⟨⟨(R Z967 u84 84),(R Z4967 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,Z5488,Z1962,Z1962⟩,⟨(R u116 Z2694 116),Z6108,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3759,Z7104,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4159 u84 84) u109 109),(R Z7512 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1316 90),(R (R Z5105 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2183 u122 122),(R Z5611 u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3021 57),Z6680,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4451 u96 96),(R (R Z7735 u28 28) u31 31),Z436⟩,⟨(R u65 Z1689 65),(R Z5223 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2291 u76 76),(R Z5713 u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3375,(R Z6818 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z4654,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1833,(R Z5422 u93 93),Z1833,Z1833⟩,⟨(R u80 Z2499 80),Z5838,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3616,Z6925,Z3616,Z3616⟩⟩,⟨⟨Z1049,(R Z4986 u96 96),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2745 u61 61),Z6240,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,Z7152,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7158,(R u1 Z12 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4993,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),(R Z6260 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R Z4171 u84 84),(R (R Z7522 u28 28) u31 31),Z269⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,(R Z5618 u96 96),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z6715 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4463 u96 96),(R Z7741 u28 28),Z473⟩,⟨(R u65 Z1700 65),(R Z5228 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2302,(R Z5721 u117 117),Z2302,Z2302⟩,⟨Z3384,(R Z6831 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,(R Z5429 u93 93),Z1846,Z1846⟩,⟨(R u57 Z2512 57),(R Z5848 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z6959,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7223,(R u65 Z29 65)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨Z2052,(R Z5545 u93 93),Z2052,Z2052⟩,⟨(R u120 Z2858 120),Z6420,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),(R Z7589 u28 28),(R u7 Z308 7)⟩,⟨Z1374,(R Z5132 u84 84),Z1374,Z1374⟩,⟨Z2225,(R Z5641 u96 96),Z2225,Z2225⟩,⟨(R u116 Z3114 116),(R Z6740 u68 68),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4514,Z7797,(R (R Z541 u76 76) u79 79)⟩,⟨Z1746,Z5248,Z1746,Z1746⟩,⟨(R u62 Z2367 62),Z5754,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,(R (R Z6853 u31 31) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z859,(R (R Z4913 u84 84) u109 109),Z859,Z859⟩,⟨Z1898,Z5448,Z1898,Z1898⟩,⟨(R u116 Z2587 116),(R Z5976 u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3671,Z6988,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7268,(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),Z5037,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5570 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2933 57),(R Z6500 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z334,(R Z4386 u93 93),Z7623,Z334⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5153 u84 84) u117 117),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2247,Z5667,Z2247,Z2247⟩,⟨(R u63 Z3228 63),(R Z6761 u68 68),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z615,Z4567,Z7839,Z615⟩,⟨Z1768,(R Z5269 u109 109),Z1768,Z1768⟩,⟨(R u63 Z2415 63),Z5777,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z6884,Z3517,Z3517⟩⟩,⟨⟨Z932,(R Z4952 u93 93),Z932,Z932⟩,⟨Z1948,Z5471,Z1948,Z1948⟩,⟨(R u116 Z2642 116),Z6040,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3722,Z7045,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4121 u84 84),(R Z7357 u28 28),(R u12 Z159 12)⟩,⟨(R u120 Z1212 120),(R (R Z5069 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2159,(R Z5598 u96 96),Z2159,Z2159⟩,⟨(R u121 Z2960 121),(R Z6584 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4431 u96 96),(R Z7697 u31 31),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z5185 u84 84),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2269,Z5691,Z2269,Z2269⟩,⟨Z3328,(R Z6801 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z687,Z4615,Z687,Z687⟩,⟨Z1816,(R Z5294 u117 117),Z1816,Z1816⟩,⟨Z2485,(R Z5812 u117 117),Z2485,Z2485⟩,⟨Z3575,Z6903,Z3575,Z3575⟩⟩,⟨⟨Z982,(R Z4972 u93 93),Z982,Z982⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6168,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3776,(R (R Z7128 u28 28) u31 31),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7167,(R u1 Z16 1)⟩,⟨Z1079,(R Z4998 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6276,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z289,(R Z4182 u84 84),Z7541,Z289⟩,⟨Z1341,(R (R Z5117 u84 84) u96 96),Z1341,Z1341⟩,⟨Z2200,(R Z5623 u96 96),Z2200,Z2200⟩,⟨(R u121 Z3047 121),(R Z6720 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4472,(R Z7749 u28 28),(R u90 Z485 90)⟩,⟨Z1706,(R Z5233 u93 93),Z1706,Z1706⟩,⟨(R Z2319 u61 61),(R Z5727 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3390,(R Z6835 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),Z4687,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1852 116),(R Z5434 u96 96),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2535 121),(R Z5874 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z6968,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7241,(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R Z5021 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,(R Z5552 u93 93),Z2058,Z2058⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6436,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4319 u96 96),(R Z7593 u28 28),(R u7 Z316 7)⟩,⟨Z1386,(R Z5138 u84 84),Z1386,Z1386⟩,⟨Z2232,Z5653,Z2232,Z2232⟩,⟨(R Z3120 u122 122),(R Z6744 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4524 u109 109),Z7802,(R u12 Z548 12)⟩,⟨Z1753,Z5252,Z1753,Z1753⟩,⟨(R u126 Z2390 126),Z5759,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,(R Z6859 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u90 Z895 90),(R Z4919 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5454,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 Z2599 116),(R (R Z5992 u28 28) u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3690,(R Z7000 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,Z7283,(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2105,(R (R Z5577 u93 93) u117 117),Z2105,Z2105⟩,⟨(R u57 Z2940 57),Z6516,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4394 u93 93),(R Z7634 u31 31),(R u7 Z340 7)⟩,⟨(R u62 Z1509 62),(R (R Z5165 u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2251 12),Z5673,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6768 u68 68),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4582,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1788,(R Z5273 u117 117),Z1788,Z1788⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5790 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3525,Z6889,Z3525,Z3525⟩⟩,⟨⟨Z942,Z4956,Z942,Z942⟩,⟨Z1953,Z5476,Z1953,Z1953⟩,⟨(R u116 Z2647 116),Z6057,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3738,Z7062,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R Z4142 u84 84),(R Z7491 u28 28),Z194⟩,⟨(R u57 Z1248 57),(R Z5092 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R Z5602 u96 96),Z2166,Z2166⟩,⟨(R (R u121 Z2964 121) u122 122),Z6632,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4442 u96 96),Z7707,(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z5210,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2274,(R Z5698 u117 117),Z2274,Z2274⟩,⟨Z3341,(R (R Z6808 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z696,(R Z4631 u109 109),Z696,Z696⟩,⟨Z1820,Z5301,Z1820,Z1820⟩,⟨(R u80 Z2489 80),(R Z5821 u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3591,Z6910,Z3591,Z3591⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z4979 u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1974,(R (R Z5510 u93 93) u96 96),Z1974,Z1974⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6192,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3783,(R Z7140 u31 31),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,Z7204,(R u65 Z20 65)⟩,⟨Z1098,(R Z5004 u109 109),Z1098,Z1098⟩,⟨(R u71 Z2019 71),(R Z5535 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),(R Z6368 u31 31),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4206,Z7561,Z293⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5122 u84 84) u96 96),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2216,(R (R (R Z5628 u96 96) u109 109) u117 117),Z2216,Z2216⟩,⟨(R u121 Z3060 121),(R Z6725 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4478,(R Z7759 u28 28),(R u12 Z496 12)⟩,⟨Z1726,(R Z5238 u96 96),Z1726,Z1726⟩,⟨(R u62 Z2351 62),(R Z5734 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R (R Z6843 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5438 u96 96),Z1871,Z1871⟩,⟨(R u121 Z2548 121),Z5906,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,Z6976,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7249 u28 28),(R u1 Z37 1)⟩,⟨Z1129,(R Z5025 u117 117),Z1129,Z1129⟩,⟨Z2067,(R (R Z5559 u93 93) u109 109),Z2067,Z2067⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4330,Z7605,(R u71 Z321 71)⟩,⟨Z1391,(R Z5143 u84 84),Z1391,Z1391⟩,⟨Z2237,Z5657,Z2237,Z2237⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6751 u68 68),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),Z4535,Z7812,(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨Z1758,Z5258,Z1758,Z1758⟩,⟨(R Z2396 u109 109),(R (R Z5764 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,(R Z6865 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u90 Z908 90),Z4925,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1926,(R Z5460 u117 117),Z1926,Z1926⟩,⟨Z2613,(R Z6005 u68 68),Z2613,Z2613⟩,⟨Z3707,Z7011,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,Z7325,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5058 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5588 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R (R Z6536 u28 28) u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4408 u93 93) u117 117),(R Z7656 u31 31),(R u71 Z363 71)⟩,⟨(R u62 Z1520 62),(R (R Z5170 u84 84) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2255 12),(R Z5680 u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,(R Z6774 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z675 u16 16),Z4595,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1796,Z5280,Z1796,Z1796⟩,⟨Z2455,Z5796,Z2455,Z2455⟩,⟨Z3531,Z6893,Z3531,Z3531⟩⟩,⟨⟨Z961,Z4960,Z961,Z961⟩,⟨Z1957,(R Z5482 u109 109),Z1957,Z1957⟩,⟨Z2659,Z6080,Z2659,Z2659⟩,⟨Z3754,Z7099,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4151 u84 84),Z7497,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5100 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2175,(R Z5608 u96 96),Z2175,Z2175⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4447 u96 96),Z7727,(R u65 Z428 65)⟩,⟨(R u1 Z1675 1),(R Z5218 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2282,Z5710,Z2282,Z2282⟩,⟨Z3359,(R Z6813 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R Z4643 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z5419 u93 93),Z1827,Z1827⟩,⟨(R u80 Z2495 80),(R (R Z5828 u109 109) u117 117),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3613,Z6921,Z3613,Z3613⟩⟩,⟨⟨Z1041,(R (R Z4983 u96 96) u109 109),Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R (R Z5514 u93 93) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2741 u61 61),Z6216,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3789,Z7147,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7217 u28 28),(R u65 Z25 65)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨Z2024,(R Z5540 u93 93),Z2024,Z2024⟩,⟨(R u63 Z2842 63),Z6404,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z297,Z4214,Z7581,Z297⟩,⟨Z1369,(R Z5128 u84 84),Z1369,Z1369⟩,⟨Z2221,(R (R Z5634 u96 96) u117 117),Z2221,Z2221⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6735 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4494,(R Z7777 u31 31),(R u12 Z503 12)⟩,⟨Z1739,(R Z5242 u96 96),Z1739,Z1739⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R (R Z6848 u31 31) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4908 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5444,Z1893,Z1893⟩,⟨(R Z2582 u52 52),(R Z5956 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3663,Z6984,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7260 u31 31),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5031 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2072 120),(R (R Z5564 u93 93) u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6472,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4371 u93 93) u96 96),Z7613,(R u71 Z328 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5149 u84 84) u109 109),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2241,Z5663,Z2241,Z2241⟩,⟨(R u126 Z3201 126),(R Z6756 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4554,Z7824,Z599⟩,⟨Z1762,Z5263,Z1762,Z1762⟩,⟨(R u63 Z2407 63),(R Z5770 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3509,(R Z6874 u68 68),Z3509,Z3509⟩⟩,⟨⟨Z917,Z4930,Z917,Z917⟩,⟨Z1931,Z5466,Z1931,Z1931⟩,⟨(R Z2634 u52 52),(R Z6020 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,Z7039,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,Z7339,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1194,(R Z5063 u84 84),Z1194,Z1194⟩,⟨Z2141,(R Z5592 u96 96),Z2141,Z2141⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4423 u96 96),(R Z7689 u28 28),(R u71 Z370 71)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5178 u84 84),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2259,(R Z5685 u109 109),Z2259,Z2259⟩,⟨Z3321,(R (R Z6796 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z679 80),Z4604,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1808,(R Z5287 u109 109),Z1808,Z1808⟩,⟨(R (R Z2478 u16 16) u64 64),Z5802,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3550,Z6897,Z3550,Z3550⟩⟩,⟨⟨(R Z968 u84 84),(R Z4968 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,Z5489,Z1963,Z1963⟩,⟨(R u116 Z2695 116),Z6124,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3760,Z7110,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R Z7513 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2185 u122 122),(R Z5612 u96 96),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3022 57),Z6688,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R (R Z4453 u96 96) u117 117),(R (R Z7736 u28 28) u31 31),Z440⟩,⟨(R u65 Z1692 65),(R Z5224 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2292 u76 76),Z5715,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3376,(R Z6821 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R (R u80 (R (R Z807 u76 76) u79 79) 80) u96 96),Z4655,(R (R u80 (R (R Z807 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z807 u76 76) u79 79) 80) u96 96)⟩,⟨Z1836,(R (R Z5423 u93 93) u109 109),Z1836,Z1836⟩,⟨(R u80 Z2500 80),(R Z5839 u117 117),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3618,Z6926,Z3618,Z3618⟩⟩,⟨⟨Z1050,(R (R Z4987 u96 96) u117 117),Z1050,Z1050⟩,⟨(R u7 Z1990 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,Z6244,Z2772,Z2772⟩,⟨Z3805,Z7153,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35026 ok35026)
