import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36525 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359103) (lf 7969903251635556663322) (lf 286725)) (node (lf 10847144907794593103878) (lf 98967590043700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1053947873035239488) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1130534363252768862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 112159514902604) (lf 1044928579018293290) (lf 1663115)) (node (lf 1062944631225090188) (lf 123156845871200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1117010363385856086) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 7453232278088559411208) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 10469818396) (lf 8781650096957661364312) (lf 46732801122323)) (node (lf 3557072917) (lf 1008905279020679220) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 1103492968507588616) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 7231790286609372577804) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 136353804124246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13134604253569890156580) (lf 1130525563267301412) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490133) (lf 1044916484390387732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 98967590363188) (lf 8781505953182282924068) (lf 1597579)) (node (lf 26940786647049) (lf 16644407416) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053954476615417994) (lf 8634031101774372962380) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856913489) (lf 6124985639985762959368) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253963) (lf 123152013983755) (lf 8560172060188781084734) (lf 253963)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 123152148201562) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056427) (lf 7305703361494888349704) (lf 2056427) (lf 2056427))) (node (node (lf 954862087519248530) (lf 864776897073512476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 991297) (lf 1080962874132447284) (lf 991297) (lf 991297)) (node (lf 1558295504352788506) (lf 1130512367516958732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 7231817308207136849932) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 15704342630) (lf 15235375299) (lf 15235375299)) (node (lf 7584161895) (lf 1130511270018580522) (lf 7584161895) (lf 7584161895)) (node (lf 3473761) (lf 7231871356900223533078) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 1080962874132037643) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 792726454291169416) (lf 105564659826752) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 990904631520952460) (lf 1080976068271964236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 810742501396086812) (lf 891820483728162884) (lf 1433759)) (node (lf 106114751783085) (lf 9150422829054728552500) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748167) (lf 1053965465221382240) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014103650366) (lf 7453367386077380771848) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972860937) (lf 963856088875843612) (lf 5972860937) (lf 5972860937)) (node (lf 105015911276699) (lf 116561118134336) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087583) (lf 1130525562193559572) (lf 6376087583) (lf 6376087583)) (node (lf 3359035) (lf 7969876222341210996748) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 7896161319033439420456) (lf 2885984291) (lf 2885984291)) (node (lf 6912794691) (lf 8855392020763685584954) (lf 6912794691) (lf 6912794691)) (node (lf 16108036264) (lf 1130534360165761072) (lf 16108036264) (lf 16108036264)) (node (lf 3457387) (lf 7453340372176197894166) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 1138788) (lf 8191327237512327004198) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1053958872580833364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 1008922871609426004) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 8559982879317617229832) (lf 2056403) (lf 2056403))) (node (node (lf 1450129) (lf 7822230220953321111580) (lf 972886377069412422) (lf 1450129)) (node (lf 8855301943827497320592) (lf 8633995059783214399540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401685) (lf 138000118751274) (lf 5973401685) (lf 5973401685)) (node (lf 3260685) (lf 972852292208951304) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 1116978477548732444) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228341807) (lf 131955086458956) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 1130496975293464602) (lf 15101321437) (lf 15101321437)) (node (lf 3408201) (lf 792714903646765076) (lf 3408201) (lf 3408201))) (node (node (lf 95119098552483) (lf 92365822656552) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159879) (lf 7896125303430559924288) (lf 7047159879) (lf 7047159879)) (node (lf 131407411962059) (lf 1130522267014070342) (lf 131407411962059) (lf 131407411962059)) (node (lf 3252619) (lf 972859988790345750) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 6272640672762163413028) (lf 548899)) (node (lf 95668787273862) (lf 1116991675178090548) (lf 95668787273862) (lf 95668787273862)) (node (lf 58829979607107) (lf 1008911876493148224) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 5682227753418909384712) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887797105876965343236) (lf 1008922873824018516) (lf 7305793455477668479024) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 131952938975332) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8855446079352376918102) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 8560036922513145774088) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 7084387479601361141788) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751396) (lf 1080962874132348980) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930391) (lf 1130525561388253192) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 8264952085320225423400) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 15704342618) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1130507971215212582) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 8781650059574266019860) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 128654404313194) (lf 7969885242734605287460) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 102266124845114) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 963882477154910284) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 7231790284410349322248) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81605370723245044590002182) (lf 128651921014884) (lf 7969885257028256448574) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 12080431156) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 128649974808666) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 8191147077034557440008) (lf 2056429) (lf 2056429))) (node (node (lf 5838659603) (lf 9150449837458353291292) (lf 5838659603) (lf 5838659603)) (node (lf 34638710399019) (lf 105565599039546) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 8191048000041778364428) (lf 3211569) (lf 3211569))) (node (node (lf 12953297041) (lf 8855274917277769089064) (lf 12953297041) (lf 12953297041)) (node (lf 5704884293) (lf 136355146301546) (lf 5704884293) (lf 5704884293)) (node (lf 66528037642341) (lf 1130522265135022122) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391845) (lf 7010528442413815775254) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 7969849215037097885734) (lf 13221601413)) (node (lf 1044931881915941000) (lf 954875282731991116) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062970472097415308) (lf 1117004865827815500) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 679987) (lf 7969669054559328321544) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 954857689472204828) (lf 7969903274725300846660) (lf 1187857)) (node (lf 106114751766697) (lf 864790090541957172) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311441649815) (lf 128649974825060) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 85768618590236) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998013082) (lf 12885721152) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340878) (lf 1130496975025029142) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522875) (lf 8191327223218675843084) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 954855486825070632) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 1053944574500356154) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 138001460625470) (lf 1925227) (lf 1925227)) (node (lf 3342703) (lf 8781505945485701529622) (lf 3342703) (lf 3342703)))) (node (node (node (lf 756683911430455428) (lf 15704612970) (lf 7231979454286396899370) (lf 756683911430455428)) (node (lf 97318390292645) (lf 1008923975818674262) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1053958868151599188) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 7231862342004387381256) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 810733701544968220) (lf 8560262136579375169606) (lf 3422773267)) (node (lf 3959857203) (lf 8265096207105371308084) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 138003608412254) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 8191327221019652587528) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025429) (lf 9150638988642703196188) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691405471) (lf 123159530176596) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 1130512368456482842) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 7453340371076686266388) (lf 3195211) (lf 3195211))) (node (node (lf 95119098552453) (lf 1053934678895804456) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094341) (lf 8633995066380284166208) (lf 7047094341) (lf 7047094341)) (node (lf 9224444023324234498218) (lf 138002265931850) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3449251) (lf 8191327228716233981974) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 837755296490422283) (lf 8560036937906308562980) (lf 1204357)) (node (lf 2751782949) (lf 14228488276) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 1053947873035321408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 6493884492663606050824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 1080980466318344203) (lf 909823887121399856) (lf 112711552966797)) (node (lf 4228243499) (lf 136350985551974) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 1080981565830103126) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147481) (lf 7231889363602151653384) (lf 8121147481) (lf 8121147481))) (node (node (lf 117108525670547) (lf 837755299309240348) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362510377) (lf 8634085131775761973300) (lf 4362510377) (lf 4362510377)) (node (lf 136354476007638) (lf 1130484879725854732) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211559) (lf 7010438364923710062604) (lf 3211559) (lf 3211559))) (node (node (lf 1302679) (lf 112161460944936) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 15033221216) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1130514568285077542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 7305604289999667413014) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 918833285130780679) (lf 8560262117887677497380) (lf 2483101701)) (node (lf 128104447402149) (lf 1053944578929672250) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495237412451287052) (lf 112157031874636) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192074417) (lf 7969660047360073564168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433745) (lf 131950724382822) (lf 8191264200311683235902) (lf 1433745)) (node (lf 1450033) (lf 7084387492795500675124) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 131948912361562) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329968348) (lf 7305766411889671651336) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117657878806662) (lf 954848888949997596) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638576115755) (lf 12482986042) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 7453232280287582666764) (lf 3375413) (lf 3375413))) (node (node (lf 105563720745104) (lf 9150449844055423057960) (lf 105563720745104) (lf 105563720745104)) (node (lf 117111747289283) (lf 864793389076840506) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738601) (lf 1130507971886301232) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539301) (lf 7969759134248457289750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 13691347020) (lf 7453376409769309945894) (lf 73735)) (node (lf 10994736881380318601226) (lf 112161729593420) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6376005711) (lf 8265105231896812109908) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 6272586614173472079880) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 94568469807132) (lf 1044942872669454404) (lf 3288473609)) (node (lf 132504104607917) (lf 8633941016587685855284) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 1117021358502264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 7969885227341442498568) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1008892085149630492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124085) (lf 136352327729216) (lf 4094124085) (lf 4094124085)) (node (lf 1008928926440472734) (lf 1130512368188047382) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277119) (lf 7969669061156398088212) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 9150548923247225389096) (lf 15235080355) (lf 15235080355)) (node (lf 963883583311200390) (lf 1053944574500438074) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098570) (lf 1130531062570352702) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457393) (lf 7969876227838769135638) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92368641532038) (lf 16644104312) (lf 7305793452179133595690) (lf 92368641532038)) (node (lf 130303739125925) (lf 1117010366875762774) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 1080980466318491732) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 7969732104954111623176) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 9150395794262824747036) (lf 999910174259544138) (lf 12013707411)) (node (lf 12550824099) (lf 8855392017465150701620) (lf 12550824099) (lf 12550824099)) (node (lf 6510288981) (lf 1130488177992351752) (lf 6510288981) (lf 6510288981)) (node (lf 3227925) (lf 8781695088973470040072) (lf 3227925) (lf 3227925))) (node (node (lf 1279055281468375052) (lf 918828893258481704) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 864796144299262110) (lf 131955623329876) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459491) (lf 1130525562596212762) (lf 7181459491) (lf 7181459491)) (node (lf 3457357) (lf 8191237155624174780436) (lf 3457357) (lf 3457357))) (node (node (lf 810742502202319010) (lf 9150666016837537234984) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7046995977) (lf 8634031095177303195712) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 1130534361910591562) (lf 16175177963) (lf 16175177963)) (node (lf 3219847) (lf 7453223280784909303834) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 810740300963545128) (lf 7453277329477995986980) (lf 1335431)) (node (lf 26940786663433) (lf 1409124) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461699) (lf 9150639008433912496192) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913600174) (lf 7453115184498247565320) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7527046286980976582794) (lf 1117010364392734806) (lf 7305793463174249873470) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 8855491115348650704982) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905708437736) (lf 7969759126551875895304) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136348821) (lf 7822284264148849655836) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606761) (lf 1053941275965554740) (lf 8120606761) (lf 8120606761)) (node (lf 50033349713947) (lf 1130494775330652172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 7969669056758351577100) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 835684) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1130531060959739942) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 963869285364187188) (lf 7453250308979743342630) (lf 2483200005)) (node (lf 97318121808009) (lf 954868685662224448) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849485) (lf 1008918473562914892) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124990128) (lf 6124994647185017716744) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695883) (lf 92369446043676) (lf 1071961172301447230) (lf 1695883)) (node (lf 11216124835161333678120) (lf 8264979113515059462196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 52232641372183) (lf 123152148234336) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449862207) (lf 8191210127429340741640) (lf 7449862207) (lf 7449862207))) (node (node (lf 188425) (lf 8855392004271011168284) (lf 188425) (lf 188425)) (node (lf 11584834534455804051498) (lf 128655343566906) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 1130512368053829652) (lf 6510338135) (lf 6510338135)) (node (lf 3178809) (lf 792710505600253964) (lf 3178809) (lf 3178809))) (node (node (lf 123158188507280) (lf 8265060171711282511912) (lf 123158188507280) (lf 123158188507280)) (node (lf 112163408068740) (lf 8633995063081749282874) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584161833) (lf 138000521101360) (lf 7584161833) (lf 7584161833)) (node (lf 3457383) (lf 7969786155846221561878) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 14362001419) (lf 7969903258232626429990) (lf 1122439)) (node (lf 129204227498147) (lf 116559776006228) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 116554944168020) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7305604282303086018568) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 98966515908636) (lf 8781695121958818873412) (lf 1187981)) (node (lf 132504104607889) (lf 918833286070501428) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061472918) (lf 1117024657037197414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 7969903241739952013320) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 9150593952646429409308) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818520) (lf 1130525562327777302) (lf 193520556818520) (lf 193520556818520)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 1080956277062582312) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294601) (lf 1116994970223165498) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245347) (lf 1130525565414785092) (lf 131407546245347) (lf 131407546245347)) (node (lf 3391859) (lf 7969885235038023893014) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 1053944574500093963) (lf 7453376411968333201450) (lf 614411)) (node (lf 130303739076749) (lf 128654404042842) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096337) (lf 9150666041026793046100) (lf 7584096337) (lf 7584096337)) (node (lf 2007253) (lf 6272640657369000624136) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 116558702215196) (lf 1044953867785797712) (lf 14161207443)) (node (lf 4094074931) (lf 963869283015376948) (lf 4094074931) (lf 4094074931)) (node (lf 729173) (lf 1130500272620437512) (lf 729173) (lf 729173)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 14832345237) (lf 94569275097128) (lf 14832345237) (lf 14832345237)) (node (lf 4362592317) (lf 14362116182) (lf 4362592317) (lf 4362592317)) (node (lf 57731139264581) (lf 1130496975964553252) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375445) (lf 7969885233938512265236) (lf 3375445) (lf 3375445))) (node (node (lf 810742502202318980) (lf 918833291573428276) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047159817) (lf 963875880085143616) (lf 7047159817) (lf 7047159817)) (node (lf 16175177901) (lf 138004682096720) (lf 16175177901) (lf 16175177901)) (node (lf 3441021) (lf 7453340374375221149722) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8191264180520473935898) (lf 548869)) (node (lf 783718705347707014) (lf 98967590060084) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 50032947060803) (lf 1080969471202115648) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211051) (lf 1130534363923857512) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 112159246549068) (lf 8560262121186212380714) (lf 1155085)) (node (lf 1062946280693858444) (lf 1053965469650600032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1008923970986836054) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 747672310303211528) (lf 8121147479) (lf 8121147479))) (node (node (lf 3557007381) (lf 128653330300956) (lf 3557007381) (lf 3557007381)) (node (lf 33538661720085) (lf 98962758123572) (lf 33538661720085) (lf 33538661720085)) (node (lf 991321) (lf 1130514566271811592) (lf 991321) (lf 991321)) (node (lf 3326235) (lf 7305577262904345001996) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 7084360464600666636328) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 15033172058) (lf 12953575601) (lf 12953575601)) (node (lf 13134604255219358924836) (lf 1130534359360454692) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3539285) (lf 1071938082557263892) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 1409159) (lf 7305793448880598712356) (lf 1335443)) (node (lf 2751766537) (lf 864793394579767354) (lf 2751766537) (lf 2751766537)) (node (lf 1053955576127045770) (lf 8855392030659290234956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856913457) (lf 6272559592575707807752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647175) (lf 1080987063388209163) (lf 8781532989073698357310) (lf 647175)) (node (lf 11745452199) (lf 12080332852) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1053965465221333082) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 7453277314084833198088) (lf 2056379) (lf 2056379))) (node (node (lf 954862087049461892) (lf 864776897207730204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 991273) (lf 1116991671688282164) (lf 991273) (lf 991273)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 7305604284502109274124) (lf 3309867) (lf 3309867))) (node (node (lf 12953313437) (lf 136350717116456) (lf 12953313437) (lf 12953313437)) (node (lf 8338874188302428700867) (lf 16107044966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032807) (lf 1130512369530224682) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 7453232285785140805654) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 1116991671687872523) (lf 8781442903887011250214) (lf 13221568645)) (node (lf 1044931881915957412) (lf 1053947877464555584) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1062962225558880396) (lf 1117004865827799116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 11544002588) (lf 7969885260326791331908) (lf 1695903)) (node (lf 132503030849709) (lf 7527136372163099492404) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 1080987063388258400) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 882780299124572168) (lf 3187075) (lf 3187075))) (node (node (lf 729109) (lf 8634040082585348653084) (lf 729109) (lf 729109)) (node (lf 105015911211163) (lf 117660629778496) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1130534358286712852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 909804095912099852) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 954855486019764264) (lf 2886000675) (lf 2886000675)) (node (lf 6912925767) (lf 963872581684478010) (lf 6912925767) (lf 6912925767)) (node (lf 16644907176) (lf 1130511271360757822) (lf 16644907176) (lf 16644907176)) (node (lf 3506539) (lf 7969849206241004863510) (lf 3506539) (lf 3506539)))) (node (node (node (lf 139273) (lf 1106022) (lf 8560262118987189125158) (lf 139273)) (node (lf 8633913991695816810634) (lf 1080980470345105492) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 8634085149367948017748) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 6125057697579801018376) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 7896017197248293535772) (lf 999907975236288582) (lf 1204243)) (node (lf 8855301943827497287824) (lf 8855355988668131672116) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526426882133) (lf 138000521404464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 999873890375827464) (lf 3293453) (lf 3293453))) (node (node (lf 837756402512576650) (lf 1053928081826037788) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 136353133035596) (lf 4228341791) (lf 4228341791)) (node (lf 15101321433) (lf 1130500273828397082) (lf 15101321433) (lf 15101321433)) (node (lf 3424585) (lf 7969786154746709934100) (lf 3424585) (lf 3424585))) (node (node (lf 99517145063587) (lf 1053934678895788072) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270537) (lf 918839883140268096) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962027) (lf 1130525565549002822) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375481) (lf 999881586957221910) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 12483657786) (lf 95668720124038) (lf 95668720124038)) (node (lf 99739700883462732043010058) (lf 8634085138372831739968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 6051162634893771505672) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797112474236461066) (lf 116557293060180) (lf 882802289357127728) (lf 9887797112474236461066)) (node (lf 4228259887) (lf 136350985551972) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 8781397851398063046664) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801122309) (lf 7527109337371195686940) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152566751380) (lf 1116991671688183860) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930389) (lf 1130531058946473992) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227941) (lf 8191020978444014092300) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 9150395800859894513704) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 16107044954) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 1130511269750145062) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 8781695095570539806740) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 136350985674872) (lf 909817290051633188) (lf 1089541)) (node (lf 7046766601) (lf 1008908582655885370) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 8634040108973627719756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792259289136) (lf 7305577260705321746440) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187979) (lf 131950455947364) (lf 8560181067388035842110) (lf 1187979)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 131948912345178) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 8560081958509419560968) (lf 2056413) (lf 2056413))) (node (node (lf 10256777031044682629126) (lf 918820092736274460) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638710399003) (lf 112162668904506) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832803997) (lf 1130485979774369812) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 8781343810401557757964) (lf 3244337) (lf 3244337))) (node (node (lf 15100780689) (lf 864783493472190504) (lf 15100780689) (lf 15100780689)) (node (lf 6778626117) (lf 136355548954736) (lf 6778626117) (lf 6778626117)) (node (lf 7584161893) (lf 1130525563669954602) (lf 7584161893) (lf 7584161893)) (node (lf 3424613) (lf 7231889371298733047830) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 7305793449980110340134) (lf 11074183301)) (node (lf 1400875) (lf 963882481986748492) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9150639015030982262860) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 8191029983444245594120) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 94568469708828) (lf 8560199085085080240196) (lf 1140957193)) (node (lf 97318390276241) (lf 8265006135112823734324) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804653068487) (lf 131948912361572) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 8781532959386884407304) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 1053928081825939484) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126002723126591642) (lf 12885737536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008928926440472734) (lf 1130500273559961622) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309885) (lf 7010438369321756573716) (lf 3309885) (lf 3309885))) (node (node (lf 15235063971) (lf 9150539916047970631720) (lf 15235063971) (lf 15235063971)) (node (lf 113263053914246) (lf 1080966172667232314) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801099) (lf 972881980969123902) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375473) (lf 7305793441184017317910) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79174032212100) (lf 16107233392) (lf 7453340383171314171946) (lf 79174032212100)) (node (lf 97318390292621) (lf 117659287732310) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1080980466318475348) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 7305649318299359805448) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570256915) (lf 810733701679185948) (lf 8781623065464292442182) (lf 5570256915)) (node (lf 12550840499) (lf 954862083760619572) (lf 12550840499) (lf 12550840499)) (node (lf 6510288983) (lf 1130480481410842632) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 8560262102494514708488) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025421) (lf 9150666010240467468316) (lf 33537051025421) (lf 33537051025421)) (node (lf 864796144299262110) (lf 14227898452) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 1130514567479771162) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 7305793440084505690132) (lf 3293515) (lf 3293515))) (node (node (lf 99517145063557) (lf 1080956277062680616) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436383241) (lf 8855355995265201438784) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234301610) (lf 1130522267282505802) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473785) (lf 8560262110191096102934) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 954848891969896476) (lf 8781397866791225835556) (lf 1335429)) (node (lf 22542605918217) (lf 14362706006) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 1116998268758032448) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436268750) (lf 7010393326728413020168) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 6346382602072256233604) (lf 1008923973335646294) (lf 8191264192615101841456) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1080992564973011050) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 1117010363385938006) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121032793) (lf 7305676339897124077576) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283283) (lf 8633913981795782049820) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 8855446060660679245876) (lf 532533) (lf 532533)) (node (lf 136354476007636) (lf 1130485979237498892) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 7231799293808627335180) (lf 3227943) (lf 3227943))) (node (node (lf 1564831) (lf 116559507521576) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 128657893703776) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 137999850012710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 7453178242589612261398) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 918833285130780683) (lf 8560289139485441769508) (lf 1409392645)) (node (lf 97318121824393) (lf 1080966176693944378) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495239061920055308) (lf 1053954470105006156) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507057856689) (lf 8191020976244990836744) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695889) (lf 1080992560946429963) (lf 8560199081786545356862) (lf 1695889)) (node (lf 62126769446953) (lf 7527109350565335220276) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1080992560946430042) (lf 1761367) (lf 1761367)) (node (lf 7986864223) (lf 7453340364479616499720) (lf 7986864223) (lf 7986864223))) (node (node (lf 117658348609670) (lf 8265096193911231774748) (lf 117658348609670) (lf 117658348609670)) (node (lf 34638576115739) (lf 123157785346106) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 747674509326467084) (lf 3424565) (lf 3424565))) (node (node (lf 123155906789520) (lf 7822338313941447966760) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111747289221) (lf 8633941019886220738618) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258153) (lf 1130511270421233712) (lf 7047258153) (lf 7047258153)) (node (lf 3359079) (lf 7231916392896497319958) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 14228185172) (lf 891803991053746214) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1053954474534322252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 963886875201421396) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 6493947543058389352456) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 1053936881274535964) (lf 1071964470836330564) (lf 5435957257)) (node (lf 132503030833297) (lf 9150449850652492824628) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 1117024657037197412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 8191246156226359771144) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 1008892085283848220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 116561923440716) (lf 4094124061) (lf 4094124061)) (node (lf 122609909481630) (lf 1130514567211335702) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309887) (lf 7453178241490100633620) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 92365688356904) (lf 12013887651) (lf 12013887651)) (node (lf 5436399685) (lf 1080966172667314234) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545429098538) (lf 1130534361105285182) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 8191237156723686408214) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 16643981323) (lf 7453367404769078444074) (lf 106507)) (node (lf 97318390243469) (lf 123156845822042) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 1117009263874326612) (lf 7583965261) (lf 7583965261)) (node (lf 958549) (lf 8191093033839028895752) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 102265050841116) (lf 1071967769371213898) (lf 14161191059)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1130493675550572552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 5534689831825006821388) (lf 3162391) (lf 3162391))) (node (node (lf 10537361557) (lf 954857690277511208) (lf 10537361557) (lf 10537361557)) (node (lf 105565935485086) (lf 136353669906516) (lf 105565935485086) (lf 105565935485086)) (node (lf 15772442819) (lf 1130531060154433562) (lf 15772442819) (lf 15772442819)) (node (lf 3490125) (lf 8560172037099036901396) (lf 3490125) (lf 3490125))) (node (node (lf 774711505958748292) (lf 12081004596) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047159889) (lf 8855392024062220468288) (lf 7047159889) (lf 7047159889)) (node (lf 15906726093) (lf 138003205521488) (lf 15906726093) (lf 15906726093)) (node (lf 3375485) (lf 7453232287984164061210) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 7969786163542802956324) (lf 1597575)) (node (lf 2751782921) (lf 1409126) (lf 2751782921) (lf 2751782921)) (node (lf 927853687049044106) (lf 8265096220299510841420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 630578719991365640) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046286980775231620) (lf 6711623691) (lf 7453367415764194721854) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 105565196386356) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237843) (lf 9150639020528540401750) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905708437720) (lf 8560054936911655288840) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136283269) (lf 7896071240443822080028) (lf 117110136283269) (lf 117110136283269)) (node (lf 991285) (lf 1080962874132430900) (lf 991285) (lf 991285)) (node (lf 1558297154224275530) (lf 1130496974353940492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 11275108392) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 15704342628) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 1130534359494672422) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 6272640665065582018582) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 98962757812235) (lf 8560054953404329705510) (lf 4630683653)) (node (lf 128104984289445) (lf 105564659728448) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124957360) (lf 6272568599774962565128) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302663) (lf 7084306414808068325404) (lf 8560262132181328658494) (lf 1302663)) (node (lf 11216124826914795094032) (lf 837768493448773684) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 1053965465221365856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652382) (lf 8560145008904202862600) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972877321) (lf 9150539909450900865052) (lf 5972877321) (lf 5972877321)) (node (lf 11584834534455804051482) (lf 131953878499386) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338079) (lf 1103492969312894996) (lf 6510338079) (lf 6510338079)) (node (lf 3227961) (lf 7231979437793722482700) (lf 3227961) (lf 3227961))) (node (node (lf 123158188490896) (lf 918826689671823400) (lf 123158188490896) (lf 123158188490896)) (node (lf 116561454579844) (lf 9150503897146556252218) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121032745) (lf 1130522265537675312) (lf 8121032745) (lf 8121032745)) (node (lf 3359083) (lf 8781442895090918227990) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 1138778) (lf 8560199068592405823526) (lf 1237127)) (node (lf 129205167038635) (lf 1008922876307046484) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 1053958868151517268) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7453178234893030866952) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 6862999529118679597084) (lf 909835981749305414) (lf 11879456909)) (node (lf 7084346957107568115856) (lf 8265060178308352278580) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9076798001593970114710) (lf 9150666053121420951658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 8191264170624869285896) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 85768752889884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11658630518499585720348) (lf 13691027532) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 193520556818512) (lf 1130534358420930582) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211591) (lf 6494019607249497178132) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275589) (lf 1116985074618417192) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352519) (lf 8855491099955487916090) (lf 5973352519) (lf 5973352519)) (node (lf 131407546245323) (lf 1130534361507938372) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424627) (lf 8191246163922941165590) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 1053944576715079738) (lf 891806190077001770) (lf 1155211)) (node (lf 792728653582860428) (lf 131952938975322) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223377) (lf 117654455795798) (lf 6510223377) (lf 6510223377)) (node (lf 2007221) (lf 6494001586253917896712) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 117658213859356) (lf 1044957166320730192) (lf 12013756563)) (node (lf 33538661834773) (lf 8634040095779488186420) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901717) (lf 1130507969201946632) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 6272559594774731063308) (lf 3162395) (lf 3162395))) (node (node (lf 14832345229) (lf 94569275113512) (lf 14832345229) (lf 14832345229)) (node (lf 35738356260913) (lf 14362132566) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604255219359170628) (lf 1130507971080994852) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391829) (lf 8560181044298291658772) (lf 3391829) (lf 3391829))) (node (node (lf 10846892702916925472774) (lf 954862088592457780) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12101532535098593296452) (lf 1008911876090445888) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906480301) (lf 1130525566756962392) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 8191210137324945391642) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 1044919782925271066) (lf 286739)) (node (lf 783718705347707014) (lf 1053941280394788916) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 58829979623499) (lf 1116998268757950528) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 5460866824533992112136) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887580933094851559428) (lf 1117004866834595916) (lf 7231979457584931782704) (lf 9887580933094851559428)) (node (lf 1433647) (lf 11543560292) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1008923971121053782) (lf 6107619411) (lf 6107619411)) (node (lf 974951) (lf 7969741112153366380552) (lf 974951) (lf 974951))) (node (node (lf 5704491029) (lf 131951865233436) (lf 5704491029) (lf 5704491029)) (node (lf 93091568025196665124454420) (lf 98962892341300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509781) (lf 137997836746760) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 7527082322370501181480) (lf 4228112411) (lf 4228112411)) (node (lf 12953567408) (lf 819290) (lf 12953567408) (lf 12953567408)) (node (lf 61029942616135) (lf 1130496976098770982) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 8191327227616722354196) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 1409163) (lf 882795692287361060) (lf 1597587)) (node (lf 7046766629) (lf 918836590108311610) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 6493920521460625080328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385055) (lf 1117015860944044043) (lf 7453376422963449479230) (lf 385055)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1080987063388209242) (lf 119311307415701) (lf 119311307415701)) (node (lf 958525) (lf 792708306576998408) (lf 958525) (lf 958525))) (node (node (lf 7822230220957683957892) (lf 8633941003393546321948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058732654632) (lf 8855491096656953032756) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101305037) (lf 137998105182220) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 7453178237092054122508) (lf 3326251) (lf 3326251))) (node (node (lf 15100797085) (lf 837761896379007016) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 16643981414) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1130514568553513002) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 747680006884605974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 12482723847) (lf 7231979452087373643814) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1080969475228827712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 1053954470105104460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811091) (lf 7453160220494521352200) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 837764099160358940) (lf 8191246189211708604484) (lf 1695919)) (node (lf 106114751783081) (lf 7822284277342989189172) (lf 106114751783081) (lf 106114751783081)) (node (lf 122610110881943) (lf 8855491120846208843872) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 729097) (lf 9150548916650155622428) (lf 729097) (lf 729097)) (node (lf 1126004372998078634) (lf 12885639232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025162959) (lf 1130488178931875862) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473723) (lf 8781559983183671934988) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 8265096200508301541416) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 102261293006906) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880488) (lf 1130512370872401982) (lf 136355549880488) (lf 136355549880488)) (node (lf 3285391) (lf 8191210135125922136086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 1138790) (lf 8781695105466144456742) (lf 2751602697)) (node (lf 8633913990596238000266) (lf 1117009267364134996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 6272631650169745866760) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 810733700873879580) (lf 1044943972181082182) (lf 1812111379)) (node (lf 8855301943827363070096) (lf 9150503893848021368884) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5973401685) (lf 138001460928574) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 1044909887320621064) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1080949679992913948) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 117661971955796) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305049) (lf 1130507970409906202) (lf 15101305049) (lf 15101305049)) (node (lf 3457353) (lf 8781442893991406600212) (lf 3457353) (lf 3457353))) (node (node (lf 99517413499043) (lf 1080956277062664232) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047012361) (lf 8265060184905422045248) (lf 7047012361) (lf 7047012361)) (node (lf 131407411765419) (lf 1130531063107223622) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408249) (lf 1044917583902015510) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 810733698323546119) (lf 7453232293481722200100) (lf 1106053)) (node (lf 1384489) (lf 12886310976) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 6124949611188743929864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112710479126669) (lf 116557293076564) (lf 7969876242132420296752) (lf 112710479126669)) (node (lf 7449485359) (lf 128654404042854) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 117654590095446) (lf 14430134467) (lf 14430134467)) (node (lf 16645021910) (lf 6494019600652427411464) (lf 16645021910) (lf 16645021910))) (node (node (lf 83418980840616371454885892) (lf 7822257242551085383708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098977826827436180) (lf 1008905279289163828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687700) (lf 1130534357481406472) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260709) (lf 8559955859918876213260) (lf 3260709) (lf 3260709))) (node (node (lf 6375858207) (lf 102265856147496) (lf 6375858207) (lf 6375858207)) (node (lf 5570650179) (lf 16643981402) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780423) (lf 1130512369261789222) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391835) (lf 7010456384819777716246) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 12080701492) (lf 8191264186018032074788) (lf 872488965)) (node (lf 97318121824421) (lf 102266124927034) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 1008918473160212556) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107241) (lf 7453151213295266594824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187975) (lf 131948912345099) (lf 8781541996272953114686) (lf 1187975)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 136347495727194) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 8781442887394336833544) (lf 2007277) (lf 2007277))) (node (node (lf 86871553228934) (lf 8633995046589074866204) (lf 86871553228934) (lf 86871553228934)) (node (lf 33539064487963) (lf 116560715481146) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832738461) (lf 1130488178797658132) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 7453223273088327909388) (lf 3309873) (lf 3309873))) (node (node (lf 15101075613) (lf 8265006128515753967656) (lf 15101075613) (lf 15101075613)) (node (lf 6778691653) (lf 7527136375461634375738) (lf 6778691653) (lf 6778691653)) (node (lf 62129454227497) (lf 1130531061228175402) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457381) (lf 7453250300183650320406) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 12886040640) (lf 882796791798988838) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 112161729495116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 9150666036628746534988) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 8559964864919107715080) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1008900885000749084) (lf 972885277557784644) (lf 3288473613)) (node (lf 132503030833321) (lf 864790091213045812) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 136347495743588) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1080949679992815644) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 128655746220096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269340830) (lf 1130507970141470742) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211583) (lf 7305586274501646270484) (lf 3211583) (lf 3211583))) (node (node (lf 11476983971) (lf 8265105207707556298792) (lf 11476983971) (lf 11476983971)) (node (lf 117661100425350) (lf 1116994970223067194) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 7453367393773962166294) (lf 3408241) (lf 3408241)))) (node (node (node (lf 756683911430455428) (lf 16107266160) (lf 8560145027595900534826) (lf 756683911430455428)) (node (lf 130304007577771) (lf 1053959972092461142) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071978770998051014) (lf 1117009263874310228) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 7453223270889304653832) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 8633886960198017777692) (lf 8560289158177139441734) (lf 10134659219)) (node (lf 12148170915) (lf 954862083894837300) (lf 12148170915) (lf 12148170915)) (node (lf 729175) (lf 1130484879457419272) (lf 729175) (lf 729175)) (node (lf 3293455) (lf 8781623031379431981064) (lf 3293455) (lf 3293455))) (node (node (lf 1279055281468424212) (lf 11544100904) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 105565935583406) (lf 14227914836) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181475939) (lf 137999044706330) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 882786896194338836) (lf 3342667) (lf 3342667))) (node (node (lf 99517413499013) (lf 1116985074618515496) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159877) (lf 9150503900445091135552) (lf 7047159877) (lf 7047159877)) (node (lf 9224435015574619766954) (lf 1130525565817438282) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3506553) (lf 8781623039076013375510) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 954848888546885643) (lf 7453250307880231714852) (lf 1597573)) (node (lf 57727112241189) (lf 1409114) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509478091) (lf 1080969471202213952) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957436268718) (lf 7231754255613330292744) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7526974222789667537028) (lf 117656804687958) (lf 972874282441506864) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1117021361992040554) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 1053959967663243350) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164312) (lf 7453250292487068925960) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99516339626117) (lf 8855274910680699322396) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705077) (lf 9150593965840568942644) (lf 8120705077) (lf 8120705077)) (node (lf 52232909905995) (lf 1130488178260787212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711))) (node (node (lf 1826975) (lf 117659019165736) (lf 1826975) (lf 1826975)) (node (lf 14161584323) (lf 131956428636256) (lf 14161584323) (lf 14161584323)) (node (lf 108203214755541699262988326) (lf 1130522264866586662) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539291) (lf 8191048005539336503318) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 954862082686615559) (lf 8781650068370359042084) (lf 2483134469)) (node (lf 128104984289447) (lf 1116994973712973882) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849541) (lf 1117004865827717196) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990184) (lf 8559955857719852957704) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302667) (lf 1117024658043895920) (lf 972881979022901310) (lf 1302667)) (node (lf 62125695639569) (lf 7822257255745224917044) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775721031) (lf 1117021358502264922) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864191) (lf 855758701360300040) (lf 7986864191) (lf 7986864191))) (node (node (lf 1543675913) (lf 954848889621086236) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 12483067962) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 1130500273425743892) (lf 6510338139) (lf 6510338139)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717))) (node (node (lf 123158188507292) (lf 7896125290236420390952) (lf 123158188507292) (lf 123158188507292)) (node (lf 116561924366530) (lf 9150449853951027707962) (lf 116561924366530) (lf 116561924366530)) (node (lf 8121098345) (lf 1130512369932877872) (lf 8121098345) (lf 8121098345)) (node (lf 3408231) (lf 7453277321781414592534) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 14362001415) (lf 7969885243834116915238) (lf 319495)) (node (lf 102816082665643) (lf 1117004869317623884) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 8634040113371674230868) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7010456377123196321800) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1080958479038808092) (lf 8560262135479863541828) (lf 5436219409)) (node (lf 106114751733905) (lf 7822338320538517733428) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798002144061571222) (lf 1080992560946430054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 8560181037701221892104) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 8634085118581622439964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575925) (lf 117661435084876) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 137998776270870) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7453223277486374420500) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 92365822574632) (lf 15235113123) (lf 15235113123)) (node (lf 5973270597) (lf 1053944574500454458) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545428901930) (lf 1130512371275055172) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506545) (lf 8560172038198548529174) (lf 3506545) (lf 3506545)))) (node (node (node (lf 221195) (lf 102263910252602) (lf 882798990822244394) (lf 221195)) (node (lf 130304007577765) (lf 11543543898) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 8855491114249139077204) (lf 5436448785) (lf 5436448785)) (node (lf 958517) (lf 8560027915313891016712) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 105563585773596) (lf 8781650089261079969866) (lf 10403111059)) (node (lf 837768498751226002) (lf 963869282344288308) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288981) (lf 1130494775062216712) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 5682263784414951669772) (lf 3227927) (lf 3227927))) (node (node (lf 10537361549) (lf 94569275015208) (lf 10537361549) (lf 10537361549)) (node (lf 105015844126878) (lf 14362034262) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772442787) (lf 1130534358689366042) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 8781532965983954173972) (lf 3178833) (lf 3178833))) (node (node (lf 810740302977712260) (lf 837768498280611892) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352457) (lf 9150539929242110165056) (lf 5973352457) (lf 5973352457)) (node (lf 15906726061) (lf 138003608223824) (lf 15906726061) (lf 15906726061)) (node (lf 3391869) (lf 7453250302382673575962) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204363) (lf 92368305700904) (lf 7231979450987862016036) (lf 1204363)) (node (lf 7046766631) (lf 15704883306) (lf 7046766631) (lf 7046766631)) (node (lf 8634004080183119200394) (lf 954875277900152908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344681134) (lf 5534689829625983565832) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 253969) (lf 128649974726667) (lf 882809985938522174) (lf 253969)) (node (lf 11879702695) (lf 112162266251316) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 9150666042126304673878) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521933528) (lf 8781415865796572561416) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 810733704834072708) (lf 864776896402423836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532521) (lf 1116991671688265780) (lf 532521) (lf 532521)) (node (lf 1558297154224275482) (lf 1130500272888872972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 6493947545257412608012) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 11275124776) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 16107044964) (lf 15235342531) (lf 15235342531)) (node (lf 7047274597) (lf 1130500274902138922) (lf 7047274597) (lf 7047274597)) (node (lf 3408225) (lf 6494001593950499291158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 1053941277911760948) (lf 7453277330577507614758) (lf 9463472261)) (node (lf 128104447385737) (lf 1008911881190768704) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 112157031956556) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 6493929528659879837704) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1433735) (lf 756690506016423964) (lf 8781623061066245931070) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 8633913994989921583156) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 1080987063388242016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652350) (lf 8781505937789120135176) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 729111) (lf 963856088204754972) (lf 729111) (lf 729111)) (node (lf 11584825526706189451290) (lf 136351925076026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 1130514567077117972) (lf 6376087639) (lf 6376087639)) (node (lf 3277113) (lf 7453340366678639755276) (lf 3277113) (lf 3277113))) (node (node (lf 1335331) (lf 8633995053186144632872) (lf 1335331) (lf 1335331)) (node (lf 116561924366468) (lf 954865382295502906) (lf 116561924366468) (lf 116561924366468)) (node (lf 136905372803241) (lf 1130525564072607792) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391851) (lf 7231979443291280621590) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 15033491552) (lf 972868784883367974) (lf 1368199)) (node (lf 129205167022243) (lf 116559776088148) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 1117009263874228308) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 693629114774667272) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 7084360458003596869660) (lf 8191264204709729747014) (lf 1187977)) (node (lf 8855301943827497320616) (lf 918833286741590068) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1777753) (lf 137999045009434) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 8560199052099731406856) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 1053928081826021404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 13691043916) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 1130493676758532122) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227975) (lf 7453250299084138692628) (lf 3227975) (lf 3227975))) (node (node (lf 10773132748219717271556) (lf 8855446054063609479208) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047094343) (lf 9150639005135377612858) (lf 7047094343) (lf 7047094343)) (node (lf 131407546245291) (lf 1130514570432561222) (lf 131407546245291) (lf 131407546245291)) (node (lf 3473779) (lf 8560181045397803286550) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 105559827677191) (lf 909820588586516522) (lf 1269899)) (node (lf 1062946280693907620) (lf 136350985551962) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 1053959967663145046) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 7231871349203642138632) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 123155772080156) (lf 1071978764487606352) (lf 14161240211)) (node (lf 4094074917) (lf 8855401024664405458996) (lf 4094074917) (lf 4094074917)) (node (lf 8120967257) (lf 1130511267736879112) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 6493920523659648335884) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 1053936882079842344) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592305) (lf 128657222615126) (lf 4362592305) (lf 4362592305)) (node (lf 13134604255219359170596) (lf 1130512369127571492) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424597) (lf 909808493958610964) (lf 3424597) (lf 3424597))) (node (node (lf 88859811084653856798556166) (lf 98967589961780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535097922191368) (lf 105559827890240) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1080994218401956012) (lf 1130534362850115672) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3506557) (lf 7453376403172240179226) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 8560262112390119358490) (lf 548883)) (node (lf 92370185240710) (lf 1080962878159061044) (lf 92370185240710) (lf 92370185240710)) (node (lf 58829979639883) (lf 1008911876358930496) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 5534653800828964536328) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 7453340386469849055280) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 128654404042852) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 8634085150467459645526) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 8191102041038283653128) (lf 974935) (lf 974935))) (node (node (lf 5704687637) (lf 136349911810076) (lf 5704687637) (lf 5704687637)) (node (lf 99517816152213) (lf 1053941275965472820) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 1130522262853320712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440925) (lf 666609716033650700) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 810740297943646248) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 835674) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 8781623037976501747732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 105564659515399) (lf 891802891542118436) (lf 1597603)) (node (lf 3288670217) (lf 954865387127341114) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 963882476483821644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 7010429355525432049672) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647199) (lf 9060532324) (lf 891817185193279550) (lf 647199)) (node (lf 16040452267) (lf 12080414772) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 6845923418) (lf 121510330671253) (lf 121510330671253)) (node (lf 25502318652) (lf 7969786148149640167432) (lf 25502318652) (lf 25502318652))) (node (node (lf 954862087519248516) (lf 8855301932278463594524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1531963) (lf 9150639001836842729524) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1130525561656688652) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 693631313797922828) (lf 3178801) (lf 3178801))) (node (node (lf 15101075615) (lf 8633913988392851816488) (lf 15101075615) (lf 15101075615)) (node (lf 55531042021443) (lf 131957099724906) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047274537) (lf 138000118448170) (lf 7047274537) (lf 7047274537)) (node (lf 3375461) (lf 6494019608349008805910) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 7453340380972290916390) (lf 11074117765)) (node (lf 1044931881915957384) (lf 1116998272247857216) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854107422429315212) (lf 1080976068271980620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 675614716265152520) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 864785696924631068) (lf 8560181070686570725444) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 7896071253637961613364) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 9150639026026098540640) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 8191237149027105013768) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1008892084881145884) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 123158187999296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 1130494776001740822) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506491) (lf 1071933684510752780) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 954855486690852904) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 102261427224634) (lf 118211393151171) (lf 118211393151171)) (node (lf 136355549880488) (lf 1130514569895690302) (lf 136355549880488) (lf 136355549880488)) (node (lf 3309935) (lf 8560145016600784257046) (lf 3309935) (lf 3309935)))) (node (node (node (lf 335881) (lf 15704580202) (lf 7453277332776530870314) (lf 335881)) (node (lf 8633913991695749628042) (lf 117659287634006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 116555078467668) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 6493992579054663139336) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 8264952078723155656732) (lf 8191327255104513048646) (lf 1812127763)) (node (lf 1466419) (lf 954862083089530932) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 138002266234954) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 1071931485487497224) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 8855491083462813499420) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 14227816532) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958095064) (lf 1130511268944838682) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 7231979442191768993812) (lf 3490121) (lf 3490121))) (node (node (lf 99517413531813) (lf 1116985074618499112) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 918839883811356736) (lf 5973352517) (lf 5973352517)) (node (lf 9224444023324234498250) (lf 1130534361642156102) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424633) (lf 1071939182068891670) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 810733703893778460) (lf 8191102056431446442020) (lf 1138821)) (node (lf 26940786663461) (lf 13691617356) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 105559962189888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090831) (lf 6272523563778688778248) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112711552868493) (lf 1053958868151468043) (lf 891809488611885104) (lf 112711552868493)) (node (lf 3154468903) (lf 131952938975334) (lf 3154468903) (lf 3154468903)) (node (lf 963886882651390098) (lf 1053959967663226966) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 8264979100320919928860) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 1008905279423381556) (lf 134152566636692) (lf 134152566636692)) (node (lf 136354006221012) (lf 1103463281961631756) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162407) (lf 8781316788803793485836) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 105564391079976) (lf 1302683) (lf 1302683)) (node (lf 6644392003) (lf 15033204832) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 1103492970520854566) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 7231817313704694988822) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 864790088797028363) (lf 972867685371740196) (lf 1409359877)) (node (lf 92919941079177) (lf 102266124943418) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061920104516) (lf 112156897656908) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107185) (lf 666607517010395144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302673) (lf 128651921014886) (lf 7969903271426765963326) (lf 1302673)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 128649974825050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 7231979435594699227144) (lf 1941725) (lf 1941725))) (node (node (lf 963857191810515078) (lf 9150503880653881835548) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064422427) (lf 117660227125306) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927826794610844) (lf 1130493676355878932) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326257) (lf 7231871351402665394188) (lf 3326257) (lf 3326257))) (node (node (lf 15101075601) (lf 864783494143279144) (lf 15101075601) (lf 15101075601)) (node (lf 55531042086981) (lf 7822284280641524072506) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 1130534359763107882) (lf 8121032805) (lf 8121032805)) (node (lf 3506533) (lf 765694405394120726) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 13691314252) (lf 7969876236634862157862) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 112161729577036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 963886874530332756) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 8781325793804024987656) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 94568469790748) (lf 999906875724660804) (lf 5435957261)) (node (lf 106114751766673) (lf 864790091347263540) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 1080992560946430052) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 891787498379329544) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 1116978477548650524) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575931) (lf 131954281152576) (lf 4362575931) (lf 4362575931)) (node (lf 123160269275294) (lf 1130511268676403222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 675621313334919188) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 963862685945610280) (lf 12013854883) (lf 12013854883)) (node (lf 117661570228358) (lf 102261427306554) (lf 117661570228358) (lf 117661570228358)) (node (lf 58830516477995) (lf 1130525565012131902) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441009) (lf 882787995705966614) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92368171745412) (lf 16643981319) (lf 8781505956480817807402) (lf 92368171745412)) (node (lf 95119232770189) (lf 1080981569856733270) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 1053958868151615572) (lf 62127843434573) (lf 62127843434573)) (node (lf 991349) (lf 738665111048454152) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 8855247889082935050268) (lf 8781650087062056714310) (lf 10403094675)) (node (lf 12148170899) (lf 8634031088580233429044) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 1130485978969063432) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 8560289124092278980616) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 837764099965665320) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105565935583390) (lf 128657088397396) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181492323) (lf 1130522264061280282) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 7969876226739257507860) (lf 3391821) (lf 3391821))) (node (node (lf 6641602578041397330052) (lf 8855491090059883266088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973254153) (lf 954868680830386240) (lf 5973254153) (lf 5973254153)) (node (lf 9224444022773874507946) (lf 1130531063375659082) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3187075) (lf 8781650060673777647638) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 1053928081825431563) (lf 7231916400593078714404) (lf 1204359)) (node (lf 3288670247) (lf 15033794656) (lf 3288670247) (lf 3288670247)) (node (lf 129206375243971) (lf 8855491103254022799424) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913600174) (lf 7305541231908302716936) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7527046280383705464964) (lf 117654589980683) (lf 8560262124484747264048) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1117024660526923888) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 1080981565830119510) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775456473) (lf 765686708812726280) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670533) (lf 7527136358968959959068) (lf 117108525670533) (lf 117108525670533)) (node (lf 434217) (lf 98962892423220) (lf 434217) (lf 434217)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 675616915288408076) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 11275026472) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 136354475212896) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 1130525563401519142) (lf 1908841) (lf 1908841)) (node (lf 3211615) (lf 7010501420816051503126) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630618117) (lf 954862086109429812) (lf 6494019617145101828134) (lf 4630618117)) (node (lf 128104447402121) (lf 918839888643194944) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 1008918473428697164) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919587504) (lf 5682272789415183171592) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1433739) (lf 774711505353768988) (lf 1044939574134571070) (lf 1433739)) (node (lf 11215908654132681310224) (lf 837768492777685044) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 1117024657037197402) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986733119) (lf 7969849198544423469064) (lf 7986733119) (lf 7986733119))) (node (node (lf 188437) (lf 8634031075386093895708) (lf 188437) (lf 188437)) (node (lf 32439015923739) (lf 12483084346) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034719) (lf 1130507970007253012) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522869) (lf 7453277316283856453644) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880251736208) (lf 918826689000734760) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 954875284410613892) (lf 918836584605384762) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642281) (lf 1130514568956166192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424615) (lf 792716003158392854) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 14362402902) (lf 909818389563260966) (lf 581639)) (node (lf 102815948431523) (lf 963886880033259604) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 9150548947436481200212) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 7231817306008113594376) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 1116987276057837596) (lf 8781650085962545086532) (lf 9731940489)) (node (lf 132504104607913) (lf 7896125296833490157620) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076770979996205891734) (lf 1117021358502264934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 909801896888844296) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 8855446047466539712540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 13690945612) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 1130522263792844822) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 7969732111551181389844) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 1053934678895706152) (lf 1351717) (lf 1351717)) (node (lf 7047012421) (lf 1080966172667330618) (lf 7047012421) (lf 7047012421)) (node (lf 1630361895557480490) (lf 138001863278660) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 891795194960723990) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 1053944574500093959) (lf 8560172049193664806954) (lf 352267)) (node (lf 130304007577741) (lf 11543560282) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 9150639019429028773972) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 8781388844198808289288) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 112160655638556) (lf 999917870841004112) (lf 12013723795)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 1130496974085505032) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 10537312397) (lf 1008900885806055464) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 128658095751330) (lf 1130494776941264932) (lf 128658095751330) (lf 128658095751330)) (node (lf 3342673) (lf 891794095449096212) (lf 3342673) (lf 3342673))) (node (node (lf 810742502000967812) (lf 864790096044884020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047094281) (lf 963875879414054976) (lf 7047094281) (lf 7047094281)) (node (lf 16175177933) (lf 138004279394384) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 7453277323980437848090) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335435) (lf 1080956278874701864) (lf 7453340379872779288612) (lf 1335435)) (node (lf 3288670245) (lf 16107536496) (lf 3288670245) (lf 3288670245)) (node (lf 1053955576194228362) (lf 954875278034370636) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1974385) (lf 5682263782215928414216) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 128652189450330) (lf 7969876249829001691198) (lf 647185)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 123152013983834) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905574121688) (lf 7231916385199915925512) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 954848892909928580) (lf 8265006121918684200988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705065) (lf 1053941275965571124) (lf 8120705065) (lf 8120705065)) (node (lf 1558297154224209946) (lf 1130507969470382092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 7010456379322219577356) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 128654135607336) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 16643981412) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 1130507971483648042) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440993) (lf 7010510428015306260502) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 1053941275965161483) (lf 7969786164642314584102) (lf 10000343173)) (node (lf 128104984289417) (lf 105564659810368) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472097464516) (lf 1053954470105088076) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958547) (lf 7010438362724686807048) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 8633832917002489233436) (lf 8781695118660283990078) (lf 1695879)) (node (lf 97318524526761) (lf 8855274923874838855732) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511405016791359471638) (lf 1117015860944076896) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640521278) (lf 7305793433487435923464) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 172041) (lf 8265105201110486532124) (lf 172041) (lf 172041)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087631) (lf 137998642053140) (lf 6376087631) (lf 6376087631)) (node (lf 3326265) (lf 8781505939988143390732) (lf 3326265) (lf 3326265))) (node (node (lf 2617548835) (lf 8855355982071061905448) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8634031091878768312378) (lf 1630279) (lf 1630279)) (node (lf 16644964585) (lf 1130531061630828592) (lf 16644964585) (lf 16644964585)) (node (lf 3441003) (lf 7305766419586253045782) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 1106020) (lf 1044926379995037734) (lf 1630343)) (node (lf 6862972516324592599178) (lf 116559776104532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1008922871475208276) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 7969687068957837836296) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 7527082315773431414812) (lf 8781560015069509140550) (lf 11879456905)) (node (lf 8855234388183685070992) (lf 918833286875807796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 137999850315814) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 8781559980984648679432) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759242) (lf 1080949679992897564) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592315) (lf 128656551526476) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212121) (lf 1130494776270176282) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293511) (lf 7453277320681902964756) (lf 3293511) (lf 3293511))) (node (node (lf 88255274414891845003001860) (lf 9150593959243499175976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436399625) (lf 7822338327135587500096) (lf 5436399625) (lf 5436399625)) (node (lf 130307900334283) (lf 138001997496390) (lf 130307900334283) (lf 130307900334283)) (node (lf 3506547) (lf 909809593470238742) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 954875280248963148) (lf 7969903260431649685546) (lf 1400971)) (node (lf 1062946280693907596) (lf 123156845854816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1080981565830021206) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 7305658325498614562824) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 10469802012) (lf 8560289168072744091736) (lf 1220629)) (node (lf 4094074901) (lf 9150548929844295155764) (lf 4094074901) (lf 4094074901)) (node (lf 794713) (lf 1130512367248523272) (lf 794713) (lf 794713)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 1116987276863143976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575921) (lf 131955757547606) (lf 4362575921) (lf 4362575921)) (node (lf 107598678058756990325784612) (lf 1130514568150859812) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473749) (lf 999880487445594132) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794660253702) (lf 1008905284121002036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12101532535098593280008) (lf 105559962107968) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 1103512765488545886) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 909811792493494298) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p36525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45846da414980fa052291cc05500e6114c14b87130d961ba406780a903021c443638769246e118c2338db71b6a1734214838b081948de2a785530ac613346dd83db1b6948d63508a8f0c0e2a4a919c03f226148c68b08de2a45f35a48b08d6aa45b03749165129808244a2916c04100d948ae04282b70dba48a63f88728a44f00fc037522580ba0812911c05d00d9488637a872d8fc21ba2367c6cf0e59487e1138cf0a43b04e467c521b80ea01dc6b0521981aa034468252178c0e280a90acd630306352a909cd6103063522908cd4b026e34d2907c07b02ee471a379c7ef0de548363e286fea41704dc69952098326031a903c6a112fa181c4bd51fb8552475a8fac19306e9027635486a30d4202748fa807b23f647cc15491e704fa073413351f3a3f6360c6cd821123f6027435486a323e606048f3827d240b0a941ba51f3a3e6479c6e05203859201b28f9d1fb1b3647d403d809d0d521a8c35082b104fa0a94133802323be35d403a91f3240203546fc51f38d460a9435091f500f6099c00c91f30896471406381a11c01480614480550d4647fe8e6837706d947ee0c991faa3fb05d48f151fba3ea02741398dc123f63434068805104de36bc14386a306da0dd41bb82a91b36089c0e182b70e4e1b0c38781faa3f747d4023805923e601aa8fcc7ef0e1d47de02c8068a3eb02748f391f18d521a8c350827f050601fc15291f0a3e7027435486a30d4202ac05780b106e20b3c06c827f050647c60e38266a3df1a848b084371bce376c1e98df8a3db02a48f5c6fd23d31fc437351e783261a8c14f838306e1479601e806ca3c71a8c8f0c07d02bd477e0cc91aea3bb03b4096409da3ba027410691df014a360c10f83831b81477e04e820d0cc6193c184830b009607cc0e28d9b042e086c68682391b8147760c986a306e20274154829f1b36085c6e0409d814202746d751d990061f5a050c6a30d4201fc050409d80ee474c1bb8193013a1a8c8ec8374a3b700f403551d9850a0aa414f8d9b1b8201548e4d1c91bf1475e0c991d58d460dd289fc081227d474e351836ca39f1b3c38b47bd900a07e63fb87bc83e31c5c05486cf0dd9052635191ce81430a94131409d8d46060404e814906e9027604e8d750306356c02d81811432028409640a583e2004c0fc40a1841a060c6ad86a30cc6193c008802301da07cc6c1830d03b227f40a789f4813b0604050809d0d4601f40af816302e605940ba801101ea350c6948d5b0066021436e86c70e520294106813500de3432052c181014a0274351814906e20ddc1c182b71b8147460e181fa8293060435180b7018a0aa414f82a523a2366c6e08daf1c02070c2a7836d03020294050809d06ee474c15b8d750e4e1b0c38d81ad049a053c0a488caa3a71a8c0d6815ea3a31a8c0c581871ab635d48e7c0f502c5473615b91cb81521c9c3f786e4a3931a8406a82b70e4e1b0c37280a9089a113c8e151c7808a024a8e2c6a108b6115c8e1cde722c237c28e0c6a3017602f41ba51bf8d4646f605791bb81620dd2037c05900dd46e632b864f0d3146de02e82a9236b071410247d18c521b5636a87d0a21f19fc35e910f0d2946ce06b806ca363037403451af8d4646b603e81628d370e4435583cb06df119c2b3436d86de03041b641d18cf2141c34d41cf839e074433546d78dae1fb28d5c6790d6146a634085a30d29469e0a6816ca34b19fc35f51a38d2a19bc36987e4a3431b643f9c7f30d4d467e2de82daa33b1fd42ab519b8d120f0c25d51998ab21fd63ce86d38da61fd43535197a31a15628cac5590ce612043cf877d0925464e02381f2a32319dc2438507023212aa8c7c557231b1dec3fb879ca31713742ac51898cee1a6a3edc7db0c95461e383877d8fd21df28c2c04b03e5460e3c987a50e8d46063bc878b90061e2a8bfc78b10061f8a8bec4bb0ef21e164018784a2f71a8c1a3834905e20982399c7e90e6545e616c82c7018d45de01180250aed45d6152825ea2e70a8c13051718d76189c40088030f9545be3f387e90f3d45b633984e1090212428b5c011004a0eda0e4c1c9038e0d2a8b4c3470696459e03f81c7054a09828b1c52322c545962929163836a06cc0c9838489b30e6426c5161810211841cc8422a2bf19ec184515da2ba3b841ee8ed0a2bb454c77283e11d9d456e08e802303e9456638791578fde1c9a1a5c6a30695455605980c30365454e1f983db1da9454602f83caa29f0374035514d85d60c228a5c0b9017e00a28a4c6710b06451e35387ab0fd21fe28a2c1c9039619aa8a1c05f08c20f228a0c0810d42342489fc463084544f606e8191036144ee23580c6a27314942225137832a152a89ac44d08f9156e29a855aa26703740c881b2a2630374897c05900d544b6076811e8377149422441b5837602bc0da512b8bf61ac234fc6770d3d08e602c80df047201b2894c059047a01b2893c0e105c14496150861a89b30204230841a89a7136432d84d2a247340c28b8d08a24306540d985610d61153602f8391079515262a680c30a91447e29686b0a23b101428d911b8d4e1e2c88cc8030fe5445e3f287a98fee1ea288ac6610ca6444e2fd91118a4a1ac2887c7e3221b200c400510b8912122c0145109839a0a8c10551078a66121428d510589ce11c488146958cde1a52881c3c307f5) (ReplayFast.packedGroup 6 0xa3430182bca51f200c3a04de58b0e163c6f2528d8726112293dc0c306e916362c68da4a4b304dc69e5249813a1aa431c8d98a4331a842c78ba0a4271a848b08ddea41706fc0fe51db8e3a48a415d4c45988a02742c2921d23ae0a948ed8d490b9a01e4146820d24f649d28edc58523ae0a9406281930d460db490e809d0d521a848ed81830316482c90985cd0c7235b43128ba6a41746bc8f180ef035a153c09b8d40a3b7475c1528c4500aa027422c8079243a0a34106813923b6482c67b91d10e261b2c37492190151482e8eb82a50d521a8411e827d2466482c2e68a1ca3b71aa431b8d990b9a36b43118587174536663508ba70c0a2e82622c09d0b0a48748fd86a90d42195c3278d470b1a36142e68c45027233d411e86371b321a643118cd519b6166c6674cdf8306062c6af8d972492478a622c6a90d4209f450e458d854a475a2c2d1fb0d461a8492c85848b1736442c78ddc8b0b31140ce8149013a47ec90d91db0b16163466f8d910c0e1612945c7f10db94a068e582ba8b0b47ec90e9287013a1a848b08d8d0b0a36643029280a50f03546c95281813a47ec35091611b1a1174926921d051a083435482bb0e4e1b0c943928aa4a70f7c6c94cdf813a47ec0ce8149188a162c8ed921b243a0834929809d0b1e070c90e828d041a1a8c66f824f0e361b0c393836d06ee0ae493cc6251bbd337e303809c8b1b1a846af8d6b0b1e45846b4458ba3b606740a48c4523f6027435586a90d4217342c58d5f0b1e35a491a8d710c0a18e4659853d0a6a326466284c90acd162e04e91db033a311490e91fb06ba49e40a4921b0b9a4a346cb92351b1a16342c58585249a366466f85cd08b20a3410686a90d461a849409285065e4a1c51886c304fa079c3028727157a0d5415c52818d521a8494081d704fa29e2946c6a90d42145c302928b8c7232ca944d26722654a1e372871b049e09440e0814f1aee02a411e80d119e9446632586a722321f5a942c6bf25071a9c88c88008db31e9c36c88010d7d4a0635486a10c0a32cc31b85bd196a32a4337857d234a49fe88687a6a4fb377c91a8df4a4f7070c2e6828d041a1a8c127871b0d861c9c1b683770c0a0ae28ecc64b23b21e9a93cc09d23b6070c02a85cd033a052490d921d051a0834363c24f0e3a1b1c38881faa4ef451c2be47f98ff21a9a8edc19d0292486c622809d243a0a3410691fb0d461a846c28d6100aa163c6d19161246a476c6d28dab08b2061c05486e50d861c9c938c36d06ee181415e51ff808e024a622c19d0292027490e828d041a47ec3508c4522c248d493892771b0a36ac6b08da508be01e48ed8055033a48d46d586a3030e47fa8edc05b019203440668cf723b6346a93bc6a30d42496603f82a504c649648f8926b80b600f49355271833a311491a8149013a4874146820d23f6494c2e692751abe49c46cb527580ee01540e19237049e1c44939c7f10e3949c604e91fb041a487462292530b9a1a8428b8caea4a701dc0ce92350d4245840a4805b1ad636446f6818708be4804064923d81a2033468191db1a451cb63968712a46b119c9224c45a47a47ec926819d0292027490e828d041a31146af92370e1e1b0c3938d6d01aa189415d4c458d5248f4125923504fa075c938807723f6493404e921d051a083431c8c4524e6494c3128d93038648dc38886c70e3a180c127525380f61a844b28091083e0314929527380ee1a8c6f4925f1b22035431292011962053c5eb4c458d461a842e68bd5195e3354664832f029a188c8a48963075602446225271a3e248d604e86a90c721a845468603246949be37287ef0db548f691e91fb24b233dc6d1926d87be369a92cc6a30d4201fc152826324b247c291ec05b0d461a8491e807f054a098c13391f1002649ae06b806aa4d31a8c350860317a925963518cb117ae05344b2526780b6499603592638d5600f401f817ea47b368c02d8da724a60f4c058923d1b4149863018a8ea4bf116422e8ddc8da302a436886eea4bb1b2c92dc6e90151496603d86a30d420a94131826f0481495e3f0875ca4a706748ea52518e2e1e643af524d80aa015c6c6524b88c6154a91cc1bd04cd48de0e181fca43b48e491b80c9243a016c8ed8cf901a636e290ecd4b243a48e491b80c9248f01648ed523f871612e41e25237a47201ec04e923b23f6361c14b8055041a48dc0c081991ac601d49255237a47201ec8fd8d87013a49449298d9d23aa02f40629237247e493291bc1c324760a5c02a820d0d4205246b1923703fa163c6da9161248e36dc05485cd0dce1b1c3b492451b7a145c2089255870e0f2a91bc1491ac648ec14b80550e261b2c37480a9030e36f491b8db8a4a701ec35186a1054a098c13782670026006406c806b0481494635186a100ea01dc6b18d9d235e0a94927c02304cd493691d829700aa0834925c0a90dd21b2c38980550d461a840fd91d1037a3674921c2a504cd48fe8fe9214a473027491d91fb1b0e0a5c02a820d0d4647c468e80a100e636741b6923f2486064c0548375018a48e46a592150316478c6de9249835a153a91cc1c3052e01540a492471ac636d40c3858f1b7a07f491c8db8a48f05246b181871b7a49162668552a4870a5c02a820d24831ba4365871323a148fe68e80cf1b7148f6021806aa4771a8422c845d1b6e)) (q (ReplayFast.packedGroup 6 0xf7c6f453479c0212e46ad53459ab6374c073833502ad4d0e6a68d5308124c62977c6b925dd4d069918d9e8ddf1bbc054533f8d7237b299ec3352677173412853399ab2145c6a953379c02145c8e153359bce1ae46f1532fa5a24a1c9975333a6660a4414992871ba54cce9688d9f250e4bb2998c7e10d914cbe36584591b5d4c9e9769326a3871a848e1532d8d4237146e791610a2e371a995c6cb0a2e36aa994c607178d4c9e6cf82931ba54c961ec83931b854c8e98a8daea6434b44936531f87b2376a98ecd2f263747046ba53198b9a104298bc6b91be14c5635c8daaa5db0a449765313832a064c6e7440985220cd4003800902ae102412953118d7236f2359d1611bd90cde35983372231497e92f8de708aa37c2987c6e501514c36978828b1b3d48be350845708b648ba985d30b052e0a646c4530b9b360a546e9530183224c02918d2311bd937662118de307260f646ec530987b2359a983cda107b21b2a981c3df1b890cbe19783370d664c0a982c5cd179107c60f881fca60304e406180c10d424c0409c81951ab2030435c91d71a994c0e1c6838f22314c0630e8d5aa5ff17346cf52fd8fee1f663ec864aa58b02149628716a5f71a8c97cc35f13194bde0e1833504994bd619a8364a57f030405a86a10d4606f40e192bea5e736bc9678d82a5e30a441438db0a5df17346f652ed853236ba975c0c301824a1a8e2c45f23891cb639681fea5d31a8c1af8b308ea31f143a852e7a56a2eca972c7990e454b8e3188614a5c30a8430e52dda5ba35d2967c1c7259d4b7e02d819f098a04ba96ec3351b5d1d4e0c280750ea54b6e03d86a10d4609ac131475386ca05443a987990e014b6693780a8a5af1b9c05451eb866a02a48f58150a5ab0a8431a52d39b3a0cd46d852d180fe34b2967c6a10d4601fc1348264a59b1214299851ca36b01748da52cb994e101461e52c180ee0932695c141027634aa90fc6a90d421a8c14182810536099a696c6a10d464b023a1c7f70e8520f63e2872082bf057c9658d63243e20f4696815f041a489a965c83d1a5a057c10692cb00b200fc06f806ca59734bc67852c9849e0214963c723258b1e6437151ff80f6036c13991fe8da31b443bb52c380b21aac0bf926323654b060e682a304cd4af60818107126d20f607f92bd02be0c5c0af820d0d4220f409f8cf101ba01c295ec64f0cc60c2a959c29d040501a60348d2fa56634bc6968149027234aa697c13f00d301a49598cf119da052409b8cee80d34acc0af80dd257a0834355864f0cc61a8433080690082010c18684af17362aac5b781d9020e34ba959c6a325664a9e03e92a6a57b1a8443352b382be08349598d450272489c67852b380b603b409680af02be0834038806719e1477e0c8812c8daf1b5c3c051b5853a46d28b7d16f0ab1455e402878d8fee1e323f3c7e90fcd057e350815f133d20a637680a88f1335940a48d4c8ef71e243d2880a8dbb1fdc3bd415fa566477c95e882922ae36c435086a3031e058c0af91fd004603bc0b28d1f1a6e01cc0668033010a1b743f887292582099c14282a70576374c3128dc8a5831aa4350827f14394afe1338d9ea2af455c95ac3770d421a8c95a52bda3be1a843518d65257a0ddc95ad2b516714af68ef8d652566455e1c292388e371c6c8ab82b6a4731a843519238a57718945ed52b98d421a8c518835f148548e695a8bb290531aa4350807f00f609fc414522180aa1a8435191d103f648e46b051dfa566477c9108d62a567479c95952b58d420d7c5a652b38d424acc1648a1ca5671a8495982cd14394ace3508b4d25660d7c32b864f0d424ad411d86991ba24ade5cd8ba90b522e9a95ac6a10c9e198c184831315554ace35086a316714ac634385390d7d4abe6e384591ba54aa603e86a10d464aa2956c19906e94aae14d8384a55309941318023018246ba953c18f01de058a952c31b15554a8e01e80d7225d48460c7920f82c603bc09a8d368293065c0a451df8332477c0a4920f23ce4842950c2ad053e0ae2907c1990d460ac415c9207855a0dd28d0c0d9241d1d068d087409003200c40091a49aef488490e809d1aee481a8e0cd610b9a35aa6bbd1fb2442470410b821f044e35dc9168cf4a53f0104037529d842e357a891d12319e14a6e10b8d96a5330ab48ea5297829e15046b852958d521a84235863d0c314a4e061861ca52311a430e52878d421872938d24d041a36146d181ff03f616240df8dad047a35e2924c46b0a9d488615882b9243b0ab48eb51df81de477a8e3c0af016a471a8f4c0a923d21c728dfc7ef0e351b2e3508da522c2368a361c055051a02a437486cb0e261b9436187270d4649c491b4d4f8386163c1004cdf8fc21c4a622c6a11a06458467f458d8d42116422e8d9122c236322c2c0530152488409542b9a3f60274106921d0b0a311415c8d910d4245846c6845d1a8e014c943828d0d460db40c991d706ee03141528cdf1b0a01dc05486e51b261b0c312872705790ae69248585013a487435186a123820db48df91d7016e0314152858d22c2108c00a8393057235446a783d900d633ba91ec0d501510ae61bb820d057204e40358cf68573015414691d10e1e1b0c393860305711636351836d06ee46fc8e080552492311404e921d051a08342c681c303f61c3c3618727247a) (q (ReplayFast.packedGroup 6 0xa64696935304ce4c2c14d80a90dd21f843ae931f080649e46c6440380a2362c1e24299880249b4365414ba3aa052c22984591bd1052e4b2930102964b449908da3246a119c6a48553098604ec6d4414ba3aa0a640c2896526de052c2018965030a01d49b38d95a602363491a84671a8e154c261813b1b294d9e14c805101521ba43f087130dca1fbc393930126ce03142a99279246a130c6dd8219056e0aec95a93738c0207fa6ddcdbb0276352a93cc6e50fde1c9c6da8219053249e415d536780fe4c0435486a10d46098c1338019037a071c141936708ce4d5a9b3c6e90fc21c4c14c80511b6a08640fd4403853201d40c2805101521ba43f08713077e100c6c8858b1b6e08640ff5253896604ca201c07524a60e2c03f805101521ba43f0875d26021a84351858f07be0f142598553018a099c6dc81bd26cd052e03f807500a202a44b293010d421a8c14d92cf23de099c00c81bd029635f42018ddc9afb119c68bc0e1018d100e37387f10d8a1b943f786db00ea01446be8d210062100a0a5c07500a202a437387f10d8a1b943f786db1a2e00c49b98d911a320e2c0a5537380a2163c10981f09a2f1b9c3f886c50dca1fbc36d807500a235fc68b838b005a052e0a58084a6df0a6403a8185260249b46d1923508ce4dbc6a451d592ca4c946f891d526e311346fc51d59b5e01fc696835d2616061403a930123aa379c91a84671ab64dbe2a980e7096616129b6c6e90fc21c4c6d7807f1a5a366c1ae930b00a24bcc10981bf03f54c96350846b264a4dae155861ca64b4c04235855325c24cf49929351246a130c9a693659b5204ec6a45351a69e37742268ddea69f11542278de8a67b0a2c14a8d86a64b4c0423586a1264a4cac9a58da2a65711ac2a984b3030a01d491a934d1bb23522992c46b0d420f7c9a7861ca5c311ac96dc6a125c13766073858492cb25946ec86a122c2378c1ef8df49bb325946ec80d31be94a5e6cb8e010d421a8c6f192418b1e2f528f7c29b25b537666ec89651c0237b422c91ef1b9e49046d585cd252e47ec6cb52979bb2259470092411b5601d40a386a10d46479c6de82b904321b0c94b89a6a4834c043519204a3df37644b28e0108b201d40288185053202a437387f10e3a47bc968933d1b5547be6ec89651c02116403a818500a20a6405486e70fe21c746cb91ef1b56173419a81c304a547be4b28d971bb2380422c8075030a014414c80a923de36f410c92410c4a37d292ec5cb2231490614c9280a3df01fc37387f10d8a1b943f786db12ca01d402886a10d460a6c96d82671a4e06f40168403a6a20214201814b8296002a6e1d1fb1b9125966ec924112ca47bc8fd932d07be37226d9d1e71b9125969208dd9264a4cac4b280d101a6372414f8db892cb37649208965264a4cac6e980810d4203142118393050a45848e2818700ea370c14f925d1b66362e2c783d91b15370e6e1932ca657020435080c508460e4c8b0932aa6ab1ae46fc5325a64a4d549afc0d101a637248f38db8a6ab25946ec93250d4249048b091c5030e01d49af925d07be4d5292ecdd31b8a363492e8db4a6bf4c9492093550d4245841ef935da3ce37129aad3010d460dd46e453259bb249048f7c6b923dd4c1e1c980db089147be35091611bce47561ef8df89b074d7421149659b06259496891fb1b3d25966c1924101021a848ea8965018a0a9421193252659370e1ec8dc292cb47546ec8d831ba649049aa896526160a3414b91e71b0d259635080810d46099c0138421084a098c8b091c5030e01d402886a901521b943f786db0eea4d448f792db012218e429a930712ca11f46c9858f1bbd4c1e35086030c0a49a40a689629ba702746e951d59b06367c8ea924101021a84062842307264c1a8ead30123a9360e6c180c51bb21a8492091610102108c1c9932b8d724c7e98f8de69b074d546c192d126424caa9aac0d10196034c6d38db925b634926c1cdd906ba4c2c92091c5030e01d402880a90dca1fbc36d86b91b054d460168088a3df34941ef8d209b07020403a86a10d4636bc1338027038e10846c1842523de00c40448d28a483145c6ec91c5030e01d46f8935f248236949b28dc705520a7c9aa9350a6cb145c6ec9316a4834d7c6ec851724814d560689354a6bf376428b93010d464c5c1ba8dc6a6a336446db925d84321b0a920cdf1054a1ae46e34dd98d424d44920808122c211946ec5241a6a237b403a80511bea034c226925d050a0a8415582ad054e36f46cb8dcf1b5608640c292410151497692e9286a2b3086415e915923a149769a88df508d20f7c6f14db380a2116c92e8db29a3b03440658d1c9b67014438983d91b1636cc0e1821903f94c1e28b9306a6a34d7c15582a1050a031405b8517030e01d4350935126ca4da68b0842307264da41ef8dd587d637529b4cdd71bbd4d9e10c81f0a6cb01446f48db71b22034c22893638386086405486e90fc21c4c0fd5351a6be0a9c05e851726a1375e1ec8dd6a6bf1a849af936188ca18729afc6a10c3a145c6f4846907be37729a8d3510d954d7600d80c6a6b71a849acc2ad0c394d5e06c80c6a6ab479c6db53538d4601fc35082a704ce009c2328422a6a3145c98086ab0d521a849a4808108ca107c2118393089203641ef80c7269f0a9c6d3534d8d424d2e153861ca693) (ReplayFast.packedGroup 6 0x1d4028930125b64c2c05486e90fc21d746fc8de10aa612cc298926d24f910de03286a10d4602e40628463080610dc6c98de90b1e32bc5e385cd06be180c9b78bff1962495616882628d87001c36192db1bed1b0e00386c31bef4d546fa46c3818a02fc0c2800700ea4c04028846508d237a46fa8d931bbe0e2c14a80a90dd21f843ae86c3247e0f149298d548d871a842c486150c6237da003c6c3000e4c0492a855307be49a292ac4672605370e3ad8d2d8fe21da2361c6c30896113c229844d25b6470a361c185000e019403a930100a21a84361855309664b6c98580a90dce1fc437e871d0ed20f7c696927900be458491a926d26864dbc0708d8780fe0a6c0634d2da602154c25983df24da35442628d2c97af020420f46c3800e119c235930b0d860f7c6c646c380ea061402880a90dce1fc43b4871d0dca1fbc36d846308ce01941ef91d51bba2f5c207840b0b9a000c6c3400780ca01d402886a107be001c6fd86c31b9e37140c3805f22c2371c6e1930b1ba602a437387f10ed249546ec4dc38d420a8430c86311b8537ee3508451089a48c2361c00707be4b6c98593350d42458403a818500a202a437387f10ed201941fa86c31bf64bdc0c2807500ca1b9c3f886fd066a055c071805f26024d146fe84c9025d37ee37387f10ed2019403a8dfb26d91b0e02f9254871f1a84351807f04c60e3616980c6866f03840d9400787be019403a80510d42112c3618dcf19ca37140c3916108d2371c9858dd301521b9437387ef0fe21b6c37e87691bb2000c003838d071e055c0a98353267e0cdc6cf533fa3de347c21480889bb34c642058d9f085247bc68f46c388960f7c032807500a21a840c28dd9261602a437387f10ed24cd48b081550d8637ec97bd319267d37ee35c8ded1b56102c8f784291a4d1b0e1ef805100ca37642258075030a4c2c0548155266a4c0437387f10dfa0fd405f8387000e055c19a86c309660f32361c44b018a02fc05c86a10d4649b435c8d591b5637ec13384c90d85055637387f10e3a1bf40c2807523864db42048154a403365c35c8d9a82ab1b9c3f887690dfa061422580b30172019403a91c326da102c19a8425084e10a40aa8ddb1a52059402480949bb30614225807508ca11a46ee8d8d052a02a437286e70fde1fc436d86fd0e3a1da45eb840b000610246c3cda323de02246904bd7852a01d42148d2123de4bdc6d149a99b0a47bc68c49659a3e47bc6cf46c3804604ba032c06526be37643618bd712ca14c46c39349135201d498086a11b2636e46ef927d043245840c18de908b248026c3cd8700ca4d746e946c38d8637668fd93489353479c9a446c397ae25949808d870aa612cc03286a90d464d9c6e984532692479c31c814b05724da491a84c323ae0a946ec86250d86060c0a78d47043226a2361c45300ea36541fa82190d8636a26ecc075028e48546ec8d4aa6d31aa431c86a11b1a36d410c862513dd4d9e6c3935da6b64d265eb89652602361c2a9806524d3371491a84c31a9a04ec6e64dc387ee37425ebc06507be370c1ef8bd71b0e01944b2807500a249a46e9845d1bc2052c3ae87e10dd202a40a786a91b2618e42c78774a4d30f7c6c380650d424d646e44de19bc20e1c1c5934924271a846f9c0810845378622e93010aa612cc02883c50b1e364a6c3c06512ca1aa4350846708d6374c6c38dc5086e37846da863923f60ae43128d8d043227be4f5860713dd3786032896508ce4d746c3c06512ca11ac6e986a90d420f7c6e48bd71b7218e48fd82b91b26163c10c89e90c0627aa5ebc06507be36ca3bac6a324d22f5a0a5c28d052e361a032c9650296034406580d31b7237cc19a806524261dd2692c5cd16711dd621b86a10d4637a496d8b390b9a37e221bc4671bbd01960a580cb01a6349403d80d11b7237cc19a80c926021a84032933b1bc2107c21b8774a677017414e80c680cb259423180649bc34b6c6f48df90b9a37826f9cd2523de369a6f5cdaf23de34a2032c14b01a6032c0688965080637a46dc8d2523de369c19a85cd1bc203440698db90d421a8c03283e5134e08d46fb4d8b8e3a362a6f0c6a10d4649046c9414b92ca052c23180810d424da26ebc0810d42108c1c9801b083e1aa414e80c701b606ea696c3f51bc11dd61ef8dd682972594980814b0896154c9a787751bba48d42618deb1aa51dd64b2814b269e1134980844b0aa614c49808ddf098649f409d8df28297052c148818512ca01d4980805101521b9c3f8871d1a5a1dd46c58ddd246a119c6a98553098637ae09d8dea8eeb34b40a5829112ca4c048ea8553096649e4990877524da377491a8d52a6431a849b55279a60247542a98de724f2130c09d8dfca63f0a74943477592ca4c048ea854f0aaa154c259814b052201d40c2805101521b9c3f8871d0dca1fbc3ba83350a621a846ca81c304a6101493692790c26187c89a927da4fa355293ccde7246a356a936c18500ea37628eac46708d6379a696c14b052201d40c2805101521b9c3f8871d1a5a4d246c5c335052201d499d4d2d92ca4c041ef84030a9e0f8c2b18df2880711ac6fc414b830a259403a86a102961004040846308460e4c201829926a634b48e18453242534b6350916108ba4c7a201d30108c6154c25980810d42108c1c98387004e45841ae80510d46)))) (q (q (ReplayFast.packedGroup 6 0x484268bc07d02c6005c68b4ce58d420a8430e8cb1800e11a405c93010d4632c41ef8d6d0292058c6aa80ef026a34fa658c00726021a8c5ffcd690292058c6a880ef179704d469c4bc7826a34f244fc1491a921a8c03e930102c603bc2c6c1351a65102600393010d421a8c6b48da3249e058a0a5c189031a35640a48d7081d336949678d7e813b36246e986a11b8a163c657400780c6001a032c6a31661001e0328007029603a45e3809d23f60ae4204858d0432227a5e3c0e90296112c9ad49d580a245621e4c385053103a61e480e885334ba45a240e9853203a2365c6a1246103a60a580e90d4237e422e84591bbe45846f44409a476370214cc14b02aa367c14c86cb0802115c9928daa85330a649a7415588964d320a5c00700ca052c0aa8409013a0ae4113889f8d42275c30389d488130554980929882ab03a4204807500a2052c003815525a24c3405486e70fe21c7437e8bc71b92019403a889e978f4b446d349d980a24d8a3ecc21923a110260c28dc88793001c07480650d46372419a838525d22ec20aac14b01d2364c6e48295030a36320a5c0e9000e36e2074c0650d421a8c074844b089e114c2268dfb23864d6c0a591611b8e03ac992414b889e113422586a11bba020421183931ba903ae19a8b3081d3001c03286a901d218e407591fb23e60ae40aa83df000e03a407591fb23e60ae49b4814b0d5218e403a8147260201441e480a9030e485491a8dbc87934c0435186e70fe21da41e492051b390f2635091611b6e019403a85cd081e11cc65940eb800e1aa4074863907be019498086a301d62ffc1e492d113b2102431286b91796339419a92690aa5102607483c925a24c9c03a805100ca0f7c00386a90c7203ac4ec818501521b9c3f887690e3a1bf40a386a308110f265ff80eb000e1aa4074863907be019498087d9079206140c18bc70e590f2607480eb000e1aa431c8065079232c46e943c981d24c2c03a805101521b943f7872701d6001c354863907be019435183c90c4a1ae45e5835f057a08646ca8d96879303a4985806507be001c354863901d61f6402f8bff07ea0fac6fe8ddb07220f2425984c924da356a5ffc0eb000e1aa4074863907be01946d992d1264e27640c28bfe93b31a846e98dc51b3e18948b089d897ff01d402880a90dce1fc43b4871d0dfa4b4400386a901d218e41ef8065028e1a8c6da846717fd36d63518de71b46189419a8bca9b6703ac00386a901d218e41ef80650fb2119c39680e901d64c2c03a80511b66374c6c4862504324a026d9c06507be03a400386a90c721f6423392011b1b01d4028806504324ba48e64bff99ca1ae4204d1c31b5e4b742048bcb08e6102a3ecccb11bcd03ae00380e907be36c46da8dc101d64c449808553099a130c6dd40eb800e119c98840e9a6021a8c90383df000e019403a805101d203ac9689321261a11ac234872d1b8a368c054833517fd03ae1ef80e9260203ac3ec818503061cb46e28bc7a48a35323ecc3df01d203ac03a80510d421f646c482190512184c30f92808fb30f7c074806500ea014414580a90dce1fc437e871d0fb2227e19a889e8fb30f7c07480eb269a368c02f83eb07960e446d040eb80ca01d402886a1018a11ac234872d1b1a371414a821901521b943f787270c2a187c97482bc81d317fc003806500ea014435486a10d4636c46da8ce3030a4584234934d1b6e4c846ce92d3267a2f2405485cf0c262f1c373863d0d0a1fc42cb85910dfa1ed40ab87f701d603a43ec4cb18c4a0cba4eccdc70b9a32ca43acdbd0972352a197c6a11966181c65841558c4a089c4ec414ba616052c8f94007a602001c02e92d1053a0554225832f1bae4cbc94391c510ea374c22c8db290eb471403293010d46339419a8ddf10ea35f26ebc32f0896115422d8db39bea37a46eb854e865f112c2278453089a4c848e1415582aa0cbc0c28db2865f479c19746b388d637d2197c155000e4b44032805100ea37246f08da682ab4c040aa832f030a060c8f3872d1a9a154c2669302865f479c0aa8007053a017403293010d420f7c197932124f2374c6e78dc522c235f43598dc6a4f30a74968805d00ca4c0435086a319ca154c2a792791bae49a419a8bc910ea17346be8ddca4d3368c26684c326c9339635086a31bc636ac7009161066a4c146f6432f80ea01440aa8007053a0f7c99980a90dce1fc43b492d100ca1a8435192f724d233946cf8dd31b8a45841978dc6a5ef055498f8006a4d30554003829d25a20174032814726021a8c07080c710ea1ae496e4881885222020aad1e702a937661c5931882ab0f7c0aa81850e5a119c6e2415587be001c9689269264e019403a80510d421a8c05486e70fe21da40aa8ce51b3e37146e9916108ce371c6e7832f8b9a37641978bc882ab001c9689269264e01d402880a907be019435086a302aa1ae493e833526522f2293ecdab08ce368a934c00725a2019403a805108d611a439683df1b8a368c6f0c335052202a45ffc6e70fe21bf438e889f82ae0014126472d830a061c6e74007a3ce001a361c72d015110de14791d0800f001c21b8dc88d671a8403f92ff113d10de00380650d4210dc22586b325b61b0c93c860917111b0e22e8df88d671a8436191c51c02117422c86b326691b0e22592da886f1b0c0038437030a) (ReplayFast.packedGroup 6 0xe2c20584292546347a2c6c517066a0192002c71d0dfa001c67d83350009107e02d83632436001c67b8da51b0a015420f8daf08b21b942c680a9268248d42a98da31b4e12cc1c58d59019e0f1468d875f007a46cc3cc8239041a1c5c9058d788b1b16346d248758aaa4a22372c00719ee36946d784591b0a015402d83630d521b9405493410a6249f46d38d59019e346c01e91b3047e18d46d6875d8c422e8a372c00719ee36bc22c8d8500aa037c6cf805b0dd21f843ae86b924fa0e2c6ac83c5096601ac008812e8b1b36bc22c8d8500aa1ba43f0875d268248d42a98da309660e2c6ac83c4883f001c67b80df00b60a8420f80c7001e01aa20fcda51b4e11341508d8500aa35846cf800719ee0d8c90d86a108d611a46d58517083e02a40678d1b007a46cc14c842385ae185220fcda51b460e2c6b08dab0a2e11340038cf724361b9c37487f10fc21da4389840b084e10a46d08d1b008649c48d9436386c60a441478d8886c734f46cf4005849a00140e181571b22145c6cb400786c64c0435086a30b1a02040038163004a108c06291d6800f001c350858d22c2107a2c6c36326021a8435186e500fa058c01192430dca4c042c68363000e34bc43a840323fa47c46bb4875a43a0d8a372c36326021a8c902836326021a8c37247d985520dd2372d2071b6916368f38363800e0d8c69c440988d64c821b1c6a106c64584040800726021a8c5ff836308121a8404093010d46345c0b1802508460f7c2318df688131a848b08007260211949098025072646bc6b383d91ad10d8e3ec836325a236d4351807d2602058c0778149178e1f641b192d11b6a1a8c03e930102c603bc0a480071a5e4b442c6436386c61f64204800726021a8c985887500fa05240b180ef0dca06240a58d5108ce2762372c4090fb20d8c98588750d4601f4980816301de05245e387d9261610241b188750dca11649b846e58d4601f4980816301de227c0a48d8d1a6a34c403c805101521ba43f087130dca1fbc39380071a5e08649b982ba90eb001c9808d751ac635ac6b48d5f00f2116443a8189029648d46a24875843203440038d2f00a21b0c300928086c71f641b192d11a7e36d22c6c7750b1a17346a147759b2a356a201cdb71b3a17346e04363877e1f64204800726160d8c0a487750296100c6a3477588121f6498583630d4601f4980816301de008c32b8149077e19843ba8d1d0fb24c2c204836300fa0524351930102c603bc69887d908124c2c1b18149112e1a8c03e930102c6038c44f83bf24be2f2c43a48978cc2195c1df84db00f237c46a98ded0b1612e444b4bcb84320144694858f0d8521d66db8d4b10ea01e42c247758d421a8c0628db286c70efc92f80070d5235d46b58d5f0b1e2f2c31c83630ee92f2e2c78079000e358c10c80d100a21b0a201c3df08051f6665893210fb127662a984c31a56355a3ecccb1260210243ec89d900fa05243518163002e03bc01283cb179534d66a581351a69276699e8007260235ac6b48d5f13b2154c26684c31a8a04ec6b749d9800e4d346b080791ac603440a58d71245e27626eac51522311f66658932119620efc68b81491a8e102444f86a300fa4c040b180ef250e0a9c3ec8bc69a8f001c98086570cc2052c68ec5531bc2153a44fd30123fa34723ecc38b08aa01e499e86a300fa4c040b180ef0292014405486e70dd21fc43f086c50e26227c3ec8d319a8e04d469847d98d4601f4980816301de038c02881c3001600bc3ec8d349a2f001c1ef8d6c99cb4bc49868d9c883f35b41ef8d688813001c98086a3081235943c4807d241d102667293010d561aa435084091baa4b4414e8d171b6a020420f8423260e4cea6eac409000e4c0435086a31baa375c0409161084635a401281629baf375467284092602375c68b829b1a7f1a8c03e930102c603bc0a48ddb178e1a8c03e930102c603bc0a480071a5e173469f4ddb8d4601f4980816301de05246c64dd7800e4c046b48d751b6a017c03f829b1b7735f46dd4dd58812001c98086a11bae10249808dd50aa612cc2a783bf19ca4c2c32b86611bb605246f0c56309ad376e1df925f000e01446ba8d5f1ad636d42c7838b259e0f146ae875f037e084c3cc871703f93756204800726021a846ea8dd78102108c0128393235e4c226eacce5077e4c2c20480071a5e4c0492f8dd51a2e0a6c991807725de34a6351807d2602058c0718149000e052c6ad93470b0a032c6944dd5800e35d46ddc6b91ae1345e3518d169b6b001c98e4409881236d4201c0c50172001c69793010d421a8c20184631ada37a40b185cd0046099c6d34db599ca10246fb4db384ce36d2204c0c5017e02e4672800726021a8c1ef8409029636ec96892ed1b66058c011820a8d971ae43654dbb800e0f7c204814b19ca4c2c6dd4409818a02fc05c80071a5e4c048ea8d7d08c610242e68ddc9b77031405c93010d421a8c6d9814902c6008c07782671b6a45845e5cbcb1aa136d60038d2f1a7e36342e68bc69b67034c22580071a5e01443508d691aea45848e08d6b259e47bc03c8d5d1a2a02a4018842924de02226cac5cd1a9136366ad8d43826a350a5e3cbc71aa534a68fe8d289ab336bc2c78d8491031aac354807d00f6020468a8445110235aa69fc58d1a9134f614a8d849a731e246b286a300fa)) (q (ReplayFast.packedGroup 6 0x4b6c6e992191b89019600280c325b6030405a86a10d4601946f8858b166e2e8419a835f0c0636945a5925517450196002819501d6001406192db249a030405a86ab0d521a843518065268247bc1338445037a108a075c191000b1a84351800500fe0a6c133801901d608046b28d751b76001410080eb1aea357c6b591ef0d561aa46b4858f088a11ea100c0eb0d460014350807f0536099c00c80070d520ca467d8dd304020efc6be841f265a372431a8dd10c420cba100c00504960ca44b292cf1af600d46c4805501d64abc6e3807526161a8c350807f0536099c0de8dc5071608046a680e70306002c36287f10dce02a40678dc8865301d407586a3000a1a8403f829b04ce00648f792cf0496061419483bf1afa161420f83310d9637c2198c6a90c6a1aac222833108f61a6e3038d98883f037c00c8013083d0cc66fc8deb266e0cc22c2c0071a06053e0038d0d08b233d402a814e865303ac98586a3000a1a848f786ab0d52497c10083290a6211142c28ce71aa637c42c58de91a462e1c5d08b3716ba033c195926d0b13121488e45858d521aac8f7844500fe0a6c35086a304ce49340de824b0847108c8f7824b0d4211ec2c489a90b0a364a23dc6a108f62e1a2c4c6a10b1e377c69085858852181c5af447b974210145ae442380ea356c6fc8deb25e6379c073842286531a8c00286a100fe0a6c1338019259e47bc0758075030a0ca406f846d018d0cce199832b0d6a4462194d25f249a0ca2100c6a3000a1a8403f829b0402099a1b1c6b91a1103ae35180050d4201fc14d826723de1aac32b86a90cc211141b1846b08d203ac6b88d691ad635b468a82010852351426d84b916a903ae002836308d211ac35486ab23de111435186a100fe0a6c133824b0cae19840758dc71b9225946e78dc5040210a428b8d4d09b60e3e25c8c2686c71a8c350807f0536099c00c838f0c3103ae03a80eb0d42001403f829b0d46099c8f792cf249a4b849a8832904020d8c6c88d531bba37a46918ded052a039c25c80cf0b090d8e97092db0166493403a91ef0d461a8403f829b04ce06f400c801304c64b3c1b180e708f6145c901829888f737d46f18d811a4e108e1c580350852033c044800b26621b7a1b1c6a90d56111499c8d551a260cc62148b568653001c0a78d028403008c00c812c829f001c67a8d0519e633ac14a80350852033c04ed2d90111001635086a3000a03ac3af818503061cb46e38d891b3e374c6a692350b9a371404e858f029e2f52075c0eb1aca4b840a540eba5c21cb2002c3632436001c00280eb0ebe0ca4198820119f6371c6c48dd31a9a037c2e680e700aa001c67d83bf00be1a843518b3917120534996890308ce154c93184b302561bdc3e2871523a20834036420186c61a843518335084636446a98df100aa070c0738b390d72181c6f6820108ce154c38b84b30f321be4095442386c60efc19a86a10d4621145988b390a2e1dd42e680e71b3638048ea81c30aa612cc09586f70f8a1c841264331865203ac35083311b8e36246e28dd30b1e17345d0433181d60ca43af86a3066a0cc46f8858b166d0cc619480eb0ebe001403283310cae198468e4331866a0cc43518b31016602fc35586a90d421a8c59c8b370b9a10146cd8de7165616242228e03007a107e11f806c8663001c35086a31a4a3432032c33500ca145c23d8e00865303ac3af800506c6367c6d28d491b5e1164194931508ce154c259926d08ce154c261854f000e33dc02c86ab0d52369c0678d1b00f635f4198869b087d0cc601e807b01be025c04a82bf02ee4b0a194cdaf19c21a843518da31ab22cdc5c38ba106660cac28c86b524b903ae00280070d561aa415080eb02be35946b58cf11ac235b402c80df065211a4063807b0ea62202194cd4502be173c66e86570d4619849708d6909b635c425c8b2f16ea1adc19483311ba903ae15080050d42108c94886570cc24b8426d80eb0ed2371c6e28dcf083e35323b4c6610cae4b8426d86a3066a019499c87691bba37b425c8b2e8ed31aac35486a10d462ce42028b2b25461112075c0070d4633ec89180ea88470a8400386ab0d521a8467b8da500b2037c2118469018e01ec434885b0ea7111420288508847352432b866125c2368c26d8dab083f12e428b8b74800b107c002875f08461d4c06f854301be016c096801d0022031c16291b08ebf4c6c0af47538166001420f86ab084616343a984670992159c944475388461634059805b06c61a8c2368545226606e40b2926306ee46c411f82d7025a038c3a98dc71b2237c419a8de5166d1d4e35087531b1237246e98dd11bca17343108cd48ea70cd43a946e5a62e37b223dc5cd252d108e00386a10d4633d467d8d031a1a0cd42e68bc9224648d49208cfe800b4b6c07082a100b6001c350800519e2150c0968011084646c2002c46908d6038420f805b06c6001c32786630d4611ec0028dcf1a120cd42a18377025a038c07687531a820c2c0818a9888f74934070805b000e340c6e38d910a8611ec3a7812d0fc2004438991b1041a47422a1d267227911ee1bb92f4800b11a4926844b01c2107c1b1921b0a2e00143f886e70f2e02a423d858d096621d42a1458d80b604ca23dc5170896016c0038d0508f6494c2a140058a2e11a4235844b0ed200142c68dc91b8a) (q (ReplayFast.packedGroup 6 0x173c15580651ac6052c11b822f252a1a641c2827d061235c41be820513ee1adc28a8a2305d20d4488c414b9ac6359402e838506fa080c4c781c5043e3572032c06d000a4b443af80651ad2107c6b683dd1ae501b600292d1000e193c33186570d52052c67d8dc71b3e05540368237045e1a641c2827d0612081428b8dcf0666374c2e6832e840b27f453e8315147501b60a5800502aa36c49688d9f1b8e1aa4350806d1ba617341028d7b04fa087c4be4205800e11ec67d406d800e33ec06e805d055601b20aac0070b0a33ea0a5c00525a2193c33186570d52052c1028335042a055411b822f0d320e1413e830906620ca431e833306c6193c32b86990d460df45da831b15610d8e35086a31b7e100c6e08db90c422f6a199c2ab25290cc635183311b6d0ca6331864f06120cd419486a306630df451143299b7a145c2114215840a0cd40a5800525a2085411983310d460ca2119c2ab04130174104421582960e120aac205066a052c00292d1000e1a8c67c8155070a08541be8bb0842b001c204912282ab001c67c8d030d52343431c8154840b0014968814b19ca061490d80070d5233dc6ce8da5040a0834117838504fa0df49518d1b019a4ae451d8827080e4732102c007000a4b4467b80dd00ba479400292d1029636741be83851b4a1aac3548d1b040a36bc31c8da7088a18942148bea840b001402e82ab040a001c9688cf701ba488a0a5c00502964b4499382330b0a0cd414e818525a2486c02e80070d421a8c6818d0d06c617340ca887b1b1635f43f88cff0dce0e2c10a80071a0a34342e6845904a21c8c3cc876b08ea1032119c0e1000a4b4402e800719ee08cc8f2800525a2346c0038cf71b4a1aac32786630d5214646bc8309066600fc93180431a6636842238167060210ac46f414b800a052c2c2c233053a01741998205802608122a1c191018d1466119847b80ba48b2211c6a317622f3418a8ab6829701940038cff1a0a052c20fc29d0d424b8a199c23301c2488a197cdd325a236c40038cfb0d521a8411b822f0c6e374413e86231525093602e806d80da081210ac6a10d46497c054805710ee17346f3414b87ba342a074d1e904a501962349320800b1aa400280651aca35ac6b1814b01d235d431c8385066503a66b18d6d032a357c02a80791aca4cf4235854f0ac635bc1c280e9042a06246a2923507b635a2074c6e90fc21c4c074414b80ca35ac03c80051aca35c40a586b91ae9052e6b88d650296357c02a933d1ac635b412686e90fc21c4c1c280e99abe01546b2929d06fa213491091d1054e3582032c00500ca371c0748385032a001c1978cfa81d336c46c48dcf0a2e0e1410b8dcf0e5a001c67d80dd0512015403a8dc9049a1b9c37487f10fc21bf438980e91a9a039c0a981fb02ca4afc0d840e981ba150a032c005000e03a40ca80651a060e14197c0dd00b249940d8406580ca00143548639070a107c197833386fa2d3c3019238865f0e1435486390d46338c19792b506be0cca075c35f01d5107e99e818500ea37046cd805506fa085c8e443c98d362e8a0dec5192231055600386a10d4633dc68283350b9a4aea074c0650dca0f24032800502aa03a40de8ce906fa0cba1b1c00706c50f2600283848667180c59d432f85321464351832f24710cc635086a308064b4c973432f8b960ccc5944155837a3802032c005267a061403a86a90d421a8c032807f054e098c1338019038e0a0c06c83c902aa031c19884691b2236dc6bf8de9249a083c19743c98d420194153929286631aa400286a100ca01fc15386a304c6099c0e3828301b2006499e818500ea0554063846b08d2493407483c90a2e1acc94d832f81aa0df48e640658d420194060929280cb001435180651b6e369419a838506530df4594424d81aa114405442018b4245c20a7c6eb015103a60de8dbc80cb001407480651b0a0cd49518d930d561aa4351827f088a053c68c4065800a03a403292a304010856226923c840311ac2a785630d561aa435086a304fe11141008335146228a42028a2484034cf46ce8d1b1b4e36a4066844d26560f6c6d1406580aa4cf40c28201066a070c0de8df5089a01d46de80d500c908066d581bd8a2e0f220a7c429144903a699e818500ea001c67a8d0519ee33e402a80d5089a0cd40e1806581521b9c3f8871d04990016002818100ca35946b58d5f00f2015414a92eb0ebe35d496791ef08b2357468a803501d202740678d6c81d310a46b64065800a060406080b5000e1a84351807501d233ec6c48055257e06f49858dd3255e01946cf8965259e099c6bd841f1ba2161c10a8dc9019e07c2032c0e9037a374c0028dc700ca0efc2e681950d424cb45c4406d802601b2074c005018202d400386a10d4606f40a78d031b2237c41008da504ce107c6f7858701d21d746f442019be21a8435183351672181c59b414f800a06540de8065077e00140c080c1016a1a84351820104964b3c8f78267077e01d40a7841f0661080699183350d421a8c59c8b310b9a4cda0ded2eb000903a635086a31b4a03a4131821505a20b3497d898e81d71a843518b3916621014595406580ea0014061924d25b6497c0328dc71b12374c6e292bf0716163c0c88d4d01ce03ac2e68d9f12ca4b3c6bd803500161b143f8875b247e4c4a075cd890186) (ReplayFast.packedGroup 6 0x1e420643c580ae0f120fec05503f907fe02a81fe8257014c095440b80f2102a207c079081d021e0398086811701cc04543058cea0c1224ac673092912663398498892f19cc24b44938ce6124a129c07704a5104603c8410892319cc24845838ce2160a2bdc6710af515f6338857c8e971fa43ed47498fd21eda39ec7e90f0d1cee3f487628e6f1fa43d5472d8fee1dba34ec7e10d391c8e3f0873a8e171f8438546f18fc21bc238ec7ef261d1c6e3ac87568e2f1d643a447138eb21cda387c7a50f451c263d287928dff1e943c046fd8f4a1dca37dc7a50ecd1be63d287088def1f4c3e046f58fa61ee2376c7d30ee11bae3e987648dd31f4c3d646b390061aca373c8030f751b9640187b28dc71d543e446cd8eaa1dda1adc79906b51b2e3cc87c68d931f1439e46a78ffe1a9a363c7fd0d4d1b163fd86a68c971f7c32546b58fba192a359c7d70c950d6e3a5835a80171b34005469d8d92002a34dc335030a0a441b2443780aa10da34cc0d7007a47da327c05d2565188e295919083a31a2c0e8462180fe45ca2f7c07f22e9106e040841a813701ec04d409780f6025a186c67b06191076040841c8843020421045e98d4217a2105c05d0415081e02e820684cf01fc133425f80fe097a130c07f04c1098e03f826284cb01fc13243478d460d1a255c679095517b635085ec825b016c096407180b201c204ac07b0129024e03d8092813301ec04c413180b604c2097c05b025d12c633c84b0895b19e425644a98cf212a2257c679095d17ae35085ea8bcf1a842f745cf8d42179a185c67b06150c3e33d830e8b1719dc34c45858cee1a721a4c6a306910d16351834482bb01f40ae415b80fa056a0b0c07d02c10f3602f83cc879f017c1e741498802052228cc0071889145633d914c88f70e648a14407808644c2201c05d22110f2e0038d088793001c68343c1800e34121a6c0071a050cce0038cfe84a3001c67e4203800e33e20f8c00719dd052e0038cfa8283001c685413382ee0f22017c14b03e200bc82340a98e36093a017d06b03863fe403a9087051211d47b4802f1e7a03340198167259100be23a8f691ff249ac7599087032241ac02d8133005e061c85884c5028242ba017c02f0432034407281c300ea0a2402a8141215e132426290a5015242c20f8c14b06660d341e58203080502a622d80a903e21b9c3f886c50782002a101c28b00ee080c7f98e5b00aa070c10c86c6840701dc23a828b030a0cd410181c304a61c7c3f08406840701dc7988f5901ca059c128820302a111d60c8846f80b647721a6c333069a0f2e7fb903d20ce01d419a829503860f2a1a6c33302960d34201c4031d29108e2b98028883f17cc35844038322016c09680ed1eba04cc201814120fd100e264907907be41f21e5c2530e3e1f841e5434d8666052c1a68402880f0a2c1e5c71300aa057c8e8434d8386064403b828b00b604b40998011004a038c07b80ed069a101c72d8f5301a2086401784090796093a204c18d200613342628ffd07c640021e5c1c300aa01dc38f871d0fc21fc436487130dce002c91b80a90782112c1e58ffc880f036403d8335042a059404a8093036617ec29286b10cf619e43288d3b0bda4af455e44038666052c740819100b604b409980ed1eb2050482c83d1899241441ef90568793036403d80950126444c0d9436380b6477a199c20f02950cc62fd827c842b01dc0c28335042a0542117d2290e39083e02d8191025a004402d914e8297052c1079047210e3fe483581c300ea0a2402a8330841f083c7fb903d20ce3ed403a8185066a039c02a82950386094c117871f0e3a1c8c3f087f10f321bd43a6870102564bd40a883770a7a059484980dd032a06c2107c28b25460ccc1b18ff51e6a01d40c2820f202a0aee0209130841f033402a81bf041e00d40fd87170e1e1e643f786ed0dc61c9c0548089057611bc83e4363838601dc02a828b0663093c198871e86670a2c81c8ff31f463cc403b8185066a039c12887230f321c040a8816724663d62198c7e10e26085c8e8432f804e07da194c017004a0f2a117c075045d0c260ca856303650a6602f83d0847306542a9422f82ae08561298203907a1bfa0a5c14b0406085474081391f4508560af82151d4604e47da421586fa058c7d681391d29058e14a8055030a4bd40b191d082bf085c0af42039d6604e47e041638e261f843a7415f84363a8a0a5ce5b02723e4a0a4d1e7000901b629c8a6680d71d543b640698db61fbc37d4005800a05240348d53031e478c0b9925880d300140a3806900fa1a8c0c781630046005c036806b25a2367c2e68dd30556082a035c005031e47f40368d1f23c605cc69b8033028e1e24029806b1b62001c67d86a300fa058c011816500f21aa43508d89042e052c0af8d9f2552099c90f82a7047a374c31b8dd10c460f220afc289019a4b148e8414b80da01ac6d88217000a051c0c791fd00d2052c4cb840513210556506835f141501b6002814700d201ac1c2818f23fa1aac354844500d9052e35586a9088901ae035800481d7009400883ba80d705240c7807d0d46058c8f1817301d6004400b80e100d501b6036829881d7001c677813719d901b620280eb167d01960208238800b001c32786630cae1aa4351800525a201b40af8cdd1aca35ac6788d610ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc6241852086870a941a192ac8db701ec9ab469d809202521e8cbd71be60e4c0dd41898312060c1e8418983123e340c58ffa831306240c2818d1f290f460c381851f89032e06980cb01a23ce21d3c03d01290dae07a836286cb17ec223421581f60bac0ad410d814a07cc176830a81d30a3c0e186da807307043cc402f805e03a481c80390fe1010602687ba807341f401c80cf00823cd201cc065202a06fc02a8ff520fa08443a08065202a01d407280390602101c83980411e6a059c21680870dbe1bc4385869d074e0432074c0e900c608541b292331cb50d96390821587a20a3c01782151cb63d4c0328772842b00bc1b5821503220e0c1b2421581d200bc1e88b31019e0a3c10a80650ea23cb410887fc8ea30f443d9821486d70dac390c3d1005e1e94390436b81d20f440178b31019e1e9410a80650ea23f047cc821106d51d463a881371e091d461478699041a04dc3a84721a4660852211c57508451026204845108b6436a204d0f1089e4372074c0e907a200bc3908fff027e3d4c204897d11023fe24bec40901c20a3c02a807712fa06e410d8145086e40048e78563200611440c6882892fb0654801845112fa06447c9497d851e070c02a8077031220a4972824e88130a3c02a807707063fe410d8145027240047c9843701da06448e792df025e400c20484511051220614f874c8e4300bc1e880e90e421e94440821b06d5220609c84751f81216e07091a102ee011413b8273012a200c3d5c52923551c8639087a5853e0e0c3a6c19306e51c8614789d90e411a6e29586b086d70a3c4ea420f853e0b82074c02f07a20a3c0e1805501d248cc72d8ed71452083c10a8365853e0dca10ac28f03863acc4be8335030a0c741b2420f87063acc19a874d0d3503a601780e107a2070c02a8b31041e396c7168a29026e050c7228ed900b603a40b2821507060dac3d240e99452038418481b11db60e0c0c3845101d23aca107c02f07a20a3c032820f1ea61dce3b98ff0841f00bc03283d101c2216c440820f07061eaa440c041005d1ece34c820d07a20a3c3d9485b80ca0384020885b041f0a3c3fe89a911023cf4107901e9103070c1088880945306040c981951d6628a476d4b31851e3b5c7be806520561dce01c82110ee51dc61ce839b0cd50f463b88e81027e3d640a2813920b23e8c076819107a128a622880e8852301dc14891ea8ee300bc06f87670ee103a603b8291066a03a23d1c525087d1dc60178065201a3d647f981c101be01047988771208e0e0c0c987a293b3086c4ea475183861d447b447fd93aa3da479e87fd203d27560e18750842b3acc10a8e2c935308447aa497d83863acc3a8c3350ea2094a3d9c1c30f652596241851a913f11a48a8489788a63d12440cf2d0ee23d523f0c19f02591dd62f985ec86d70e0c680834d053e01ec3ba80c71cda112c108836b030e3b6c3f084671dbe3b342c7875290f7003c897436b851e070c03b805510524b941b5454380b6150a1b2c36504a521de13a86b08d370ddc34d48758a521ac23bac383053e036c8ff804704e61dd242dc383108b064c0d8483d8bf20a02413c369018d200e08f812701e2457a3ffc0df225d1ff601987728ff7183c0634775812e0b840bd85f70d61010606f9246805f00bc7fb80411d4604e409f8fb508ea3d7a020c04125461dd2020d06725463cdc81e828f008244c23fbc02505311dd679b80cf2121010601f80411ebe4064107c1670ee900be017820f0fe33a5409c813f1f5a11d47ae47ef8f120eea107c7ef041e3eb23f7c1370e8348cc7ae43398e820ce23f4c39105311f86156913a874f0e9c0ef471f8be217b2017c02f0512070c127871f19be085c21b47158d921c523efc2e906711f7621680868fb714a4255402f9fe600bc81c47d7899a0a623e9c391076d1f2601383b88f8f19dc35847c5855a186a3e0c10f03c600a2042d2c701090dae129832706d51eee25283ba8f4706e43d181b08f73008c0fb47b788d215323a8c7510e3d1ece127871f19be07ea3d6c19d08dd1c6e38d86a68f57064c3d2c1b90f47149c0bf4799850e476c1274797a28e16023c9c02301ee0c2c0fb40a987220eea000c28700ee1da400080a88f0317d413f4775806a070436dc085258e093a017c287005e1dd479880cd0f021e4c10680dd244e3d640b38033010a1b6c8df824f0382403402091f68f033cc43cb900d0f323d6415d87808f3348cc7408193028a04e482c8fa301da0f461e8812e8f2f03341438077006a070412780a90e3e1c2c18981dc8f27089c7404789872e0e543354279808e09e421e80968f0f09e43584781827e3a023bbc1870e391dd69518e81005e064c6c88d8f027e04cc7ac477383820c0412781dd0e161c7a017c005005d1dc60b382148edf1c3c2ab476d808244ba3a8ccdf086d04ce02281328e9b094c939874c8e4304fc7b4421581ca08521b2c7210ea20d92054c28701510cbe00a832e8ed301cc915409d80e60272361c0550d851d9e01f912e8ecb0a244ea4215852208523b1c0791bb11d7e02b8d4e8ebb165c8ae475b8a5a45923acc52b22c51d5e025915a8eab1a8c8b44753851e49d23a7c3f522a515fe338857e8b0319c42c0415180ea05420fdc05503f502260398088849f01dc127415380ea054a0abc07502ad02160398084881b) (ReplayFast.packedGroup 6 0x3cc47aa847910d616f440d4f558cee3d527acc47910d53d56106801b001a0eec2e0885310be02ec056805908e20eb442782510bee447c0d94f5387be3f2a7a2c01b001a0eea725cf3100b2162c7258f451e8f0f7c1ee8eee9e8b017c02d80591da604e47ed4f438d16162a79bc1070931224e4498f3100be016479b8ee907be439a79ec4810921224e7988f3700b6017c269885707ea12da444c8890d16224a79cc68b1e7122264498f391111224e27684ff11253ce602f805b090e135a444c4f909fe2222725c0bf01761a2c2a844b780be016c02c8ee91c9612dc7694f37817e02ec67985509e633cc405f80bb0a9d3cc602c805b1e5b3f8c09c8ee28edf1afc3b7880a9e2f047c1874edf90360c5c4164ecd9bc62f2a722c23f00e11f76264812e80d3033c0c381670a2e1f740348e4483fb0a5c0fe4eab8a5612a2037c04300dd3a568a591509cb70e4c20d4e4581ca059c0a94e03839e4892700c37d04520af26fec093223e025a0abc51702ad04ae0c180e702551d4e029818b105105d606c817501251c9624686e3874219aa15ac0f100260bb408e424f80ae163c03c85cd03861d4c127872524e61b8c96b82b50c19262e18e8313131537ee33d912a9bf31b6c1e84df788ca17841d0841c906f1b1437b85d09027204c08181071269204e474810515d5203e41b880f020e204a41bc105020620da6fac6a30d6137c634086949bdf0eb46f6c56d0af537ae68184da9bd30eac2d7857a9bcf064c6a64d2f8a6a34bc32286430ba21ef435d4d2f8a6a34bc4304de58cfe1a526f1c4f10b56377e1d68cec9bbb16742b5857b085e376e37e87ae99ff180c2b68cff0ba121b617781130619218629a851a90a305142ae481f8bf6024413f481d904a20744328861103e15ac03d807f1a4a15ec0eb82810bf60eac428481f904a20744368865103e1ea43e680b7016a0dd46ecc385056218a2436cda110d922c62e0858a90d31cdc3e7481f810201fc2ff860110d217d42f5481d904a368440e881f0b4e22c240ec5b90b4220726ebc07b00fe0b246eac1e704f53746334915e9b9f17348214dc9817202dc040807f0cb2369a6e3c1051b29370e2ce857a9b8319cc8cc4dbf88e6189a6decdbd1e2e109c7894dbd885210ac7e74dbb8cea46626dcccf51a4536de23883a9219d36d62848cf29b4b14946d24db3a21a1af26d1c08100f6008400785f31b4536c61d7857a8c97192c6d7c6ff092136b637f864a9b5714b42224da9816a02ac0d94da78bda179c2f8861a9b4b17dc6ce4da38776111a39ac6e90e69368603d807f05a2363a6cfc5230a0a32c26cec08100f611126cdc56d0af9366627a8d978906124a6cac48109ca124a6c9c4050bad364636286d50c4d363e2fc827e9b1b1b14374857a9b174a0c35e4d89890614d488e4d858b5e468a6c0c5350a3935fe00e80b502591b5e36b84929afb120c4e3cbb10ff126ce67a849083ab271c1d589b283a7074c0ea866a89d3441c27485331a1535ee22a838b078a370c2084d798ac615426bac4590716163c1e24d738d0a1af26b8c0e1241135be0708195018d35b623483ce9ad70a6c1348d69838e097a6b3cd671d56086c8204d678452085c1138e88900320043f14d65875a4522390c5270a0a121c39048af8ada1602454c8a9115e16742c14d63809e1fba6b0c3a9075a220a6afc429084e3c026aec6290daa1faa6adcf5f1eca17347ad4d59a2ae14726abc5e70be6106a074c5cd01d1355606c8f06912f225c7a384591e8500e62e68038827704d409d8f629aa7145c2054d5187ea0fac7e84897889a225a6a7c04b0245353603f82a5018d352e8b084d91a9317cc2f44d4781f646b26a2ce4f0b9a39126a1c04f005135060e092c09a7f0b3c2fd8d3d811e09fa117c287056e08bc9604d3b850e34e60e0824e849b0314059824c9a6f189415e4d3588ce0f3a681c4611a0534ce2e98d3186ba092c1a24d2f8e12202c3c886f70c06174432086ba85cb036c04b42dd85ca02c416e460982f21ac229fc53f0c121aea695c46b224934a688686ba975f11dc8b8490d921a0d5c5d74d2789be4652692c56b0af9348e24084df092534862b586050afa164c68fc6e50f4d34762ac8d1b8e1e202a68cc5230d61345e29184a8824f03bc0ad4121824e00440904d158c061af2689c35d25613436077815c9a171e343ce85589a131bdc5e64d07854a0dca682c5f10d61340e1cc91509a03196c8c44cff8af633f639b87be99f7075c8af43bd8bf60ed61da8015077933e63628cf78daa18aa67ac6ff0d8d33ce345918899e314d42ac4c458cfe3112677c2eb069533b636e87a90af619142484ceb85d60c32674c0910891339e175830a99cb17fc35d45d58fe61b9c2ea4ce385ae18da670c487095933763628cd58dee175a658c487095531162d7869497ff19ec3584beb84b60d2a5edc4dd0acd2f3630185d497971e742ab451f8a6a147a5e3c483176b1e3c5d8c77d09250dc615283709673045c2574b318dce1fca514c4f309220e94224438d85860e324ecc1ab034a031a4eac119061905be084816e8e0b4a3c38249a984b617a24bec7f305d24a3c19e488184b60d123fec2eb06891fc616886388f770ba419e47b3838e09823d2c07900ee1d023ccc119061d1dce3f387be8ea30b241c247418ada175a390c1190955)) (q (ReplayFast.packedGroup 6 0x2b2456984e9158d348e8bf886092831a8c3588de724711c1e33a8bf906aa45cc0b8894912c213a44a0417186aa04240b887070efa348c18a8b8097f319d45fc917306b2247449484e912352fe65fe8c1309d22fe2927c94b12d213a44a14af991ce2be456548e395f2239447884e911c549365838b11164e13a457d52479be6009491b51bf97e245cc5f7491f980e46fc48f52458ada175c3df92438e6e37ba920c5bd0c7948fe4928c0b18222fc46008109247b14d41d68f7095f30d5c8b98b03161a2c742748af893130c7c4c451c39232470a8f4d1e918c533562b68cd50f2148ee1689235269618e291cc655068d48de0c7815ca46b119431c5231854a27624f1c31113c52ece18a8bb2a45f361c1c2522d86a21eea3b4c2190ed11c6e1aa83818e360e0267eccfd0bad480e90187a4a43348646364c53a2e6314a907c3c30b2117568b9920f0ba93e0e1d6916c9933250c64c8c87192a042430284791f0548ae26e91888673244c1748338a4532c9458c86d30b524742911c603221d48868b98b3119a5487e2d48abea43b45cc5988c6a9b7319d48b98cbd243636e40848b3112bd486e8b98b311921486618a8beea42b0c544925211862a2d32907c6031635482e37b920590121af28f2d1e517e125f633a897d177d480e3a587bea40319bc3398af2a3fb18146b94d09862a331a65ed1730d8a342465e51eba3d60d641aa891ea3f7331c18a8c0aa3e72c344738b11159619c42b6835719b947ae8f58cbf23df0c5460351eb8cea45ca487c35106b2243a8f4c9551976321c08483ad09c23dba8f2c31518ed478e1a8835912252afe36987e51bc91a9e4778353157d0cf635386c50e2e1bdc19e47738ee637c28f0caeb15e22bbc2b685ab0bae33f42be51df8ada175c3df91dd8e6e0eb445748bb92520c6445d51db86aa45ca493c35906aa249c49085ab075a33fa8eac35906aa24928e8c7e50d29472636e81f9092219142eb51c5821212648c3816c958b2b341ab88e892332b141ac835512312b1647083571589470e5758aef238319c48b951bf86b245ca8dac4790c5546ce476835715a133e623c8cf8a36307648a451afa35645cc2738c52a357139c62a51a785a20e128cac1cd0546099a8c8c18f036d45d655c8b0d11ce45d45884ab595d6238455a8aef22eb19c42b6835319b92c863038b20a2e715b466e490986a20d641aa8908a2d30c544b45165854e18628b1cbcd11dd0cf62eb86470ada0cf455d515d95760d4c474515b89e6137c57f515986ae0d3c46d4dfd957a0d4c4764ac191e20d4c5604b3196622f32127c287049d1f063518dfc852307ac3e04185830a0a423c9c0ed0f251da606687689a4316646904fe38d0a3f8a8abc6a9026538061458e009bbb0eac6ee4d3781aa34da3fbc4690fed000606680008ecb03443b2500386a6469a7d6c5f520053e4e1f28f929f473e8c7d64d2f8c0634ba0abc18702ad262e190898a9ae30a7c6b84d79832a35e23b1c4550ec51d7e149875ea0af113482b5041833641027b2c52d1ec9368e2928da2a2a7166469251418556082a003c0072281453e3518161004a1a848f080c31be6066400251438d4202f400d80bf1be6475c002507b86a2450a79cc5071e7141d683d907507b23a5a89ec5f90be217dc8a780b32279453e2f885f717ad4536130802302b9226e1c984ae8f4b15bc2eb452180ea01e403b878b0dce1e942eb889b0c8a148289ed13d012d450e03a80770f7544f600a8420a277118c5eb51338ade3372891c65d0689444e0838d94a2130bf42be50dd8a16462286dc5970b1542c61d5857aa15f0a7410450a5804600440fa41c5838a081a6abcd570bd1424e1758346845b08b48da5091837e08440fd508788d606842a7490d921a0d3c1a98918a0ff0ebc457507d86b2282283cc5230955050e0a18e1ca0e716ac2d085b519993e661ef8ff88ebb3e543ae474f9f2a3b943a78eea9f2b3e647ca4c4998e60ebc624506b837e0a540fd43a781ae0e9a833c1c703e5416627991a2a0af0e24213840aa0a30d2c1ba4621839a1882361c2950d85411e07e91aca0870374038504188c6153a81cc5f30ae6105c2e7502b916e23040ec88cea03f0b6c2fc82e2a03303840d881b905b60b8c80ac5271ac118560e2820a8c27184c0628614a007096c13e4e319c6204e47a85001808644ba722c0df1c8907f62c781fc9feb016c7fa83d907be3f3a7ffc529095d3ff61e98ee29ff7120c24847f58fea15727fccff907d60fc48724ff9a1820fdc86340698a5632c201dc03b00d13fde2948487095d3fc61448ff09feb016c02c8e411fe70f4c7234f9387ba3e4a7f8c28f1d191b46368847c9fc718142c84fdb8cd23f4632e84da9f5b3eb486183f9218d3eb61f783f121d13e8e1ec83e507c643527ccc3e307be0f9487c4d618bf21ac21a6c4a51e8905260a4834c91173b5c2158e1a90ff358443f83ab11153e567ca83f507ee43a27cad0e107f243927c9c3d71d853df633d911e9ed319fc35d4f658bf633a27b1c01b001a17dc1dc4f5f8bee17c420e4f599eb221727aec31d10353d6e2b5857a9eab04dc7214f3180be3cc41ef83eb1ed53cc602f80591c9738ac1e98e289127224c7aa85071c963cc402f805910ba11c423c885710d6213c2de85f70a52218c1e1833317fe3b7a7aace4b10ba) (q (ReplayFast.packedGroup 6 0x1934336881309c62cc427b8cc5090645945e644e386b2042427188e199ba2ec43fc48138c9a19b49108359129e25842418bcd0c061efc6ff877d0a7a251426884dd0926204c8ef45d584961754470921d06b224e2470c24b120a0d64084917309c632ac24184930efe1bdc3d28cca901b119430c44e389ba138c268921a8bab25ac1ac92208a7f2dbc88a8ba70a7e17544ae85a9101a20d63838de4901b137427184d11285175688a852506b204242ea84830ff21df45ed84928bab43bc26e84e309a231f229fccb512d2120c1ac81090ff21fcc3be878b0926146c26e853d09a2326a17cc13b222a0be42ea880d15ce238441a8af115e62bac1ab8bcd0c0619fc2b685a90f7e1bdc0fc873710121f342be8f690a7e1af431386290a822542406d11511de251c472880d11e223a48b184830ada16a4301867f0f7e1f0c37b81f90e6e1c2440487cd0afa1bc428d853f0d7a189c3148379030e254606a821f051647324a3d115128e25445e686030cfe1f0c37b870910121bc486b86bc92a32c0c8d784dd09c6134457a49479616120c5e687bf0f861df438486f10a3605a429e8493128e2bfa477cb0911de2c6c241856d0bae1efc3e1877d0e121bc428d81690a7a124c57e894789ba134217ccb2716322c9458388ed15de19fc2d4848305f248a434a87e50dba1e348c842f989ba138c2688afa827731d433a8955027619d44b38cbd06b225644a88957128e2f3433f856d09061efc17c874a92cf259c5e38cb309e634bc66251658f7e348e3be82ff092533168d78948996734bc4a74bc78cea0d64084922119ba1fe42798bb18c8a2ec24b3c967129a257a4b3c67506b20424910917309e62f1c655495596de19d44b38cc71976255466285a906b213ec55f496792ce32cc4a589691a462572659c67506b2042465984f31afa43be90f8ca8996736ec65a49679966259c66d91eb090613cc5da4c75a1de31d48b28b0d162a2c4c27d91aea2cb45948b484f3235e34bc58151af8ada16a42eb87bf0fce37928c8c6f102d2124a8b4cd2f161545965848b1b19ab33548f550ef964e2c645928b0716222bbc691c67f09e616a46914925a2d2249286bc35d20c3051c1a34f8789e22f1e5e391ea99eb0eb4084848319ea125a7a8c4790fe936ee88d91ea8117022c06180b3189d36e617383469acb1efc3be8749092e124c1ea85909a9b1f343134cf988f2189a667c53d1b71326634286050d7531d65738c5395e234bc574493386b2487209dd21d06b204ec499494d8cea15b48b985d706b21f0c91c894c989f1a8c33b86b10a4a06ca498cd4d18e9249e1ab8ac8811709ac33b86a3084a1ac4292843901161da46f98025002a04941c99165049610042cb892721ae475449882b1189e330465d8c6312aa33141d6860502123dd2627c67519f2333a498c401049645946f98393004a005409289270506075c6274927926219d44938c531979249e493891898a719d48b9921d166232ac665895f0a6a181c0848f88926347cc8e1867318a624c41ab85d4989f165c6f98025002a04948b2916121ae47546b28c4f015e493464c8b6e989f165c8ea8d652322313a6b2ccbb1aca318a627c6751be60e7c00d916522c2092c040840117f232648d78c4f2331326664c84f10a7236ea667cccf18ea32cc4b3923c9e930d5490e4f1986e60d1a6dcc3c321dd35363028c6e92cf259c0848c74811737cc1cf801b22c2020404582cf0592361c2e0818f17f2143434f493191ca34bc47748138cea204c181917281170a0c04587698b161a7c345850c8117075c6f9802506ee0054092839307420e7c00d91650cee1a8c8b0824b0802165c7a4820d047a08c41c2833f06d23534335812d0192493434b808b0ed224c433a8cbd06b224cc922895092632c3492291e08ed347a486b408b9ea2418433a808b243a0d6409dc9311a5e24e2045cdb909ea0d647c3813b051a0adc3b487290d9e117c945875301163c62830d1e109e22c847c34f51a1ae4af433a8f51126e313c8d58fed86b246627a8c4f519323e147bc84b91ea13d266f9801504ae07d2638c6030c0e31c2627c5350a72313a3b4cf851dd241847a4810b02121da209dcea702763ee27c3cf871fda04d4776524d873e00943459247825a136a590c6031641435e5928b1f160e2c44302853508f243f2135d23b04d61d7429290d6a47f0c444f348bb8cea45cc1ac88ba9a471a542418d22a4731c248f5c48310c14796241886109e645fc6f250d7818602cc0db4c5395922b445668acb159e14d41d6860721ad1d762328c530c711d3e3ae874e9a13120c68486f0a3032c1c5888b27090613cc4308d09a3021242629c2cd18a533f62b68cfd0af5314e35187c70b8618d248fc31519691c1e1d68ced0fc90b4e02783ba84d748ec923870704d60f4416682d318a637cc0128015024a0e4c1cf801b22c2342433a824b010210045fc891f06aa45cc188899a923f19d448f8675169215b48b985d706b21f0c48e891b0e12441a684d23f0622267a629c24b0802470c555824b18a64d2c31a4c538b2e49145534707a4761c1c13783d103692fe612a80c71bce06447e8834695f308f431e47079be6491c00d8283011e10e44a044e98cea45cc3838c5918da13a46294ac797f247aa0b8cb4d23ca34240b8924e91c748049268af911c6) (ReplayFast.packedGroup 6 0x203435187c708723cac79488f304ae313c012801518a5313e6f980c3189d314e03a8073010200a420980c706d21ae478f415982b202bc62941598802092c91d813b246e056462745bb8b76168c4f04c798102442c25484ab072604440144c758c0e333a632c6870a7a4a1244dc0810052047444d4c5d81860dca62dd1d5236506de0c781b718a7057405980251be5302e29c8c7a97a7004400a815d018637ca59cc52907662ce25e8c7bf0e6e37b25e7c4790ab92f264b387f09583030c096408b811614b40488ac117912f36048852d179325545e391ad02fe353c091828300260a6c1334bc78046009413380c51be5255606080c312a92f1618a831913552ef63038ca69767236c5654bb1862a236c6054b1b802a07d257fc0910a5a0b4491a82831be600940d18d4f235a05fa560c08b1286258255ec31516812ade18a8b4894530c545fe496192c20c6c352496194521a9433a86a30a5a092c2008961156e3d243e38bf4956f1a8c29684010f8e06b463c8c5d1a5e31924bec675195a476c60249619452092c351852d0f8e10044be89610bae15b45e68cd292fb1a8c29687c7080232b465b85ab12f928a6352831b145123ce00d88f2956b0b241414a298d4614b43e38ba892971234014494381161a94125894b126f24dc18d8ab10a5a1a8c3e386750802250c63691db17e9250e33a86a3080225844a187410a5a1f1c666496b890625aa49bc93704960c6c5144ab1926e1fc2514c52d0d461f1c33a8401195a45cc3f883551809252e04589370a5a1a8c3e386a5049610044a589d718ee1fc4514835517e128a633a8315237d275e49b80910a5a100424189d707a2104c7b28567074a137424883bb0ef201343c5817f028e1bc24ebc52d0d461f1c0488401134e236c3f891fa934f120c29686a30f8e1004663896b8a6a21843c6879d09ea15624a5c52d0d461f1c4b586a58d46092c20086a51296269c5148ab112c22bac57889d715e52ac62eb856d179a2c6a514cb0316162c244ebc5a912f9269e29687c692c3120c048852d08021efc3e1877d0e121bc40a3817f01fe258424b497d99fe25861d28f6492971a8c29684010f8e2c9c35a8747835a1d1a352c24b0d4a24dc54f852d0d461f1c200894b1eca18d42b383a50b2e13748e487e51bca491458e494b8a5a1a8c3e380910802252c4af88db0fe20c84565495f963a335458a494b8a5a1a8c3e3840116062c2c580856d09e6175c3df87e71bca166c582493788ca37cc1c98f648f77064c1a346a58d462c6457786a50f7524d60128015024523ce05f8df28d6b1ad457748dd86422b3246dc4830a5a47ac3c7877d14511eee351852d0f8e2c9c3f8874786422b4235ac52d23020e9467446a5812214b420084650f8e0f4419cc3ad2301022e045833906560cb61a8835911e50cae46e86a70e8e1d1435289670496100455a915d090615b42eb87c30dee1c2437887bb11b60cac19686b50c0634bc33f8dd322ea2b04489c5250f8d1eee200874704961d148ae856d0bae1f0c38486f10f7e1df424181690f7523763a391590e8a259c1258401156a45742b685d70f861c243788913029a1fc446e49138fe22ac23a3cab706a623923a2d1e31bf90ce6045824b0802258439883390e8a19d48b98b3118d6257c57f8bd28e8b19d4125840122e62cc465546b7862a247219cc08b12c2092c20087450e8e24dc241891305d219d44ae83390fe61e2c28d86b7223215ac4b14747849610043a349118a121f7e34584d08e8f1d1c33a8bbf19ea2f423ddc3ad092d1d1e0a687bb0e8e1c24378897c8e8b022c4b0824b1792252c62d810919520ba433a87f90fe61ccc94783050fbe07641ae835f13ae1d4460047318cea092c200873122e6269c4888bbd126a05343dd87450dee1e9463349118e621004125867522e6269c2418abd12220ba44ad856f0d0a480a55ec401049619d48b9810915fe120c1258401157a165c5e7856f0d0a181c6b287a4934f31644a48109134e0c6c65649a7978a0ba41258401157a165c2de89d3194e15bc34286070f4a1efc3998749060a25a610885928e63092c3988969177e24dc0a687bb0e8e1be495e816c92d31cc44b3824b134e2ec44b487f124292ec62008aff17ba1fc45d949a7890619d41258401157a165c2de89a7117e2574489896303b20eb4174856b0d0a47642bf49a7890604244d38aff829a1bc48c187ba934f269c5e84abd92ce18d24d3c5970b7a269c5ea81d90ad60eb42bf849715771bfc3d74731a32a092c5e4894b18b632a4084873112d70c6c65a473185d225ac398928f0fbe0d741af91a7180125ae18281d703b2275c16685bd0485259e23282a712a92586045833c92af446c378433d8496100455a86730fe61e2c4ab9173067a2aec581814d11d1255e55e8b0711da0534378495584ce009c6f9495195ce314c5774947890613cc8f58d230f1d23ae4758357159d249e49388e4928b167c6f849438d0a181c3d289430dee0d749024943890615bc34287a50f7e1f0c3a5870905ce418437842f98b6a1a52135c4830f7e1f0c3be87092321022e045826b04aa4584200880d05f124e61ac8355125123be2d48628902723c41ab8ad285f3092c09d85250d464454358866d0caa193417c853f0baa138c90e8359127624d45e6856d0b521efc39b910889c7)))) (q (q (ReplayFast.packedGroup 6 0x13cc33987f3157e1e2c2cb85b123d6275e31d82cd130d24de5668b03126e47ac29a87091367202c329c379234910c61d784910efe1ba437686f720fe10c43a081d70106092c14041698ca605a450e49af8f1647aa4abc80d12262f5a329c16501fa10840128bd7018a030c23287f1129a05a462d8015024a05741c984010ca6042491a82cd1e320cfc4ab8b5f075e3dd47b886b91ecd255e4f18c108ca719cc5838ae11632120c1d787f90fe61b143be878b0dda125c378816708610e36125895686330b5c920416982d2059418c80fd071a05ac32949ad828e0d22329c359021219cc20089ad027617fc1ac86730ca61fe2448c6390c6a0b5c2cb816f03b225ea0b5c0810a4a05ac6fa80c5018648d432a838322f645341a2438d9122059418c80fd02d20d6408486730d4610044d785250ace1374489838d1365194e39b8652936719cc6be8cac935f0d640848673080226bc09d860708022a047c38a76935f19cc20087f30dce20546538f87197126b653a8f8714fd238606c8092912305a41ac8891156d0c660b2808117ae108406280c308ca009c012815d063209844708639070645ea470c0c3018a05944a64319884200945eb8465018603140b4835902120594339916108021fc44a6824b23820c6491a82cd12ce493489988e109c232324b3d1c10f8748fc609431988020d640b28bd708ca1fc42108025018603144a6824b238248d41668319062a26ba135c68b0cd505ae6f9801507a206bc049416982ca10040b480fd04d61f0c0b5881514051f0e3398401071b1fe409d87370bfe194a135c16902ca03f4500416982ca2f5c2108465004a005409281690fe227ca0b4c16517ae02cc2108015012a0e4c01280c3018a19cc2008169158a10840128bd701860314200894d04960e320b5c9fd0f8609ac38484dd02d62586292856692af051c173834a92ab05741c1834882d727f48f589fe82d305a4125894c82d305943a091c10f86249c1ab87090de22b0c0b4816b075e3c024a6c15d1265250640a8b0523d62c3a49bc6730fe61b9c40a8b1692670dcc1a4460b84961d0229fc1090d4a22ba0edc53f0f5d02161d7867302761b148b9860b0dd21bb483f8431085e076c6a080cf010924ae2fc8a010ada485c50185d10f7e1cdc6e1491d8ade181c907490985ae0e12474d2d50c79238e345858485b7038416d88b3818206c2456c6731365228e2b685970afa254c3d386e71029228616b86388ca7194c6f7433d8ce613dc19e489d820a1262448c6730ff21cdc447c5af1bdd21e62188ddb0b0119b62b686e90dee37b433685d09087011c04d4841902a24aa41fc315124120ee32e858a8dc70e7c3714837902a2a42417c6c50dee2052406c0b31019205e2de858a8e1719cc1d7870a902b15bc30385d08e1715b43fc813b0e6e17fc329857a83bb1c2c0ee48118b2e37ba1c6d173071920360628465246a467c31a475d808e02523a2cb73157a2a7a398c1d703b209f416689b08d4b1ebc3d887130dfe1a941824705863226b20cbc19709a20dcc89146a58c92125a336c5ff0ca7165c31a45d58af6445c6f2453f8dfe1262274c60702750e861d0857689c70d54899443988e2377221ac35d07090e3658c9133162d0e0624089c686e30ebc79e433d8b5e2afa167c8df11d20ebc67e41b78a7246620acc31113bd03f6045825501fa10e413f828105860b340ac8373018606646f981c9163505661a2834905e22f4c0fa40fd8116095447986a3010210043e381b70ace37d416784dd0cda19541a58345028e0d7407e84650c7218d41588597067a24640ac871b157e2fd219ec33d06e20d541ac8921123a0eb468443718e36255c5fe891d075a471219ec1591026249c6f2832ba2fe1bc20acc38102b1065e0cb8199033a3f441a54197868a0d2432e819709b50b3e0c78193069106de04581b7069619546fa41b7811609540db42578a6a4a1212ac6a305a209f413f923508721e1c6f98655004a0d2c0b8c345033205720b7c56d24ed03f61c680fd055a18e20accabf15a504ee2b6883681fb0e3469e80c6811703f45e6808b12c203f2045c0fd0122022c03a80730276259c4aa8bc715fe0dc48d68f1f1e561ae4794413b81fa022c12586a5126e22744eb888e81fb03f4045816f0496100409d815906560cf209dc08b01fa05bc1258401179204ec484873082df01d40398745107e205c447887902de1c1483d41598cea05648b98b31115905661ac8351102104ee417883b22b2470207ec13b22c20954045840101fa056440686a32222194c0b84159827623cc292875d1282023c1e840fd8276458412b8255011610045e980fd02b220340b8c5250d461f1c12591110cda19342b384dd02e20b3c2ea84e312662052167c843108246bc41d41718a7e20fa0acc13b11e6149412a875d031e37e207ec39f01fa452c6f9413b82b204ec33b82cf22c2022c0b88df482b30b3c8b0808b02e21d740ac8df3011e4a320b8c07500e610e421a8f231e4e0f4c7904159859e0564045875d0d461f1c6f9839f11e64584039824b010210045fc88e302e219d4563835522e613a4450413b8496100409d42cf836e056612a86a3011601d4039824b080248ec406813b0f8e10e40ac8f271e56313c1678f1d0c4a228c4598841112225344564c4f811601cc03a923b04aa) (ReplayFast.packedGroup 6 0x5a435182cf12ae06b446942cf86b6040433b800b02d237d40b5852717ae23b423292350fe218d41668597059d0d6e00581010cee05a41c688d305f645842008bd7084202cc061880d246a00541c982d706b50e3600581010cee45842008df502d62f5c21080b3018648d400a8393059a0d6e8fb819706b60eb41c6853d0a6a4934643438da19e43141ef8ec686b732ec61f85351b6d0ce623890ce86572c645888ae108722c7a0cbcca9194630cc21c8cae820305a4005810117520c6c0cb42cf98b6257449688bf075e46c20cbc74711d904060058101080229e4167832b032e331a195ca830cfe1cc2167c3391631065e2ea8a948203002c167819705a20402167cbd708ca1fc416741018802002c0b481010d6a02441958bb1134d0b3e20082cf065647ec167867323d61c242ea86c706aa3062195c91f18010b3e5838ad1164e194c5884101924a23b2045c3af1159002e00581690d46100408082cf12ae022c0d68bd7084203140618465246a009c012863505ae09840ae859720560d2c32e918909ba0cac2b6857d0f4e1b9c420866d0906232a195c94902ea256a167c677059e0bec20088cf065618d44749360865715b42cb85bd2056228c2be87a7135e232a17dc6a3223d0b3e2008bd7084203142328027072618d4130859702a215b40ac83af0af61e9c3d786e70dfa2054217847115010566526817514a105460a88159040b2a140bac4830ce615bc3038685102a0e343df88050e9624dc35e4101801619dc0b48673080237d40b58bd7084203140618465004a1fc431a81010b2e149c167894d0496491449084e312b505ae29680fc820310045eb842108ca0e4c3f886350b2e04040b5856d02ea1c2c1d783550af61e9c3d786e70dfa20542178471181105d6339820505f647ac61c817517c90bee921878e840b2f8c618817586aa13a20b5c67302a205640b58cb9105e301a0b5c4830ce647ac29a8791223a1bdc1aa8815181d056664f881f194d05466178c37187a14d4342838d100a2292080c0e502021e9c6f741018f161b9c4a040e5961a2b745818b170a6a11c430390fc811706b40b5400b82b205a404580e5001614942b384dd063629f424188d7035a2a2c52383ad06aa22b2005c40117ae108406280c308ca48d40138025070e09841588635001604040d688d6820319cc35188d70a4e1ac432a834506ba1c6c523400b8b2e040400581ad12a9002e193800b09ba159c293894c820308140d688ca81cb022c0ac816908020394292856709ba05d42328a0902a204020bac8f3010237cc1e8801501b21f040ba80930caa0d2c918834682a319fc35186350b2e37943f286b10f1a07e41c686550de2051c1a5824b0e822a12080c8e5035a0c8456440e5811605640b4840117ae10840598465004a005431a80970b2e27f450488c10a4e159c09184dd02fe37940a3832a811705640b480e501160402085c56d03b215f2080c40117ae108406280c308ca48d40128387059a18d42cb87f1064e0404085848302a20d546098bed125219b42938bda82a319cc36387a512cd042e4af8cac820319cc193835b001613742b38527129a092c080835511762482080d173107d002e241867f0ce60c5455f8de51a461f943f1878f0dba148428d86f109261504085810105f6054497e920d0ae215b443e800a86b710c426e85670a4e1ada072c15902d2022c2008bd7084203140618465004a1fc431a8597059e149c2b384dd01ca2c745858ae5090619b2072c6731286039455f42cf929a092c16740e589060c9c6f287e50dba1e34249851b0de203942a081510e020c841ad4943960623942b6852717b6275a045c08b01fa3d94048839305a60a023d2c24b0e121bc40a38932871b15bc24186730f1a07e497e86f1071a1e92417c355105d229630386850d75207e30383a908e2434a3e1c483115905660ac87c3144210044528a15103e285a46dc3af19d9229653a85d5171d1f0e55784010f8627f44ff881f890615b433f867323d614d43c787910e121d2c37b880b05ce1d0469891a48f8719fc2008b03161a1cc68f5853523ca1c242cb880b0e0b339431a466d875e19b43bf84908bab19cc2ea46538ce647ac29a87091016194c363431186e645ea0acc15905a248d45eb819781fa022c40f415982d2065c39887050622256460688a51286207c16681588623100407e808b0122207c14082cd03ae1f0c18891eb23ba1e3a188cc050622276a382c8db01fa022c40f82cd062a1c1249bc35d05ce0d1246dc40101fa022c048881f11b60b345e24731864e10045eb8465126e1cc46068cbf010a30ea398c673128e257c8f5878f0f221c2439b86f70d8e1d041aa824b17da1cc483f495f986a021460249478ce6304c6568c4306aa362249bc327126e251c24191ef062a26cc5f24947985a2fec64f808586aa021249bc67309e610c42eac9471b7510c6514856d062a2f8c1d785d50b2e16c431d82cd1355065e200819708622c2c4b58b148863100407e808b0122207c166843111b626245d9443195920c7c4c34197a2c210045eb8421018a11941cf8937163a2b945858b150906257c218824b09ba065c8ad4937926e2c3456d8b01090626ce27d8430926f13cc49b856d13c6275c24191eb0a6a10c438489b31585275e56c83af0baa165c2d889d693c7)) (q (ReplayFast.packedGroup 6 0x180c7b446f1880a34ba35bc4ff0fe9175e2b786071a6635ca2c4c64306ba174c28e824b135915c629c8bf68a83121c28384a88a4318142cf86268a3f11a414c44e38fe61e2c36286f70a6a147c43081470c8a190c2eb9285049615c219cc5390ab10cae1e18fe2832f1fcc34286050a7234a20bac48709c5039625d873d0f1d002e040800b0cf223cc072852309d205645eb8421018a030c0138025002a0e7c1c9889b0de212bc0b9831081cb03940ba852108020caa0bac52108420e7c5eb846522c2039400586a3080219d40ba85f9059e0c6c5c98ba909c61f1c2958c5b032e0ce488d910686b7433c87183d91dc505d629080e5080205d219ccc2b191e10e464a431986aa290a0b4c5f70f8d05662fc8df481cb002c0ac80e50277148c285856681cb0564005916109d22f5c21080b308ca009c00a839f0726138c19c86af0a5618d404a85bd03ea119420080e502d21194200813b06b60b3c140824b23820d541ac89230632246a1adc4650ce21004406874706b6224209dc54102760d64140824b2381039607287330e36054433a8ca7187a256c64683590b110ce6005815909d22f5c210839f0726119433c8df50bf2458427184010e161d020b4c6b702d214d40a8833915bd1c2e385874714ee14d4528833987560ce23a3c15100db14d4036470b8e162a023a0c7330e3605445424733990632e463a8c9e8e630544501471b8a6a302a385c31914d11ade587831915ed04ee338854106b204ec3038a808a8324fc18c895289c7141c3ef4159801619e4351808111e6056429184e917ae108406280c3004e009400a839f07261bc435b889a82b3056420084e316162c5429a81511645138e00584e30a8217e433c86538a5637d22a0c52117ae119427182cf0cea108401280c3018a0564200894d049624e48e0897d188632fc32985350a811af639986470609138e290815900161af4210839f072614ac2578bd7018a0204200870b06ba138c548470b82e645ea35ec1590e16100435e470b86b2235a35ec6750d8a1bdc41b420586aa291a0b5c0db012505662908421073e0c6c005867908020564102852b1bea05ac553420597ae03142108465059e00940618081080205748bd835d09c6280a0acc52108420e4c1cf8bd70186031400586790d46020435e831b0a42108400a802711e6002c200871b02b214ac63c84dd040a1c2a0acc56d084200945eb80c3018a19bc2008653124e23ac0ac81510a6a2b2a38dc31b11b91c2e1908ace8e030d2c1a382a504c11bc629181ad11351af629182550d6f12bc0b986b10bf20c4235ac4710aad19b688b86948ca725341258cdc8bab051c2b8c35d0691095606182548a83191488e4521801613a633c85f70a5237d21c6c3f307da0f8486043198d0e15b43038815078616743df87490b2105ae2fc892b14060e940b5820484ab02cc0d8416b89ba12a20acc37909c503f686b91a48017002c5b7816b04aa056400580fd071a17dc18c840109d218d42cb810a871b03f40b582550bee056433b82fb00162464200838d0bfe19d409d8b6a871b17dc20085210c6905ae12a85f702b219dc0b58df481fb002c0ac82550bee19dc17d80fd13f509560ac800b08020e3412a8bd708ca0b3c20085410c760b5c085857118ce16cc4e445718b3a29722a0cbd708ca0b3c20085218b2e16f4085ca5f102a1efc39b810a89c7181c40a87bd1ae509565758aed0b3a09521c6cbd702b21084012800b1422119406180c50cee10042fc8df50c6a165c12a8675071a149c48c894d049645cc66e856f18cd09565758ad515da20541d58bd082b3056412a84e289d311946f980250c3a03041b382a7068a0d2432a82fb02b9095612a800b1421042e52e810b12e509562fb84e924760952274c5f71561138e0ac800b17ae11941678a10871b2db45b38b690a6a0542167c5f90fe105660058159059e0c6c5fa42cf859e002c0ac8355071a19d4200813b0863181c639438d862a0562167c00b24320566005815915d5081640a859b0ee50566005815915e648042008aed0c0e20542cd813b0f7e24643f3852717b637c20acc00b15d22b9c29a840115da054640a87bd114904061d680859bde36bc3d7400ba2c2002c2fc85f70842009400a839f072605441678911024602140ac8101075a29e453681070a7a3dc2080cca9187e323c66483a9020105665838b19163e2bec1d681018a7a0f0c86240858802002c35785f9227a17dc5eb80c5018610840128015004e054423281010ace13741308673010205641028085075e06b40ae917b070618ec2cb8ded0f4e1ba437386c5102a0d6e1ac88d0840b081453a41018bee2f5c21085f9018a009c13084010bf20402167c00b0bf228741ad800b0d5e17e489e85f702a22f5c2b384dd018a10840138261002a0e7c01280c322c210041c682cf010b0c9c4a68165024605fc0a38673010a1bc46848709075e1b1c1aa8a36810b0214526438d86b6002c2fc831b15150d6e200800b0bf217dc5eb8421018a009c1308100859f06b40ae812d0696197426d850e82a3002c2fc85f7080205440baca8714a62a0c21c8a8c82a3002c2fb842117ae11942fc80c5004e09841c9840102a20564167817514350b3e539843914ed02160428a3a82d32b645808439160904064fe81751405002e1ad81010016) (q (ReplayFast.packedGroup 6 0x152450a855b022e28744f9865300161ee40ec8a130a6a1a1c17f896c8f73284c29a868705fe02948168405141d194e33b85fd0ca61ee217fc2d70b7a0e1434f835d09ba072668e86be822f287450a855b0a922394351852d02d21ee44058613143e14d4301903505fe3e2408b81f702e607223dcc7b911cb0bf44f947b98a6a202c50f86030c2640d417f8f891a9e012c3dc480b8a6a188459086bb100a202c3d4870f1b36165c8c5869e9043180c2d686bb0e6349fc6cd46c1a5622df231fc52d02d1156e1758151925205cc185406d80da1b0439888e5104223b42ad89ab173614d4202880d02a219d458b455b91ca23b43118925123619cc31f8c69080a21843c684710f3a156a492cc1d09fe14d46e048ed985e23b45818675123523b6311892518b120866088be717fa203433a882091cb29dc53a8a01149e2a1c31188e514b920865668623134e2fba398c6c114ea01b45278821150d1b0603686710d8223b43988989135a203450e49ad862627e24c4cabd12b51cc603686c111da297c33885350e621b4c3ce898908e2291a4c4cbe9117e26245ef473180da1b044768731135a0c62398ca370a6a1cc45684a5f8ce22a2452f8abd101a2df433887f30f16441c0de856b17412af629a8355140a1cc6202873094bf2a24338895b16be15b42718b55037b1fcc3c586d3100a1a1c95892cd14be06f2544c535146e290c20281511481297e1ae81471b7123b6360867100da28ec5ab89fd06aa246a45fc68b0ce214ac28385410b0a0e942cb8a508d8301b450a88bf0c4614d4476853505d61b044908a608d8314d420281510d82297a476c4ff0ab21e7452486dd145122fe5078a1d104314d4202815114d613ac68591068bab4b342ea92b08fbf139c2ab47bb8d0e2af2360c4f50c1501b6351852d02d21b0454486c100da280433a8a770d6d01b6360852d00da188c53a8a5d05d614d43dd46c18a5a1a8c0b486c114f61f7c52285350ce21a8c2968169140e0d5427f91988fbf14b4351816900da1b0453d853505d6188c3dd8a628d8319c445f86c1140a0c6435b46c191da14d444988bf141a01b4301858906aa20844eb87de86f71f34402862906f61b022c4c6710da61fcc402878b0dce16223efc6030a5a0d543ef89fa8b1314d42b686030d82162435d48ed917e283418989fc917f14b403682eb0c4623b429a8ac70f7713d42ac879d0dba1e346cc88bf01fe051c3dd4ac785d62b2453048ed94b22b1c53c47df8a0e1504658811707621f7c4764acb89ea276a564c60311db23b42d58cf8958f180c4eb4ac18c062e6a179cb750d0e1aec3018b8880db0bcc0a386a30a5a05a40368ac114de29ec96684eb1a152b060368ac114261a1c966870910161aec3018a1c958301b45338ac114f12b1629a853918fd2b0634384eb0c062af668e86ba956f1a1c5bc481f8ce22942310c687154115c60588311818206e2179c81f156e0bcc29681310a921a8c0b48311062615c45228b4d0c06184c880813d1fdd0c4640f8ab70cd20bac29687e705e21a8c0b4850d167207dc18880c1015e0b8489787bd0693082c1204311862202c48978ac10692188414d8abc95830aa414f8abc8ae314d42b8481f956e0bac3f386a30a5a05a440f8311016206e240fca050a9203040618619140e11e440f4abd84821ef255bc919068d2ac690585d28f7b0c4c3de45d38ada174a53bc355147d29a6303926094a3451c6f64a4789fe155a514c3ad1ff51ade23c86b693c721a431547c3875a1f0a4edc4791d99275e23c85ab1bc635324e4c3ad0b56120c04249b3960e2b844908aee935f167469249ad946e11c42028ddd148126264c488e5146d26ae1898adc934f2f9c4728c1093132b4427a83ad06321f0a4c3cced0ec20ffa4bec7af0df60ffa4b5c4710ab9259e2d989728c1710141d78ffb1a121dfc0a386f70c160d2a4afc483020313c4080495b86aa27e24abc6a30e020d2c011895692b31dc414c4957804e123c0e9416f8ce205ba4aacabb0b0512461d7907f0f5e1bfc248848114cd254e26a84d708ce153a491c0130046248a4a8c3a9219a43242148f40929b02cc2a8494996122394571431f863e26424a3c0f90261250e48f85568e0b2014382494189ea466249fc53509060bac27989270f1e201c45f91a5028e0d7484949278efa249a49bc401074a10fa493c927092524ae56a8ae715de10144a8492985d61d5428a492781fe0c2a492c67312351bb627886ec9247048c46e4921875211c4278918f1ff51c1634385390e09247e38787d480932374024817e923711c435b4919832624461a58d07068d23ce37287ca91db1f343e581f9221a1aec36086411a6523ae1d4916c91d3041c6cc4733838e1cca376c483075211c43768ffb080a1b7441f8bca91cb120c20284f10ddb0ea42388491085e1bb43bf48dd82fe036404b48bf89063602102c205141122ee8b084d091470bc41a2489b89e22e5a448c4fd09ee2ba243ec4f716d121063ef8344907f14d4583483785d620be08c830a903f180c87e88158a7214d457a480d880a138a3ddc7bb0e8d1fc603e807f06911f9e05580b503711f7e17882f300511f0603e807b02fd1ef618b898e8f4b1a0c5a1477386261dca3c8d16117ae2b0426d477386362d423a3c17f01b206e23a0c313168d1cce14d82608e17) (ReplayFast.packedGroup 6 0x142c2e544bd8cba46221bdc39107990c562b685d08607091c3b68242840b20dc042408b8b3a3362042c00b035a022c1758085141a0c544f9408b811602141bd8205060619ec25e832117d20ebc6008ffb0dfe1fb4622437b810a175451c832101090c0e181831515550c0e9088ad08117021404583030c42291218cc67f1b090c0e042808b06060dec2d4922306fa0542181c5a90ce2175c51c8483063216a433889f70cfe2afc6f284e306061b5a310c315140d0dee18a8a0486332b4418c8abe811702141bd808a8c1716248af45d79802300c30185a9221e37941ae87e50f720d121bdc32106f6305c6018483124e1efc40385d718291246246872507450dee2d488348117022c102c32117e105463018d5d1bc9022e3388a63147216a455f837924450216042808b0d820bac102849116e5022e0058db5001606b40a8800b0a4e1a8c3e385fd011619742c585bd0f79022e00581ad05d628140a882eb05ce19c42b68a110116120c31083ad0c9505d60338e7082a3002c0d6815105d62dbc5c4848302e9054600581ad0caa12f41758151142a182c1bd83550f85182e241882f140d054617581508a3b18049074151953e0c4c5a04085810a054454a878b0a3a02140a88a7d0c162952406c5fd0d611e2e042815114c9147604281510d822a54532851d0bee1a8c7be8a7d040a1f0a28eca6514fa272454b44918f862e321bdca3b139229120bac3ad140a0c6445641519b6a002a042c085001606b41bd8151028e29e45b783ad1ff61de43c5817514d90dee1bd808b09222d943058be112b61f0a248c151028e1242045ca6716ce12045a289fd16ae0d54045437b82a2051c1bd849116ca182c52544918a7a121428e8a1086f72d9c5268cfb0921054600585270eaa1c048af8922810b002c04281ad152a0dec35185f71efa29c41028a7d0ce205421bdcb8d152e180c5388687102102163608a15010a19c4351800b0a4e05a45308a93148629b454685ab075a14f40a8860519da0dea042c6a30016149c0b48a15107e021433e8a6f14d22042042ca15101a120c1d690db010920fe4e4880c905f0eb42d58084901b1a8c005852702d2298c406867d0c06295c408c53d0fe61aec0a388050f720d2a406c67712ae051c3018a570fe71a1c29e84851ab21aea360c1ad0015042e240810a8a3b14743c7877d1451150629584aa8017002c5c7800b0d821504175871a8d831b042a0800b0e351b0641786c08fbf071c8c946c18a82002c360871b86362a9a360c00b0a822dac49f8b848017285c36085410a02150400582eb0e121c6a3c8d13b0f211c2629a8aa282a314f4384400b8fbe05440058b968e1312143638c650e120d74830851c8fbf0c6c0a88aa5105e05445c987df02a22a923efc7df0a8205448af81d7101a366c3d3910d0dce175c3f9480d8b361fce27d8c608fbf150433f915f03ae16bc27147cb809e0ee439ec02703e51926324851c82a31504280815081fb120c3f287e30f1a443407e851c82a3054439e85408f73092c0fc85d28e7b14d438dd16f18891bb61908a9a82a30544360c31b0a8105460a88aa28ca70a2c06a91cc8bab16bc6f287e50f52223a2e5c773155d16260f181eb005115060058a2089c71a5488b8d9a897b17dc17d42ff8e7a12f2179c321168106f66d987ca82eb121429e851c822f36b424b41118a0e1612085c5ab075a13e404241019232424a005c00b142d01b60408d82801701b4005855b0202074455386750ff21df45c288e916d501b6005810100da042c33887f90efa2e2447481d116dd042e33886a3117e1fe43be8a150b1220344748a490a5a05a45b8406d8ce2002c2ad810100da20fc4a081d115dd01b6338800b0ab6040435188bf0d8a1ba40368589101a3d0c2cb8a51075a2bc431f8ad480db1a2c57388110b15002e080806d0016156c5538675021632a40888c8e82170404005855b154e19d455b871b170a1a8c27186d3101a201435d86030b9606f4614863f1921002e080806d0216152450e86710d4615b40058589101a138c0de8b7f0c7e2d52005cb750ce21b1437486d3100a1e7417b86a30d0e14e41798b8b0c7e002c17f8b57014a045c457902d084e1f7a08bc1d912e9044636988050d820d743f9878b259a17540a3807f255645ea085c1010d46156c40a810b0c7e2aac33886d3100a04444528b04822319c42b6880d09c606f456b410b8c4219c436987f3100a1e2c35d8aab0ce215b43018b0915fa12140de88608203286408b868b0202194c2a08111102e285429a810b14c22484529410b8216041c0ba8d990efe1ba483f8d9b0b6625c2085ca4912ce101408545418d1619dc2fe8df50a5615042c54653822e1a2c351852d02d2162c0e885418b2e150429a865314c22b2c549465392be28422a0ca7914f6296453489d682eb07644b64101822e156c345865311ca1ee40888817136604044fd41118d1614ac24385070a8212ac02683b902220e440ba87e109ad04064fe84830dda04042d989848f73156c32988e50cee17f46fa852b125626cc4a48b210f71239629a89fc90171bec3d74653822e156c351852d02d2194c4058b2519e6074426e89db15dd202e2ad86a30a5a05a4345858b03a22c842cb87b914f6257c57847b993ae2a7a329c535107e29ec30181d113ae2b9a08bca1900da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x303e1c983ba844b0894808822b1cc5089611182251d1130361a5819906892ed633385e320a1146e2418bb50a35056e07d815a98171a7c2f886a118163d0c2a44c0b8abe1f1a604c3df07a63b22603c3ad154d30161f490e098073b8c1f290e290eb0b5c124483d823214ac3e0401f907a007c49946f988ee15720b6c6c70df205b241ec07b00fe20f200fc00f003e21d40fa422f81aa08ba5f4c0b7016a0dd45f44c0180f601fc3c04bfd8bf6447a5fdcdd7104924ce03d807f1b1d01f605b80b500fe01f44994bf98b2e0f947fc487b815621ea5fbcd451c752fd605c80b7010201fc6d34bef9cf217347454bed890e141426b4be98ea220925f3c07f00fa33ba5f2c5f90f8d2f863368dec911f16bc4474bdf84b63eb414080db01292f760f3827c960f16ac5834bdba3b215ea0b3c167010d24ee2b58d8c91e324ec08388f0851b035414647318e62345212ec25b04ba07ca5ecc52916212f4e165828297a30ac42e9469b8cf21a6a5e6c2a91c052f2e3389146979339bc1f190268f93004c3e44bc785da457a527c3eb2119278e4f185828a3b168428e405380a2014a02bc6a904fa293a029c05300ae390a5e2c5351ed12ece357827e81af00f406b4bb193920e4c002488f911e13dc3364b899b3e148c2828b7d809a12a24f5cf3d090245f24f2c52b095d16e62f78ce703ed16c615382668b4b16f434f419f833e154a000c1670001167e2dc85a50b6227942cf89e08b6f28640ec89f28b63166c2d489ea8b4b16942d885b7199516e62dc89e70b5627c22dcc5b90b66334a5bac6791a312d5e011811c96a300841dc4b3d83a6097a15bc287056d2ce61cb83b89663074c2f74b2f87be3d32590c01116412c9e0cf858c964b01dc03a8f1a851b0a348e58abc845f07041174b21804a0ee2151c5f5105d07360e682a324491d1e0c88746963f4a8c1204b1d8bf209f20cec19d0b192c663f0922f0ff92c5e02781f6907720ec8af4b158cd2197426a4b118d4217cc3e34b0d8c0a349457587a916130d743e68dd8960f11cc1d588698c4e21a42bd4b05a0d61c5638a832496070b5c2de890904922bfe0c980dd03652bf65658d1495f717fc8874af58c1e17a2329c451031a194a578c6f510112b2e1ae8aca95df1b542bd8fe307a6189a576c2c91f592bae8fe927f22a52ba620182428def035422891cc8ba715b437486f70ba615f2573d28f067522ee89f88ba95c3013c50e4ad188ae114422f90f2839f073c10348998d9a1cba43ac2cd03ed20e62fb8874896f2b4425b88930a2112de568889310722b4405f80bb0aa2217402d84b709d604e47f4483990720c6c44c4adf8bd2092c9164add8802173a56cc14d25992b5e24084ba95ab0f648684ad195a22172569c85d11262b4629c8856905b0c6c41640fd8a6a03f2359c2e90d65174e2e981d7049609f2567c5f905a218da566c09505052b2e1588384935317d44d4493997ae17dc1e848139272204a564c6851a412b1e3569156957b0a3469b4a8d8d162a32204c53108110d960488364888703b4098444188861abc220428b851620a43678e0083ff163c6ba925103fd2ade33886d2952b04144e34a93809a45ac08f4a8d8a121612544c1e722bd2a1e177830a94fb075c2c14a7b86422d3253cc3530da529de0f3851494eb120c0828493230e400a400c8011bc9111e03d8081088d26167d18ec5130a3baa3b9c9ab09a91bb687f90e707ca3ba206bc0d7012d172e2e587730dd929c6241849694df063c8d64a6d898e1dc2534c48d0745299e8188eeb0426418a4c1c28105060b0c133464b9306192a4c5c5392339260e4c5898294c30c8c4c74a5f82e60402526c611149a18e20f7c04b03dd29666bb820294af4544529c54f09b5294603e807f069528760408a1c949f080c6bb8004949b0a6c15085e894970a6c12f4a47838e099251dc317155d28a6718813f026e392250ec393005128169ac82ad24f52806062825e93ef0b44141440988ae10224edc2a504cd27269098004936712bc4d8c669061521f627e887c9223244435f49ad855248924c1c31b0646260a4d5c46722a1269e5a28535168d2626752908b07b2423a4c2c3d71da122fe45f8b5092eb0e444a04967a5f2263a4add0ed1e8e43ea4abc5ed0c22097a4a4c10f0051250617682ef005124fe05880b30c39226e281889a9257393425c8ed492530aac912492797ba181c5ec492588e20ffa491c4850a7a466a490c9970a6a266248dc0911b5524661af8b2e9137226c5b949118d0a2e92476c473220523a6346866a8c97192c4c58317136123965a8831d134522fe1af8b3c907f20d4114cd67045608a410e8e7a906b1ef44c0482f8a4e1f1a413c0f101e619aa1b2c52d06c9204629a89208fc30d9c4134085801606b404247c389f21f0a3dfc4f90f7d1ee689c83d1082644fa042c7b90a0602123dcc7b90b96021426e800b0fc248ac293865b0cba175425547e1810a13e450847c389da31523dfc4ed18ad1ee600582eb0baa0c2a360c7b30ff9021600581ad010913467e78f531c81081626b87e109a102163608085040a1bb23c5c56d1bd11b5e18d86ec8d830c6c04245d78a4e1ac22eac1a502e62442042c2050b96175425e800b010a17542eb81731a0241e2325c98b15a5188605880af06e5175e00581a512211756102800b010a) (ReplayFast.packedGroup 6 0x308e301860519ad2ef62b58c9915e23f8a59cc5ed0b9e0a9c30d41bd837a189a194c60506512c9e27f84f909da314253ec5290951135e07081b881db135c0768204946b0ba41a88304945309044bac2a9041512f625e915e9297142c34f471f8be60bea326c4230e3d0896112864c8e870eb41d58c228c5f18bc35844c5898a2c9a324c4e70a66467219dd1a5100a1d0c3c686490675231e463834f1189246e1a98a34881f118c207491980be25d23fdcec308523b020eacdbd1f9900de3fd81d5137500b60168035006e39a2459c0130046047a434c0b1116507561d481d4905301343f747fb875a07523eec0d901311f5e6f984408ebf03cc4a547198bea1f1a215c42b1dad1c4607792368e07036402280948dc30bbc09846cb8ee20f32361c91916851ae62f885f505c1089610e82248cdb41cc04585af0b46332a045d0730116334a326c2250436084473a460d8c9a195c895408ba0e6022a0fec1fd0b5e19b22f0c02704be099415390388aa3008c00881f28a6f11dc31341698a5205a2267c5f7222113365de8ca888c31a8468244578bf20b4431e44558c221fea1d9c3b31ffd10462fd8282881f0e4c6f9440b804a005408e43c5878a3d3c09f8e46878b04dc09c8e2e871f2b14652438ba2aa15421c4cee91dda1ae475b4335985a0fac768428780e60a1c94043298b3215ac43442538be22ce42e74219874a29f20fec5af0b0507ee0d08550838717d412d85ec833f17cc2fd800a82fb17ec48d40f1a2be0c3c078804502fa0254294811e828728a409e81450285054e15692088007114406784290a2e054c381920d00d61b842058003010d055e28b838e829f184c30d84650bd903e625c8f7e81ef1dc48a8400983f638140048f0307be3c1a004cf0703f638141fa8f091872002461d87dc81eb18c415082e281c7017c063802122a1034e28585be81a317942d84009988a30e462d80e3004a344468780f501ee03e477a807501a6053c0048f0f05420ab415382ab1dfa3bfc77d8ef901a20cd402a819f1e06133478584cf1e0a055c22b91ec833f034c0048f0f05423bf41558ef9042e0a9c77d843701a6002478782ab1df2015407a8ef5055a3bfc1538efb066a070c1508efd01a2053c062807518b600943888cdf24e6496c12984550b920e22004c19f0e22034c0048efd053a3be414d8efb06521d7c781419f81ea3bd406980091dfa0a7c77f829b1df60cd414e8ef90386031462d802524e6094c2e485cd0711002600483291e05002607a8ef501a6002477c82a91dfe053c03a81fb1c0a014422e822706fa0a34783400981a602c40088009041a086438c400981a2067c785845f029e015407a8ef500ea316c92d92571052473c61d83291e06163c0fe8009078a12cc2c6432981a60314194419f98e60154068814f01a603d477a807518b6009441491cf033e3bfc0a780f51dea01d406980c5004a1f5c781858f0d85067e06282a51df6070c0fe87d71e05053e06980c501ea3bd401281871e1607ec70287d71e060f8c78484c5033d034e069814f06523c0a0a7c01d002e30ec069814f018d0e266f98f04829f30c46aa40d398c23be4069814f1df6112c02a80f51dea01d462d838b1e06119c23084691e163c1478781870a2e1734377806b07110e2e78380110715053e07a8ef5029e061c78584670a6d053e008814f08c23c0c783838b8166103a0a7c0f51dea01d462d844b18c23be402a814f241a1bbc03585e10166038c00880231e0a0e2c133832702ae3c2c2338f031e0e103e1ef8c5687173c14787844b00ea316c02a86ef00d620a436585c90712145c78584671e063c1c2c7838b0c1a11cc2064389889600940088411081e0e2421283b91e01178622580e3004611a423584651e063c2c782851702ae0e2c62a44cf8a3e178426744cd899a147a069c0d31e0d31ce2298f0698ab10441938c5498b7008c142820b18b53186011820a98b73be414a8eff05123bf400e8c5b002e35c262dcef9052e3c3c23485368bc311942f08df281a7034c6224c59838e09a41304c5383a6099a61dc1fb187503460688c4583f6381261dce05032230e255ec6cf05791c668fb8e048a8703842a14625855611a430b41fb880e3c040fd86251e1907ee29b80dd03f63be411b8c53002a47da0fdc0dd03f63c3c44f824d802a44ba0fdc0dd22523bdc821820d03f63bfc8358cdf0e5608fc77e837d157a3c1a0fdc24d03f518961f48f0683f707ec29bcc451e0507ee02c80dd1bce3bec8948ef7208608fc77e828f037e08340c981fb0e2249cc69d85c918b230ec787424d8a6e3be411b824c8a6f1184233844b00b203740c98c591e1e14dc7228efc8a6f0a5c06e91291dee06fc02a8f0500f23c2c783821701aa18942038f011abe07ec388871919be34b4366925b20ae14dc89a4c59855a227c2348021018d315e8978e0498ab17241334c53849a4542627c7891a8531260c99018988b3c1c618cc3107be381261dc5cd22c23c1261cc1391de530c61e984071e0130be6f084da985b30b476283df219930b61e983d91dc130a6025811e95872b0c18d8b6295872b0c1908ae497bb17e41668bdc983b2d241af8b3498332d2c1af8b368983131c260866a982f082430a8248899f133c3354c158a5a10fa494c4691252009c14c4c1398923332608c01522a1)) (q (ReplayFast.packedGroup 6 0x217a407c1231a76203a35fc3d9209915be56980188a3b147426e88890031147626e88490032005c006869f231219740d688230616047c291851d1a46170228ec8491046006426e8017035a00348c4865d0616047c291869f0cb6345c1d2867d0b2e33cc0eb801b0b4a08ec1dc8385162204ec1ae85310d7e201440387a90e92341445488ab114e22542b7851c9047212426e81ad1059206e0d685108033206c42480190592208a40dcd21103520b602d8059002e003408e81429057016c02c8142903317cc2928bfe803334846a08019103221c46cf8523103620b4281914300ba01645ff82470482165c0eb884e9033348440d8819109200640d6800d002e04745ed882a90bf017c02d80591fea134468e8fd69033140c6a080190a4621248a1805d00b2005c006881903ae22140d68567023a14145ff82470b2e213e604885f03fa138c1d588670be6213a442c0191a82148c424914300be017402c8017001a06b4123811d17fe158c19a8f630b7d206602e8059048100666a08d2100ba01646a78885116a121c6aa88190482450c05d80ad0036003400c81b313ca2c5c62b83b890330c6c40c4d559aba006c0068d550771357605d80ad1ab3214c0d94d55a286016c02c8529078a34a47ac48b59a9e016c02c8511028522166a78d4110ba450c02d8059078a11e423888b5107222126a7c8711a8220b405d80ad1a9b04640d94d439092005c0068d4c9a83350c4248017001a35046a6c1ad023d350e6a1805b00b2351628981429a87017c02c8d431e8a0cd26a1c849035a350c407c80f1e8a34f26a1c05f00b60c2c334865d185e143a6a0c05f00b23d1428983349a7b017c02c8f311eee3db41ec8e2e9a7706b442449d58232275433484aa9a47450c00680191a4633e40f94d378446086c8074d3380be016c7ed4d3188c2002a694c5f717fd348e006801903e93486191887097b7212402e805905922f6a68ec3eb1c85316e1d6856b18b5344633490789a1f04644f244b1823212c2208c09108212f6e0f3824090a704644d889e49093214c5ed8848870319cc1c04d0b89da0f0c7688cff82723f625edc32110e121ae2b584810d120eb45ed48638ad60f0c2bd8d1f1fc5214e67f8849017e02f402f8f5d0b7a186c4358d0b10c636d4302885709da0f0c429850b21d5342e05d80ad0371214e42f805f00b6016400d800d0776214c1d68ebf02723f2a684c50b1e7212da683c85f1a0b37b44334cff90be162c345886300be016c02c859d10ae0f0c7ee81391da933f610b8e6699f317e45ff4cf78a46159a67ac6010c4d33be2b585990af5281e46a8359140d3026341885693db27b42d385b3199927b64f3859d13d92b566048ee515aa4392676c04f021933a661190be99cb40ec10d8e9a99bf173c2f682a716793376152890e99b703141ba4cd98b2e115c2cf4c099f32302476a42138ad616cc1094cd591e618a2258c52b0961174630085d10c4d2bde85f90b30b9a41b240ac12d1bd5114e40a8af716010a36229828c8073035401c4cd388a6117c22c90f0980b0f5c6024ccfa1aa43a41e990f8998f3f9c1498fae80f301cc03c8f24998b19c43398c6c80ef01dc03980791e6932fe7d38fbb0b9a3ed265ec4f311f107566de81d51e2a10b47ef47639f923efc7d487631f8116562278453089a437a0cac1950acd084e37486eb0dea15fc1fe82130b291a7621d869c9977070c23289a8996b075c575457592563bba12cc5f50aea09642f44cb3827204dc7134c3d9e9604fc71f478184b61e023bbc1e7061d0d0603a877682b706641a0815a983f307c1d68c3c95ef14f457b45d1884e1742658d0d920ee173486548c586a2231254bca8b152e2bac5484caf8cd21224245858913a932ae1d781db1b61329e0129212994b16742b590b099471a1429a86be993f13d453a4b51801e2d42092c025002a049219dc14d0675326e3678752813b10a404e4c61890e345a04ec44d013923c6478810502062bca55cccf31585245611a919504f5243e32e86550cc619a462946a78d4e0d441ac891491cf243c473890f06a62ae207dc0fb02c112ee242853d097530b61a886d2907319e441c4c278a7211c461342fb8e3e0bea5dec599177930261ee8c08856f033415b47df8a46318232fc6510cbd1836292860c8e331a8438c426f84de1f7a52cd1f114b11e8e2fb87a285471a841514b8985a22c724fbc5f913ed1c0e0bb87028e2305cc3884b2580e62c92526c4871711260e6e280050d424582488d1a51221255e2f889568a7f17e44c141ff852e07fa22ec3590a7d093e22e824e8f2700443c947bf8be229323d9c5030f7d16ee2d785ba895f0e441cd84ae8bcb08ec2e043e3854e17943d94335866a30b41f183db07aa3b0a19ac33519360fbc1f38ece993743041fa8ebe866b0cd4861465f8cb2199c32f86ca99230aa41044c839016441263ccc790ab931fe29c876e82231a2c0884c7d8bf21a6a17dc00b0bf60bea63cccf70f4131d6238897da1620eac4be438b832a0e2a639c673138d318628584aa98b730ec7c14c578bf61a6a3e8c37d0fa12a563398a9498ab102c1dc41dd83ba1b7a628c5fb1be93116338859d0ad6451c8584abf8cde2afa61dcabb0af530e62b5859d0b210cd619a90e0986325d420183448e6b15f439a8a349847308c66c860719b5) (q (ReplayFast.packedGroup 6 0xbac28a87550d82343215fc777023629dc1648331121e0afc8ca8afc80d304640344a2794720d3c513482b823220ac2a04a4394860d3c51848eb875223ac7fd8c7a922f2efc1a78bf09217242c5d68353122d2f065e0834f17e5242e1ab834f12152f4e2fc8b74811f17ec0478bd297a30eac6104411808a00fc48a8240857f0b243bb81e70f32046c487891504cf036404a40918122104415f82668663079c1989195121f2a240f38241254644bc6ea80b1121d2bf60f38bd11ba9271e1d68b5284330864429440fa2c2103c26d482985d619ec3f7882903d633aa3d2c2ed12820ecc2dc46418c061f344028afd0c510bce3d291a2824719bc3fc87370da61f9434a86410c86048c1798db1138e041447b41238c862dac09188fe891719a4245896f891202b23d2c3210f4922de45b896e9a7b0b241244a2d8a6e0d12467ca2d06a6233a519c00b1489235646a835314650b9618d8aa484e709cc1724d3b864626824fac1310886122c83c48c193ea2302279cb9509e62dc22d4c5a90e352b361ac89048b37166c60c41e1802607845664a41982e091a517ca41069e28ba5edc1a3084528fe5ed8a3e8d071a043414b199632166c1908b4a81b7145417580da9a670b5c12482470c2a0aa41c2419982b60664093c1270615282e505835113e534c668e81eb03c60062691cd21061a04543af80ec9a4319a417782049a3b457c18781150b7100662dc8019061534268af830b185315446144d0781820984683480f85da203a683c3690ff92ba600a809293eb0d4c4fa4ae197ba079c1668ae88d071a0c5bd45a38b4616bc5cc4a0395c209f2468c8d11405341606c827e995f1c443aa4c7d8bf61eaa630c31b1559315e67c8bdd26a600122a3c54711112fe65fc8f931d7e0fa47674c4f8642263a624c5b912820c2a604c31b13012916522834f14651b0606083690d8122de1a988b697b70d3c5164bd1a54609225bec3a918812c661908b48962f02cc17042a18542091a413c827023d23461a88359145e002c4684b0d818202bc16f4ae18eba09fa55dc4a10d61288e9658cc893632aec2c048c7918e26c41a98a2295a7009c00a81f2952b0aac1814a4d890e136a50ec3c107d209424f2c0af0166153a4a6c0af129927660a48a589283046c4a041f584fa07d413f49b186ae231a4a4ca4d129125ae5be84aa8c6f1abc31b4949877231824a0c1130051247e2408a94916b11a40a948ab86ba0722454c2eb22be07ac3aa8ce7114f03bc08f48958c161c7a449c193237606ca446c5f70c79222629188889117141463048898a0a159a442c5f71ef9220e30180bc90ff14946fd487189460c2a0fac04703e9074e0e9826490bf31f442f4867809e0dc242fc6790a5634c206dc0db0ea92176357828290af04e409b8e34884f06442c641d583aa04e400bc0171116109c2168e189093066c8d6484194de05fa416ceeb02723faa3ffc2450ffe090a3a3c36b0e8d20ae08c89b0904716fc124480f91660c3206dc15d1a1a1544675409981b60262006c00d195d1936006864c8ebf00343af4455801a11523fdc00d189d1f860068ae082a700340a9471f801a210236dc00d16311b660068a1c8c1700343f045b9801a25022c4c00d0b1115be0068de68a6f00346c3451d801a35ba25bc00d1ae1124e00686da88ff00344ec4291801a0a42211c00d22f1031e00680c6805300340144371801a442a042cc510e3e02121a6c67b08c10a061138e7c827717ec3e3413391b64742091c4fb152904762968b10817f0d743a840918bf6024414040bd8daa2f4431440bb801a108a056c00d0c15017e6d88abb06e1017648f853680b7063c0b981b080b3071c2dc401b8706312200cc00d022a252200bc7fb1c29003600c805b0036003418784bd0a16350a006c01b00be003400b884900b206b408e882a80b3006402d805d00b21a5c1228ede80bf00648c4800d0036006400b850b101d006e00c801b00b6457c44985311a6612f418780bb015a0d346ac850c8037006400d8017001a12dc79c81230776208a02dc0190276016c6da885680b71b6409d851d0032017c02d885d112614c4416859710ce15bc34584db1a6611fc18580ff017a02fc43f888d092614740eb877f0dba1ba43ce858312d6220a05fc6d9002e04ec433800d0032224c2988f450ade34cc185811f0cee450c05f80bb003614b45888df30266110205ec871002e04ec36c8867001a212400c88930a6220b42b78d330616047c33b80bd0176170411d838510be0bec1ba485f8276219c7a2887110be21fc05f80bd00be017402c861b02723b2c73e858f1d7d21c600b813b0db2219c0068019112614c42b78d330616047c345881702f2348a433c0191e72215a427c479078920b600c80bb015a1da42c5865d1a9a0c2a36cc13b10ae006479c800d002e048c7a288228bcb1664586413ba28621244278019105a02b405d805b00b2219c0a181190366148c5ff869f2312196c68b83a50b2e19f400d800d07723d8c09d8bd90bca14c41c2835d0db2341a433c84f105a006405d80ad0a16219c6a68ce690cf20b400c850b109e450c05d80ad10ce0464295885306162ffc13c8d4702fd219e05d80ad0365213e41684b31092006400b800d096e34248c4865b035a047483c482d905a12cc2b7482d9e8a350c411cd3d026e) (ReplayFast.packedGroup 6 0x3040d9422b80561a3c2df402b805624dc115830f1006143c3d9890f007e19b4416422b857600ac48787b30a1e24dc0a180ff0096047c01283bb105a167c0f388a92342261423d822a84d309a4399422b83aa11046128c4d0c8608aa49bc02b0b7d246e919830e8457309448d892e805700ac6518d810b1619748af830b00961da408f8025079a24dc1db86de843b08ac3f4821d17dd08ae115821b19ca41942e6905a9b0300ac2e04d7d844e088c10d900a9aef39b473b85cd1cc935d67358e6f07a639a26adcd5b1d0535c66b280371ae135ce111821b202640242e6900c9ae304e42684d6f9dce04e47f34d5b9cfa0f4c73f415f82be353675685cd1d1900ee0198bef13a200dc6a6821702be356c729803b1d51359e28681af0aca024c52c86b09acb086c35fc6bf07d60f7c82546bf8d7e414a6afcf3307d63cba6aece151c360f4c70b4d59a06e373c81e4d559d323bb42e68ed89aa70f3c19a4d4f9d3e0f4c7504d4d9c1a085c7084bef97de3a026a3ce831cba351c74b4d439c1a384c70481631c1d34b612389750709331e187803f100532b6770813d1c8d00ae65681af0056162c32e915f061607ac3b68bf9823e00941dd8ad5879a1b7e5fc8ad480571044454802b097a462411d81eb047a19741c2830b03f6047c1e78157804a03ce1dd833480673a4476585cd1d8100ae65681af00661d9c1bb820d05ee00ac3918324815b04e451484d081133b3c76b8e5d02ae391a015c377195a00cc45981af0d2e03cc0258729046a0b144878015079a014c008800f015a198c022802b082222a41328d2d041a0bdc6a18613034e15942b192a7018e2ffc0c48b25089617f421280890272018c268925b07d6331a044c6df1a9a02247058e0d0fe2384a6a6d0751cba3a0c6a3c1631d69350e6568033116606bc34b80f300960e0c3944a2987d60f647eb4089819e0222394ca29070903ce208867b0126047c40182ef01e645dc11d866b00db29641c240339a5a32b41bb8411115206bc106867b06160c3c33182ef121e2fec11d81eb047a291c2c48093034e15942b181610d622c942fe8425088211ec209806d050a33ec1e2800919d6033c39486cf089e4a2c0198e2a9a5b32b41bb8d410776009408f830f0476158c48783b5082222a41c981610bc20e1c0d78093084a40041bd820d02cd33ae675800882cf33ec00483c5019e33ac3948d2d251600cc716844d1a8500ce09b803302ce38da6a1ce2d1c66354c70f4ceb99d604dc71d82b71c792cbe09f8139165d3506026804f061d33ee09f8139165e0f12675ce23056e3892004ce07026e0022656c50d0ed212f42088cac889f0f4c22784d10ea63b1a65bd07513120adc70d4cad9152327611d8c8191260e124e8cee71dae173474b49438b4216ac5cc47e99dba3a6c2e68ef08aeb11e44a1446789da27421e0c5670e9e119c3f4416b8bfa05ac22043339dba15d47308517190109461e0825107a60cca649cc9d0b56324c29e8cac993b327429e8cb699bb1db4897811b061d336e30181bc998b1294492c3b11249322e27f84ed191529f6294848b14fa12ac1d881130f4b1e940564ca3a44e4a7c1874c898b820c2c15f823b070a224c0c98d0d0ea90ad6116864f22be0ad41874ac5a2aa0f3a198c2bf06610e3e562838e990f199c1d14c7b88e625f2631c10518af0eb40ed8dee94571a1c48e491b923631ca321c6430902324c2d583ad145619021c7cc890a7a0e3a0fdc0c524f506860d08cdb03f5250e4a1862a9843457c185804b22592f7e673851505d634345ef80da97e717946474bf198de17946344bd5992a2f541a9891e97c32f8427884e1190d2f868d58c6292ab0eb44aa8f8297bf09c41a54041809a0104012811e946328c41874bad8ce61b1437483ad0af61914456441185921ddc53b81e70822200a4b1c3ad0ce622a436086c5115a1ba4322857a92bb25742f28962926f17042c5865d0c1a342218ac1050b3215ac65541958a4a25843d18195249507e63d481f91bda24dc18a47b98f722582574c37d0c511c2e3858a0c947b2eb45064a2b8f521b742bd8645092d049e10a8126869f28f41a78a2a94f7180c6df49ed95d211024a2c2e719f524963d2830a817b140c05e421984321e6205ec321017a2982340c5130409174632e85131a4105f67b286d902f90d5e3cc811919da214a166c067124902f653d89ed059a168c1908b4916962d3c2b68681128a18045f087e50fd602f40fc86d50bf6174459f435586ae0d5446c42cd8642168c5a58b49059a37c25b3cb6916da328c5b3470b86aa27ca329c60302a2488c38586530c4d2efe6378ca51841289623c8cf48ba70d3c51242cd8b461fac16685f90ba52ed60f385f9059a2c7a2e9c5d30bfe18e214ec29d04152eb61ab88c2963f09f41418403163d27b61908a0c93ab17e416686790a4605641b68c570c710cae2b5832a8f4b19a43d2485f8d46217a359c6750d65021629680848b7716ec4f644bb8d0e12ea40cc6a1103101e629589d4801b20f4006407580ea01e2598c66f19890cfe19f8cdc807b498c008914f0d561a8c01e803f10812c1633887f8850f03341434afd855a2ed236dcbe70db5000e0c38002947317d45ef40a181422cc23f8c21116091c7e3f8871e94630134401490f88862a1c09846c194620d4c469433199ce)))) (q (q (ReplayFast.packedGroup 6 0x28160f681e5003a0afc56385c1140a020423d8c4907261b7a563c2d10bf2469c0c981b3127e18e2502c01d057e17045028871003a0afc32f838503262f7c4494a678d3e16ec1a0465f8a2246e432f4a05803a0afc2e082750292197c438c69f0b760d041bd874e8e6714a41d88d9d1891197e288858b0f8e18de32e88708bbf129c1d88d9d1281113e3f48cb107d604e47f24341845600ae2818c8a803b19ec01586a1003a0d048af8d81061d0d0615d801c849f182c2f781530bcd01667dc87651f61007631b801d00b2203c3944059803a00ac0f581e303ce093c02c42a79d0a04f471c424f876a0eec1c985f3207200942b985ed054e1cca02cc02b003a18dc0f581e700b2093c19a405988f60f346b6865f004a179c08f80590709093e00e81e30c6e00ac350867b0a1e34b41c28697049e258c1e682eb0ee1093e33d86370a1e00740f381eb070a359c015850d1032026c0f18d2d0d2e158c0c986a112ea2fec0d7890f041a17241bb80530d7e281414282a5055a0d9c09380ad164a357445b895d019a093c2ef882719d60f1439386cf08a20d043a9844f1f21093e05686bf03aa00bc19e84d11d7e395c7658e910306093a502c6a10cf6299c2ef8a0494cf1a8433d80c708da1764502c82712e7339c1ba47f78bea2ad2399c25f023e339a0ffced11c923b647768ee9097207fa31bc01d121e0834015837705ee0b5c16482c50e66203c518915f0a2a0c3c33382ef1496200c00a80450a3e082c12285bf0d1e12f428688190c6e058435f80ad1aea1fdc3f8833d1d5d147e23d851f0bcd1cce00e82d7047625cc28787b30cda1cca4b9c01d047607ac015858b0ed2197440c8d8e8fef351c6a1842d1cae3a4473e81631d5d18de52581fb0f8a355a308cd6d0bcd03ce1ef8cfe806700cc74183ef209900ce1fa83e71cf90076651801d006620ec3d9850f14620c3c4018985002a0f32019c01d005619ec019846112e603cc31b83850c2247d2079c01d12e600cc22b802b0be235ac6d580f30a1e35b43a740f38bd2199c684401d805600cc00e80f30443457c28a83850cce088200ec03300560074673830b0cce03cc1c2822183261efc1ba40f3806600ac2f882d117e22fcc2e1401d806600ac2f8804b023e00740128221070a064c31c87f708aa06bc28680f284430b446144033940a00cc1104a058b8e00ce0198db092ff1afc6b88d75002e08444c8497984223a1a4b9c02b05d6339c025811f01de09741a5414f829e17a245bcec71ffa3b4a19ec9c716b500ce2e0803304431ecc287859f0e6500ee2f485eb010202ea019c02b0d3e162c32e830b0096143408f85650e321542015c03b123600ec407802b0066085616b8728806700ec28a802b0076203c019883b140a1ecc2878215116e25fc4b9833d12f1085610a8220940b2e242d88ace937b435486683f71d891f5e53382158b66168c54540338076145401d8033097a1ecc10a880f0056243c3eb8385135a1f0c4b647d7861e200c00a91a114620f2433d82d9070618cc31886b1056a44843eb8525052e10841c481d504362642019c2150076203c132802b0a1a069c4878bf1061e081c56385f70c5a18cc4018385002a258c210830f1006005451886bf1b5e35c40af80370065013602688268fbb39c481783df20510dbe02683ba842b00ec01581579712469c19f915e80770aec01d82150056055c48482d71152091c15491f482af00ec10a836f0fba1abc68482ed03e600540ab874e8fbb00ec10a836f005618d468482ed03e6005428f874e86df00ac287858b0cba34cc68442158076115c015415785320dbc8aa403b807600ac487821503d6055c2fb8143076a047c01283cd0669055e015890f114235b40a18157023d085601d8215121e34241838142842b079c2e181ed0076462432e830b023e00941e680f280772fe4015850f0a1a16f42b281a70ac6243c1c291b7140a459c5f88d090bee18b417582ed060e08543ee83b512c607cc0fd8015083a07541da86bf1ae2257401d82171379281633d85f91bea28141674bf980560b5c1688633121e2fc461481428faf45543eb852e97e7369c8c44bf18a1e14342b28d090cc61f1a527ca4f21292f568af82ed0e510a5e742904f07d64172147c28f052e3a724b1c1fb079d257674f8ea51d423ab4708842d0b1e307a0afc2170436057a48fcbef044e35623e1c7c3042e086c75347c39d0a089c81f44119d0a41541ef905c805700ac15d8cc6805700ac20887c3123e143c6db491f882236642c5865d22be0c2c0f58bf88d7f1afc6ad44119b32247c208802b0a2a1b0418780ff0b2e2dbc3e1896318e6323c2428ca8923f36640eb81e71b3222a401587c30d822e9c5f8895d17aa247c5f942219dd640c453382210c9e425a6ccc02b0f8636646d9869f1b6f4adc3994db38b8e36642e0869e9b33143c6cc8db1a2be19744584daf8a2a07ec6f98d869b33143c6cc85c11b57162c6d3c65d1a1136660f6850f0a1a17042c5865d0c1a363e18583b5023e009456a4d8983aa26f26c3c1d516bd1cf639e83ba9b0b11245eb4d83845a46dc1c2402b8cf600ac15d915f061e198c6c0c65d0cce00fc4134ce587221d3a626c04f076a0eec43f873c926f009400a811e84573bac86a83eb21f100ae115802b0d1e1ecc28785a30e67243c41646438162) (ReplayFast.packedGroup 6 0x2b4401690fd013a43d20c5cd73031610e206ac089003a01dc8af86691a2e055c18791a10a16148c06a418b843e113a0b5c0cb003a022403b915f0a46198c5ff830f0236055c487867b02d6133c319809b044a1b7c23d878682d7055c0448077003a457c3348d170a16198c187852310b60356115808900ee00748af86691a2e142c2e340cb803a022403b915f0cd2148c3318bff061e046c32e851502ae024c0658385034e1f62065c2d7046a05aa049c67b056a2f341c24077803a02240ab867b037e20940c581eb03c6242416b81af091631240498a590196077c12385bd00ee41e4183868d0f1101de0df818b12120b5c0f58157011206bc0498a59003a20940ef824716ea18b448781e31892032c1c88393004a069c198820d0c3e15541bb84a50ac6339c2368161018e0a141e2859500a601dc5978ceb00121c9c39780cf0d9a1c7423e80d508523b6a0efc90903c625d2065c18b037e0b5c33d81e3121200740ab8825091607ac04481af0126296429189b3060e345c28580cb074223a2065c01d0112148c4d9830702ae06fc0c588250916345c2b187110eaa0b5c33d81e3121207ac0d7809314b225d41238b750c5a142c267835d06620834487861f0aaa0ddc17b80ca8317055c0df801d0112077c138804f0f9604348d0818a83bf022400e83c11a2e196c244918903bd05a62688a2902d101666aa813900b1062e2fb87b881ab061c0c58e368197032c2258cd3079e16546b740cb8196005c36081d5185624b46198bb90a7a0cea00bc40913a2005c5f7828f0872035415e889908f910e66a68ea2881304e465f840907d63e843b28faa88133e943b28fae8197032c0ea8c4a81970c9439c873f0e4647e4366872b01960ade00b8a548197032c15b843703aa04e423e8fae856f357c6ac82b702723e6a1e0c01d0112142c0ab8ad303bf170c56a41bf82ae209400e8089037e013c0ef85230782078c0d78a7d189202542fe839317fe00141c18a588783077c29185c10781077e29184a5061620943318cc503bd06fe00e80890a46055c4d991a1037e345c412848b1a2e196c8c485230cc22ffc11585c70bfa2fec53e433184c2099405880c1018a1b6a10ec21d1b0d08ae2cf814117fe17f43418440837f06fc00e80890a4626cc0ab91a10a461b7c23d84410bfa2ffc50e8140837f0074069808881f735747738ea5196e391c22f80cd193502260ab801d0112457c28a830f0cc60bb4412811b189203ec0df84a50722129c5ff874f0c6632020dfc08922be007407d81570cd206fc25e84a900561abc11589851ada18d2115c08902ae457c17680fb037e12f410a85c2837f0074187811b22be198c41c809b05da14544128c490cce19a4487837705ee1444251868f160620ec3e382070c660e144b183a3080209dc0df897112ee10e44bd40fb803a02248af82ed061e046c0ab88251892198c07d84a70762077e2fe8bfe81f7055c044915f05da145413280fb097a00ac19a847b03be0cc412289bd0c4a08ac95b83f11aa90cc604480fb097a16fa17cc1d516c5077e2e3859f045503ee00e808922be0bb418781570a2a0994331890f06ee19ec17b851109461a3c41d86b105f208348d08729046a17f422080fb08f61afc0568d750fe20e0c6a38eb107a63aba0dfc6bf015a35d46ae8211037e00b40ef870d0d920c9217cc089136905a67f98e428113007419880890a2205a40f581e31212064c0d980ab189210241c8874f02d208c4198801d03c607ac4848193036602ac624840907220e4c012812f0112144401591550c86083430e82f88813022428882bfa2aa354a0b4c331003a0224288802b079220e40ab87cb02d202240c0c51114cd05a62e18089866202242de8d3281130cc40ab801d0112462432b865d15a605a418583cd02360ee419a408982ae00743f4815715a60f341988157003a09c434b867b04a202240099145093a0432044cad304e209440b484210aa207cc007811b008e243c0e28ce70d7e291c0b080ad002e022413b9155226e0afa044c6310c3e152423680890302108a044c54900ee014c45b8d5d002e0a3c2048089019e1b4429a8c2686630cc4436802b0cda16fc1a08eeb06f63e52436c331003a1a7c8c4865d19110cc60ab801d0cf6144443681eb066208ec2c586570cba0c2c25186b1094a05ae341816a86630e1400e8331112521c65f3881c90db007428881570b821fa6138858b0cba0c2c08d81f3004e2b5217cc4110a9207fe0ff80f381e604e47f042bf85f222da13bc6bf042e3594750898907a63a7a138c04f094a04320abc01d0cf60afc138886d22be14541878157121e198c176820710e2346443f85c1107608942dd8467067e20b4252837704ee09b41c1861302c21b7c23d8d8919622bdc3f483eb20be40140b1908090e326d425e85c510e126d66d88510867f0e14381833f04f51e1e0ea8990889f35cc6bb42f9937226d429989b684e3007415f8a0504e217e45ba84570cae43742e14271803a281429181d7057e19ec2e0894b0b76050468c887f0f0e09c413a8385236e08a423382f913ea20b217cc5c10452007417c85c1089e1a0e23d86de88cf140c23342f9874a17044a585bb09ba268c69d868305f21fac0fe86eb139e278447689ba889f007429189b308861704114894b0b76362436f8d6d089d)) (q (ReplayFast.packedGroup 6 0x20f4662885280ab005c0d6801700561434295811910a61e6441b830b1642198c5ff81a904f22102015c017005606b48c4865d061604645938115121e12f434f809d0cf61704106823104760e140bc805516220bec309896303420cd4607818a80ab00ac8c4869f097a02742e0823b0cba0c2c00b817702e608c410681ad02322c9c4878377037e0cd423d8d6d00ea0a5c02a80790272055c65640799fc23544724402b80f2059c00b8215046a06b4015890f009e0eec1c880d5013a20b42a486ed01e616d41c74235907a0464492407982ce350400b807901aa08ae67283ba842b059c0df801683ff0a7412441bf83060ed45a887c9023201e443384aa831707fc2084167802e12c43d980d502c326f40b083e907d63baa0b0cee107e243e206ac5bf013b058400b80d502ce05ac0c1883d023202743cc8cc5061616f43e5866317c903560b0801701aa462432b865d0c7e0c2c08c83b481ab058400b818b037e046403c80d5095506fe0b087b3076a0f24694418b82c2005c0c1c52b0a5a0ed20b0c161002e214c0b5c1ad0a19059e40d801682c3059c22b816102d6060416b8d6d0c75060656983cc82d7059c00b869f10a61ecc4c2416182c2005c0b3869f10a61ecc1e48bff0bee115c8af82ed130a26f443a87b3006e08940b5864f0c7505ae49487d682cf0cd40b0801710a606b459383c917fe18cc1c2867b08c233e4005896282c3005c29585270a1a0584487814282c305e400b412f82f20c3a06ac6610912013c065c8390771026e17587011a0e343203bcfe507d63f52017c99b0756264200eceb107a63ad200bc01d002e037466e4017803a19ec00b86a100ee00bc2f8846105ae24245ba87590442064c05581eb03c618f44508c490b7a35b40128511025e050c2538334805f01dc00e802f01aa350404d915f061e2fec48c84a50e9d026e03b802f003a03540f180cb013634b2079cc930dda0f840a2813d1c85032e6a080810726312204dc07703c603546a080cb002e1a8400e867b17f63124012809b05d61a343fd409b80ee032c00e8017005e03544878bfb03c6350462483910cda15cc01280f31ad6179c0b0874f094a1d3c26e85ff056234ac04d895b19f60cca06ac077005e03548af8249048a0bb4162820a81ab00bc03b81e31a5a00bc341807703c607ac01780f30196005c350801d0cf62fec2458c490ae60e8c06a8a4b05d623a2079c1e71a79032e0178077002e007441d894b0b1602740f581e30cb619646e48c490d062b141d1409b8cfe1a548d187eb11aa233c36a88ee805f16fc065801d005e0c3c25284bc805f032c6a08077003a005c5ec83b9070e2c845a880bb09161f2436c837b041a1a842e4837703ce08c411d809b070a243c01791890cba0c2c25387c701e606bc12781fb0e220d2c2ee807501a7014c0698cad02ae059c7244157827a3a9c72f8eed03060a32079c64322aa0e2c30d815701e60a9c0ff813d02cf0f6c72140f387ea03ca0abccad01a70514079402f83262c8433d850b094a1a5c321915519ce2cf40b0854b005e33ec1e280090852059a065c5bf00ee083400b86a1003a0ddc17b868f0196457c28a830f097a243c5fd86690cce0bb408d84a318921ca438c87c7046a292c06980d588f61842069c3a30d7e176c0568d75051e1c5484840cb803a005c03b86a103ce07ac0f1882506e2243c62485730196345c15f40cb8cf6142c34b91550cd60f3c183809f82d233ec09b8e4b078901de00b86a1003a19ec03b830f013e17c42308b750946129c25e85c314cd027e00e8077061e457c32e8669121e005c35085c11076167c04f84a501260894233882c813f01dc04f8515002e17048af82ed0cce1b7c053c47b1ada0f3c50085e6813f01dc00b85c11076167c350801d0cf617d468c865f068101de00b86a1003a19ec03b85f108c2027c24f84a70942339c185865d0cce0bbc17691890fc2337c051c5c308ad027e03b801d002e1a842f88b750cf6118404f81810b1618dc34f409f8b8619ec00e80170d4201dc2f88b7508c2027c56983cd066a17c435088390cf6118434b849b0946339c18586670f7e337c59e8af50835027e16891a70c861d640c980d901131e041ba4077802e00742e0808900ee209404e804f04e21f2c2cf855115a6419c40c80bb0a3e00ac04f4077803a1704044809d009e005c350867b0bea079403b8d190cbe167c399830b00562d4448c809f9f2a3baa04ec58b0d3e1974252830a8113170400e890f002e02742cf809f104a154456981810a4626cc08d90670176022204fc6a10cf617d468c865f005620b204ec5c1002e00742c5869f0cba1964185811b09461c648338ad30113147c36f4077803a1294350867b0bea079468c859f0bbe00ac1dc8eeb07223e5200bc01d02ae0224291807722be0c3c412866305da046c5ff8c49002e0ec42fe821500ee0c3c00e915f002e129425e86630cba19a448780930b86089423385bb1059005e0448077003a457c00b80cb0482148c3318bff048a18cc33480d31a2d00b622082f8802f032c00e808900ee457c3348d170a46198c5ff8157104a243c0b58385035e158c06a80170c7622d436f40178a2a19ec8af8663099e187c18791a1034e0e1417682650aaa0ddc31681fb06ea24e4142802d1b0e062c00b402d814e027c051889719a6) (q (ReplayFast.packedGroup 6 0xa1c01783ef05a20c941838d0887df005c16b890901f70f8c2fb80fb07db421c31c43e38ba20c2a1f0c67f03f90e2e1c5899f0cfe138c8d188bd06a626921c5c9f11396277c4f38c2313ad0c9600b85d122bd0a1e02a82870cda16fc289889b184220b2143c5d1002d015601780170a52015403a82870616061c7fb42879a060a1c29483b1087e11042fd91a080eb01d4412405580aa21c401785291a5201542e282978e9e331436f40758bf6367202ac02f0a5234a45fd8a7d198a16fc36f402f80ea005c017868b0b1617040178055052e005c345858b0cf608ec1c291550c86064c8a8877105d60dd214bc01703a20c3c4018015050f45548a84277885a0cf202ac02f002e1a2c2c5807500aa17020b4c2770f0d04ae34588b080ab015401780170d16162c0e8868f041a2fec11d81e703c607ac11883b5070a45540c9809b0256339c3af8a528257064c04d8643002e12cc1bb82f71ad2066435f8169015a0c9439c86f323f204ac21b8e5080ab00bc00b868b0b1601d402a85c0840b09dc4b6405583a20c3c401801522be199c40785150e520b14164825f22aa44946ab85fd0a5e1f1a017c07500aa00bc1628205044207ac11d851304e103ce2898803002a26ac8a880f309a9081602a802f17f6081400b829703c607ac624839d072201d4336823b0cf6055c26084c9060e0a1a14bc055005e0b1403a82218b7e0882102c297040a01d42df429780ea16fc14b830b05831b7c147874e852f00bc02a82c500ea16fc11081e317f607ac6248025002e121c164867b0cba199c1758d21167a1b7c3f084a1052e179c40642bd9d363a2473081631d750a5e8928d2b018604b45264221a2be0914176820a840b0ed436f402f805e0e2a0b3d15f044a0bb4327402f80aa01d400b82b50b8a00bc1878ce7061647fc40e8d6b0cce059c681828d030e0b0413a81ed19c217b42dc84c9078e185c15e4167805e0c3c18582ef0cba015400b84870cf6059c110820504ea2aea017c0750b8a015415a80170b3e0f8432e82eb05da0c1c40e8941044a0a5c1c88079005e43421f0c07500aa046c08985c5002e19ec8af83e1051a079474a87710722131c0ab428d851a0a221f0c0550cf6059c11084a710ed015603a8055076a16fc199438b80ea0cc6289889b0661015603a805507160f661a5830e8717015403a838b05da0c1c120864304150f061ec90268717457c1a5c1e304ff16fc6964055a2aa01d402a830f04fe33642e381c5045201e4772813f1f0109fe13f830e80ab36a402a830705da197403a8017128217141038225052e0e442cf807902ae3b942648343827201da14bc113090e0814252816680ab01d400b867b22be0a5c66c81e50b8e36a44a081c5045201e402a90f9094a29b40b34297a2be09fe14482218f96059a03ac075002e1a2c40b81d104420b4468488250cd20bbc8aa8263002a2b4c78b4263858e108c8a8815c84430e14321819312e601d400b868b102e190c104838503264554249867b03a2098c33382211822209a131c3850cf6457c684804b158e17e4167827f104e0d0c57e4221870a064c04d83b5002e19a418384db044244ec4bf40fb88ea144c269407580ea03ec2978bff076a18cc19940fba2aa01d400b848705b20b4441282c7018e064407d830b0cba0574681818704c50a1e42b807684c70b4416b80990f0e0c8c01641879a8224620aec1910a3a136a07dc07505ae0b4416382d9104a031c0c882b5002e026433d811b0226061c0c7851d21260a1c07d815d04c60a5c14784a317fe18bc31982bd843a1e1a14bcb1522be0a26569915081f703ec269428797ae136423084a309a5061e1c1807482bb19348a88027149503ee1478166806700cc14b40db8d7e036c1ef83eb20e21d9484440dba0ea1d944c440019c3a38f45fb8e071c6e000471d40758c860e140c9807506e9014609c805101b60f141f5844d1f563c4c7c78fb31fa6061c14340db9fbe0fac7e6407580ea144c33d82eb19ce14542518cf908c232ba064c6bf02d202b46ae8ff1116e01cc0c580fb0ea62af46a74075870a064c321807506e9026e23a8a87025901d628a8ce70cf6036c53b81e300ea118404d407599ce1abc03a84a7076901d68aa8639070a064c0d98ce70a2a012c06d8d330b2e08c453b820d0192190c249835d0c3e01d408f802522a20cd203ac5ff19ce145423782eb06ee044c0ae854f06960f8c03a8371071600cc14482bd0d9e0f041f783f502723f3a1e0ccad07ce390476384510ea50e2e887802c86e30dc41c583ef07ea422a1c5cea507ce3a7a1b8ca4f1d4d036e1c28193068217e42f880da8683170c31e433b8b3e050216fc2df0667144c0ab43318b8e085216fc4871a1d0afe8b08205004a22ea153c791004a1082147c4a515250a3606280b305bd09e685a83eb213d09c63a787d302af055c0b083f907da0fcc761401d84e200741ec83eb214d09c684e8eaf07be426203bc0771c9908561da8160837f17c431e41a19cb62ce20c5c45b08a23b3a0b5c3eb07be42220b3c5c30dbd055e0b08135826a0fbc1f38ee4826b3b241fa90d081e7030c23740d58bee1edc31c409d80f23b947c081351fc901e603c847108f226fa03cc9dd08e626e202ac50309fe277a015c2bb1235005e015801705760c3a015d233002f005c015805502d6) (ReplayFast.packedGroup 6 0x1f542c18089236a2e72069c02f0cce0bac1838825011e0024676809915a635ac44f8d4a819b2dc409f849881930fec1fe806700f1031e05480c7019211e463c40c996fa31aa063cc5f075230da054c743109e01fa04cc5c10dbd0026177865d002e08ec2c58008811f0004295811910a620dc1858d41046a0bbc1398840805f209400080170cf61e64187915f1a3a043c334865d005e0b1c16c808f0131028e1d583ad1491028663483a9187d0266340858b012718cc304402f8002457c32e830f021e20943cc80170012162c2e08001002e209468e82c505aa00bc047c3c70346038a044c44103aa30da03fc3ab075a306a017c00122be197400b88250f321454187810f0012162c16a82c50b2e33cc26e82ed1496199c33480ff0562068c23a80c709b6118c23585310bce00bc2ba805080db2a0c62b8a5a80a32da45c78c57172500be5ce8ba718ae2dc2004c65d0cd2226c2898681030e16fc0b040018002198c8af8017005e36d400481e701460222026c475185d002601780010cc60c2c8d0806d002e195c350805522c2002400086a122c2198c8af830b0096005c0178db5009a023c39e8250809b02a404440098a8e11bc5f64001805e005c6da804d0126000400485f90681002601780930cf601342678009070a069c000809b002e2b4c3e5888b1a1219a432e82eb01de30ba004c02f01260e140d3809b009a01fc00b8515061e457c0fd86690cba0bbc61781871116304408f4001805e024c0d381af009a01fc1c2867b099e005c5ea875d03ce078c0f580010616077c004860b0a8a222445485f108aa2282004c02f041a069c04d83850c3e0ddc0cc837503f617bc1568b250012153414780d2801300bc0d7820d002e0ddc445811f004a454406d83350d7e3574184895d019a0322000c017005e024c5ea81eb03ce06bc33d804d099e1d7410681a7013601fc1c2861f06ee19a432e82eb060e056c2dc8c2f01420dd46cf83911a060ab40a18309078a01440008009026e09dc71440938cf600bc02684cf002e0b5c16882c7013220940d382b50846151444480930a8a026c33d84cf1b6a1f2c68486690cba0bac58a8c2f167a159426c846908c2170c2dd821d006e32c46c44093805e005c02682d1104a069c21185451112026c33d84cf01320b5c6da915f146219a432e8c2f09b2170c0b38786809b00bc00b8db5009a024c43f81e71b06171c2cf80f10452069c04d80f3076a03ea079c50501e61d3a078c017005e36d4026809303ce171c0f6887f0cf609d468c8bff0aca09c2049c04d005e005c0498385034e026c0788ce7061619a432e82ed185e04d40fd8288826b005c6da827e81e300bc049804d002e0c1c02580f11b6a19ec2e381f31a12072c2438505111219ac265874e81e3005c6da834a8127209404980f106161974334804d005e005c0d3809b051a30ba078c017005e0c2c0d782c5009a0bbc2c4865d0cd2069c063809b078e30ba049c093009a0c1c412802f002e36d42e38ad31a1214144a4828d052d024e412804d0706024a077c1fb22a1024e11d82c5005e06bc106804b045a005c6da837708ea069c06385451112047c01280ef0776424c6b5866d06860af2026c02f061e457c049887f009a1c0c14185f5067d0136017915f0cba19a400b830f08ea30bc049887f0cf603c43338db50b8e167c0b380f3009a03ee01b8fd502723b22079c50511160e444a4409381e2457c32e8669005e005c6da80930b8e08944b640f197aa0b1401780171b6a088206ac6ab0d521a840028bb11b0902a611d866d0281023e331830b22be079c8d082d714b22422017c02f0cc60c2c8af804b0d46005c6408149011e07448aa8ca7023d023e017866322be1a8c64091ff0616005c35586570d521a843308055054e0afc28984a5089102262e3833a80ab2764002402f80aa00bc0478d2901520b448d3875b0c8603640c98089158d02a600b868b102e34a40e880f101aa005c34581d1102e3424177866901e60e143ad80a903260f8c40a40f3802e1a2c0e888171a1219a443882d922aa0574131916113d903c600b868b03a2205c68482eb0cce19a443885f70cf6337c681841502ba320206acd410e7a28c2047c055002e0744345858b005e170404780d5146220a464e408f8276079c2fd8ab5011e03c206ac01700aa1a2c2c585c1005e2fec00b868b0b16074433d80d505d6339c28a88a9184222cc0f5823b0ebe209c1c2857322aa0da452b40d597f6005c345858b03a2455432188930c360e1416a823b0a3a150c0d9830f22be203c8e386690cce292c2208d4b09b501d64e285351385015602a8075005e34a407d80d51a061d6c054c0d9088101fe499882480f7057c48f407580aa03ec01782d1104a340c192830f061647fc0c3844080ab03ec02a802f050e01d4681807b061e339c18581d70cce061c220804707b217140e282290b3e043413785fb026a17b41c5407b80f61714079804b01520cca03dc34b17a901d603f807b104a2ecc03a428781f6015401783ed064a0c3c18591ff05de061c22083990b120a1a192c02f00aa03ec68180f323fe012c19243ed801e01ec040832581521102079c01722be19a432e80f2850f171c19940fb80aa00bc00b8287064a03ec1c243e38bee0fb2192c055002e0c941f1415d858e0574211432580aa))))) (q (q (q (ReplayFast.packedGroup 6 0x19a433d86630d62199c32e886904aa143c617891900e901ee0c8809a80eb0db403a8123025602f445f40759ad21374421807508c202f407d893900a901d6463836d0bfa01d400e84d900f5010601680f7008222cc000886901e2082c12a836d234203542b2867b0282133c0918441224e0e841208a4103d61a5c4134141800203c412a8db5079e231c1b6811b003901368a8804c81ef03c401691a10aca00041b6867b01ee048c05e88bf008204ae2209161003903de078802d0cf615940008255234211d426e83b501ee118405e8bd700a903de1da80010a1e09541b691a101aa21a446384dd0cf6449c03a8823003a0c1c26380f682471a8420f411b983a30640668bcb022715ac2bd8ca5138d01d660e88bf0b5e048a016c00101e200b454481e70eee2754176811b022612f403a4113805a1ddc5448663000203c429185050a16129422182551bf62ffc38185f5017a2f5c17c402d81e200b40898d110615044e01680f10a46000433d811302360504254812b07720e4412a81450472159a09ec13d1f8604e475b414588ea148c1b68db5058216fc23080bd117e056c09ec13d028a38fa0add0b51d6e0f7c85441418cd225ba095c3b10f4900b6078852300020db433d84dd0a0a142c016830f061626cc0eb81eb05de16e41d28391026204ac23080bd028104ae463836d0256050645f813599660f145978e3e825719fc0fe8b9d0b6a0bca016c0f10a161414291800106da044c08d849d094a110c8d0812b017a22fc05e801d08f600b2095c67b234200041b6825501aa21a405d8461224e208c18388e8823f19c406485ab0d8a1d0c3748580821b0304057809281f7132415383a281e702c410540f1800206d2077c2791d6d037e33d80192546037c058801681db1434289868b102d038e34580ec80db0bac2dc85e100d9036e2de876881a716ac2ce8ba2819b30642ce8c1c819319c493b40c78d421eaa054c5f112ae173a051c6d912ae094a04ec0c1015e0b8204cc0c501270b841a4407b8c36179a03ac5bf03fe1ffa036c667007e16e2034c25f029d01560ea8bbb125e309453a8c3480a315cc01d914b0c3500fe20b8774806715cc2f340198eda44bc01f830e802f09ec14185f518a50006015800080133f541e98fdc800300040d6801700020024331830b0d56195c35486a10cc2068c04d817700aa103c22482a680130004004801919f20b448d3817902f62ecc0d182a512e5006600c8bfb10e1006600b801900123d0c01985c08033000400b8019001e00845fd883d0b8e0eec16f40198002002400c803300a201a200ccd1d03ca07b400c40698002068c04d8009002e009c012801502fa12342cf85c70cf60cc408c830b0cba073c114809c80a3002401980010cf62ff4198879904ea1a6a019c0011a62079c16480270e5100be23c8b60801320940008009005e0e140d4805903f6054c31d8009005e0e1400b88250002068c02c8375055206a40fd81530136165c01986230d1618fc40b83b50c720144187810d15a6011c0344051870a209400081a9002e01640fd81530c7217c4311868b102e33cc0d18375055215bc04d835d02ee0142034cf5f22a205a2028c0ff076a137403484c31a060144049853500ea01b403d89d281273cb40e484710d0a2d7203ac53500da01ec62b807480db07546194069876a081202ccce7001605e41a640338b2e0004004802f0346026c0d4838506ba005c41281fb06ea15bc0a982a900663514185865d0cd2068c04d882510a601a40c384dd09b614c402c88011515016610c87a7221a2442019c0010346026c30f8377023205e40bb889b0a260d3469483b5066a00cc68180591b0d00be000802f0616045408c801700da3d0c289822b02ad01b6000802f0616045408c915f104a005c33d85bf0d161fbc0bc81770f8e01b414885c080db1234392866b088215cc2fe402f85de197433488250002005c017806d1e861a040c382de80db17042cb802f05da0bac00488250002005c698872903ae0c1c2df81a30352026c679838509ba199c0fd807f077e0e64127806d0126213c5ce40938126377c1d687610b060fec1fe87af08f21bfc0664093909e298a036ca7f0126160c03687af0df604fc1fe4093875a2da2047c0a90b061ebc37d86ff07f60ff423c80cc80ff19743348a52805f0bac177865d104a000400b852b0232214c11a818700920dac4248a4c8013000400b802f011e002416b807f0616045439e80931e860b7a049c009000201fc185867b012501fe0008825001200bc16b8ad317b6030c32e86690aa2023c00b812d00fe3d0c28987730d0101fe017800905ae15440008825060e2b4c2dc804717b6030c096801705d633b4334867b058e197459e8667011e075c31886331efa17a4153895309ba165c04f83bf00fe02640ea8b5a8133028c2c187af0df61c3c1fd83fd08e233c403389b680ff022452d807f0b061ebc37f8ffb14e50026412802f011e000400b80090616045404c873d0256171c16f409980020c2c00b8377041a34c4162823b1e8608b444d8513042a02646b58c59033e105c81c8c150f6e1d3a04cc66d20c620b4841836b0f5a401c0b190ba801300bc0698825011e00241838ced05da07cc02384410cba02641df81d70562005c1988cf30b1613742648597018e03243b086fb0f52) (ReplayFast.packedGroup 6 0xdb4002867b09ba1a5c3b886b102aa050409781d7047a0c1c0b1808f0176047c09a40bb948a290c3008a2e811f050426e83bf0992023c51f8b9d1ea22e3a047c15d011e0d3a034c39d004e064202ac1430d86139405d4041802e0154000836d00820014034867b0361073e0588a4080d301a40208055001a005c0008853030e0c2c07f81cf03b6161432d86590745076e1b684dd0052033408941cf800202f461188bf06da061c851915f18262eac65a8b9e80d300041b68041000a015400b867b00d206c60c183b502321ddc40640698082061c8af8069047a0cd20c3c669190d01a600b85bf0d2e1374429859700820004012836d00d2007411e8dd102d101a6034811314d203fc333830a80830e4c1cf80270002061c0208a8903ce198c0ccc65d01be046a0c3c0170726214c1cf8055030e2a240f386630cba037c0cc850d066906661cf82a6830f0e4c0c38199002e0e4c429839f000200941b6869702aa05a400e4199872601540068001017a22fc1b68c23215a42e41e990a280ab009c00680010ae601540c8c5cf006617d42b8825e82df30740a18c190d8619c4040c56b09021a246d68d9480ab01541c9839f0d421b7c0408a8903ce197406f4081800201061b6815500530104014909907d2429a02ac0810726015419a823d0979038e18780e3164d015604085970726005c429839f000200941b684dd0d2e05a402a877701fe0074089cc1d028630641d681db022505a600c850d015e27949234069983a050c3618c5b1831015633d841901021a5c0cc80170726214c1cf80150002143402a830700d21abc46e8747036101560128027021a015492340818726020400b407f963201fa054c6dd183a050c46d8d9717c60d7c5db407f8cfe37948d187e5147e289c46d819080d310642b98025004e01a4060812d00fd020642985bf0a2605ba006c00106da005c0068051000a02043f38d310722066c44286128103003444f8017001a0144234802707220e748a08853010202a40b488170b7a1974185893f0c3a1d9c1504169804e16c45ee8001017a22fc1c8801506da027c84d893f012e427479d842914a902a65da80a881030034234800101460c4430d405181020e64698400d80020db400b800d00a200144428168837342a485a83dd2175066e2f9852d088e0d9469885730bc200fa0b4c017001a14b433d81230c250146006801700a205a431f8657102d05a600b8001001a02046988417017a0e4c42988bf00a217dc1b68513113637347be4051802e020469884170c25003600b800d00a203462d288170cba0c2c08c80ec817730740a18c190d8612042b589b1092901ee7e281391d71014606880170c26014454481e700f61e641da4051802e01446a083b503062c8408c80b794de2372028c00d01460064000836d01a2001400b80510669028e05880b30c350146309867b10a6143403d915f0616078c0f5810f00a22fd40b48d3080a3184c05d85e30bb202dc028407b8cd2199c1d18bf51a61003600b800d10560ed40c3400d8002005c3f38d31001a079c3cc8512801b073c00a8025004e005c00085130a220464429852b001a0c2c03d83970146237432e84db127e066c0dc41df83be0aac15041df8c362c5c52041cf802e00042898511023214ac00685bf06161d1c32e84db08d634ac30d80b1152906c682084da82fb307445f8143075a0f82068c17d002e0204698802701a22f740f384650c2644942fa8b1e82fb005c0408d310726214c0be819f8a1a061a0a0c671028106462e98a3682fb19ec6fb8017010234c40be915f0726214c0c88513066a08f40b741998dc61a845eb4191873e0e4c0b4868b0d420a9a0bec017010234c40be8393030f00ac19a417d82fa005c0408d310726214c23280ed0c360304924417d802e0204698839310a605f42864041a16e0104855417d8cba005c0408d310726214c1cf8025004e11946fb84db025a2f5c06085db01da01a20bdcc0307ee3d1c769416f82f60e340b790d107b6431a0bdcccf180a43341ee90c282df0f9c1ea90e482d31a2c24841679d7642dc1ef90aa82c73af485183eb217105862df866d19d1027e04e809f18d9057e05e8b9e82bb05bc8a480c9075a15ac637415b8ce21fe40b791490e6e0eb45df4145917e13dc0a1cb4106be2cb20a0c67314b904d63fc877d16d623ac5ad411f823e19142b681350b5615e44568b70826b45245d68bd08237092414e824481f715ec3a191fd16ce32ac60f40b5816a427a07bc09d135e22bc66b40b5813a297404fc3a9075a310a04ec3ab075a309204dc7930261026633886450da631cc4028b6680eb030404e8a4080ab04342a789e50131011660e859b117d005e015801680830f4c850402987ba0f5c84e40178002005c3108844802f005c17583470e22339a00bc001002e02ac05a81b0802f00a400b807b028500b60988142805300b449b836f000200b449b8017066a09548a84017805a0004078867b09ba00a454481e70eee19a4331865d100628c407f8015008a0954434856500f6005c3588dfb05961ae46f980bd00aa36d42c583cd0b2e0db400e8c1d1832046c2b5890d1956242a014c02d000203c412a8041061e0c2c0eb81e303d61974177802900f601d46da858b079e165c04f83a5118e0db409a9149183901d603d88e10aca)) (q (ReplayFast.packedGroup 6 0x34c48a58da312b201b4019400d8d1a04648af800101fe075c54486a10cf61e24371819b001a023454b40338b7e00ca01ac01700820c2c087915f03d6078c00580351a62452c5fa86650cb20132006c8bf0cfe22fc022814309f6003201ac0170082457c18580010232075c544836d0b7e19b401a805920720ed4850809f0a0601fa02cc14502f9010600b866717ea34c400a800b0a4e010402c408784e6025c06b81ce80db22fc0228143183a1ecc33f813306422cfa02cc087002e199c5fa8d31002a0bb4173800b00020c3c3cc80ff00b20a8c03680a702de00ac1da836d0039016602c8016811b1ecc03f4087802e199c5fa8d31002a002c2938041002e002c6da80598cce2fd4698801505da16fc01d4041860e079c177884100da237404b80af235900ee08d87ff01e6006201ac001007500ce1b687b30a1e06e2006c69501521f92005c017001a0bac5448059002e00341758a890a2a078c6738001001630c401a8621041e0c0a005c00d002e0bac544800b17ce34c401990390ae6339c28a88370d46000433d823d0b7e0ed4020850d006a354c024c0c518b90106246826a8077028c00c81de8067005c00688370066036c000803b0f8a0ab462e4033801a005c33d82fb001a005c00088370a2600cc1da803b0c4200640ab403b801a0bac00b8ce7006b05cc1a34033802e00341758a8900b216fa006c017001a34c400087e6801b00d40198ae10002005c01980d1001a00d401d80bd117e0054010836d00820e941c8839500922cc45cf8087174a15ac2ce80bb1b19021e85f859d174901260c183a5023212ac662830b00920b9c0a39131010e034c066859d1521021e85f90ad07ca3af2020c001017a0db442980db117e2e7c06f80e3075a2e942ce90a080772b8401d403580660034000836d002e165c2de8035176a00ec05e808f0a5a17dc02083a5046a0e4c1c88b31173e11140469001010e0272020c033011e17dc00b8bb50002003401d80bd006a16f42cb836d10a62e7c06f80e3075a30541cc9099003a01042c782372089038e2188c7681bf428c1d68a64811f005c0198bb50002003401d80bd006a16f42cb836d011e0e941c883b5030604643cc830b009208f41738147013a0334069cccd0c0e3342066c927043201043d38ae70177181c521409da15a42e41ef8ebc811f02f41b6885316622e7c04e90a3010f01047ad86070dd2290c3624041945e207c66b403b802a009401385f10076292c31c4035800216f42cb88bf1832307405e85f10ae6173c1c98853028a050c38391a88067009c006800106da005c0199039017a01a401a8087074a08d41c8839502aa058404780cd01a60102047c36d217e02ec06f4087801a00cc00b8035010e023a066cac11739023e0008027207201a44298141011e28fc5ce8b8f14ba11e427887f4811f214c013903900d200041b6808f01320eb485080bb8b3a16ac547408f80020db406990be810f005c429800d006640e40138069006a000404340898ad6164468f857c810f3074338814318320eb406690d91eb602ec8a340358066005c013800d207201a40008597011e08d40a080ef001a00cc81c8017004e01a404785bf072a0e4411a83a50112165c0008035008302ec04c9149175a075c26e80e2806b0e942cb9039004e01a4000836d0bc241bc01a81d70b061ea43e686e9047a3af41c890ad02820f7c3138040806b0e4c002842502ca0bdc106902103823df421e8f3f2172033c01a81dd010d023e00b88530b2e00cc013800d207201a40008141011e03be51f8b9d171e1b1436a84791582189a047c08f002e014400680332072009c03485bf10a602242cb85e1084a00041c3836d01de428c834909b017602642e6829308b210343b592e5023e2f845d6411f877e260c33d868b0ee2047c11e83071d5e04fc7b3411f9a724072077c089011e003401980172072214c000836d075a026402881632546110204ccc711261023e000836d0112023c0c3915f012308f400e408f802e16fc429808900020db41cf80910d16023c00e4091802e214c0cf408f804a00840138017047a05a469140898002005c00680332072009c0aa806983ce0242020ca330d8900ce020839100d2005c429800106da0144002839b004e00340198089011e2a240f38198811f0db4132808f0132037e4a18b9c813316ac2ce8c470e86330c238909c811f428485f8af701420eb44984089800203340aa877701fe03ba019c041073a01a400b8051004e00342e780330bea097c525840301620c0a034c017001a0104028839110a6165c000836d073601a42df808f0eee03fc077809900a200140f38a890cba037c3bb8853097a137428684c901fe058c266811f1b2e1dfc36a812f02ee07540448c41144a30fa097ca231992332c6978cb8823f319c3028c6a8133000400b804107360e444298597001a014403485bf011e1ddc07f836d000a079c544865d01be12f407784dd0a1a132404c40fb9d7a04e47e4409986da058c04c80fb075a044e75781391f7903ee48b86031781026633886d31796026440280fa81df050c27c8112811f005c006804100a20e440008069011e00041b68017001a16fc429859702aa12f40eb823d023e056c5c78b6b09e203ba08fc0bb02c5023e00b800d008201441c88853000201a42df85fd0b2e) (q (ReplayFast.packedGroup 6 0x19bc484835d04ae027206dc0950006311458740978b460c6404b835911ee025418c809706b223f46f287ed0e1e1fac37587e50e5a1ea406840979bca1f8c88687eb0daa1f9418c8003041a0ddc337810f01b6025c418883315c603a432980e71555036e0878de50fda1c3c3f283190006025408f82c901b604547d686f911cd047e6f287ed0e1e1fac37587e50e5a1ea400180d10135043e04a810f01c72e2407189f6822b000c08a4099993212d47f140958002026404a85a918c104565038aed0d4d034e00080f68133000407b80950006043c04c871b18c206bc069831b01f61a4455586410f5237b41d2888b0229034e16485f50fee07841d387288133043c00180950ea2318404c80d306360d749118aaa8133026438d4115863613bc550410f8006043618d89f281f70c6c27d8a9e81330c6c46c8c61153a2aa418a8a9e812b02542d18098812b0b444fb83a70e0606bc187809501ee004c3944099811e026407b40cd9bca03343f240f78646302204cc0030e36140c0018de50fca1ea406686790a46118404c8abe819b033455f40f3895625ac62a84a88037479c00d403f8ae600fa00dc29f003503be2d58c5a81431a1c63f409981421e2c04c40e991be29e455940e784b628e4008801501ce199c0b88bea81cf070c65d841a81c7469c8aa80d90add034e33c80d281bf17d412d814e81b71ea43c58aaa81af0ea416640d38d4217d468c40d1994a13f435a847107561e2c29a8539085e35ec1fd40cd9bbe029a063c5ff15b902ee21a8d8a817323041ac88c4816f2ab41a88b3a816b0b2415c40af88e610ca055c359118502a60d78454814f27ec1ac88c8812f025c46f40a389fa026e04d88cc81432aac1ac88d2813b13f4580409b86b227fa04cc8f7012f0d644fc40938d8602461e18c18811f000403a408d8d321102044c8e5010f0c84530407f8646266a03dc00306ad01d61918003189d01b62fc82c30c7101ae0018207038a2f1a034c3231331017602e86f880c716ac5d6405982d6353a02ac3ad130d01462728380808b148c0da40418786022201dc6710f2d00e62b58592806717cc0634031845e18a200ec345181a0dca00ccebb21420fac85b4017926e0dba006c50b1a02345a005cb2b06be2cfa001c0170016003400185270cf611840ac855a8007005c000800b0cf600341b680310006133c6d286570cc60014698881706160e4c08c850f0329000e000800b002e149c33d800d08c200640f381eb0062026c00e85bd1296205c32e830b021e021c2d281650056075c07f8033076a0db42b18a6f0d06011403d8003006b0fc41fb909c803b0db405e88bf003a04644298407009900c600080170016149c33d800d08c202f46da88bf06da00c42fb84cf1b4a00140a58d3108264a8c1e840318002002c6da8019002e149c33d800d08c202f439081e703ae2994018830b01fe027c0af80f70f5e1bfc27c8498806307ac0f3852705de0c1c05b401980020db400b800b0a4e19ec0068461017a457c3cc86630cba40542678817117e006400ec3b50a1e1ecc05a4019802e002c293800d22be198c3cc865d102e000433d8461017a22fc26785d7202a19a41b682a702be29948af86690cf6198c32e81d3102e0bb418781150f32000405e861f041a0ed41d6901d20d2426c01d862d0c66427406f80392109003600682eb19ce005c00085d50015003600b800b0a4e00c469887c101fe003c41e80b90156003400080bd06da454400c80411b6a0eec01a801c808335fc309836d117e308c07d4035983a30642ce8033128a0102018c00b006a36d4012800106da005c293813100620c2c420866905ce1974951858b0fbe165c020804d996630f2018c00b006a36d4006800106da005c07f8119005600c4544915f03ae00cc0a5882f0bfa013434f807500aa01441c881770881015601291ad02620db40b2804502ee158c03d80290726000c1fb83e5214d0136000836d0016005c29380351b6a00ac01880ff0232457c0eb8033029619ec0268d350ee21a5c2b3404d802e002c01a803100020db46da802b001a2a2407f811922be075c019814b105e17f411d802704ca184c11882af004a04c4010813d0ac611fc209846c8063002c00b80351b6a00ac08c80250262009c006800106da0b9c32e83070b16165c01880690bc204348d681ab0126031414283cf0aa601040c480530c26059403d8177164a04ac04e839319a6000c09c804d1f82145c7c640039d6638fc72a8eb51c26039c001404d80c604e4377806b0ec501060a18c1d18321b0c339886a8063002c01a865d0b16005c331882f060e0b9c6da802b023203fc0128131001a00040b785fd02ee2454120826d076a184c000836d02ca007402881630132010401881391f2d01061da8e8f1d663abc2e683ad014100c6018806302723f047d48f1101d23e7a01ac00d0c26000405e836d117e0582006c00106da002c00b86a10082457c18581d703c607ac07f810f023200344178db50be60ed401980351a62452c8a880ab0032007201ac00106da005c020830b0232002c006915f0d4220bc2f983b51b6a078c5448573014e075c07f8033005600d436f40459f8e04e49198eba806b17cc1da80908067050c60e83ad00a9003600b804106160464087915f03d6078c3508001001619ec01a868d001a) (ReplayFast.packedGroup 6 0x253c32283590d4a16020b1c77f0f061ba438985810b06191c2cb83050c7a204c168816882932e7c67b896116162b945798149090602543bf86e9194a2c8a0a4ccf70ace149c478402592c233dc0128149013e0ed432585670a4e33dc0d7812111e201c47b68f6f07ea38a20a4c12512c233dc1da9043066904966798d6c804b0094318869f0ace149c4b080250c6233dc1da809f024223c47b98f6f07e63db2012c96119ee0ed42b385270d5e18f42de809f02c605240928335074e48cc14180251edd049667b8961013e0ed42b38527113e04944788f6e82c718f42de809f076a058c19a889f024a23c47b64163a04a0e9c919828302c63db20a4c96119ee159c29386af0c7a16f404f83b507ea0f6c0a4833520460e9c91982831ed6058e1808a088293159c2938961113e005413385670d5e227c00a896109b233dc1da828322620ada06ac4ed2335002606a814900123f920a4c3d707ba3f3a06acfdd1fae0fa47e5407780ee035471c85871c9d03561fb83f11f9d015e0098b56804b058c5044005802a009c35186a101aa0094002814906da276c000807500ad00963508015004a009c8b086d904a10356351869923ee02cc8de80d4839713d40cf410f8b7a115a023c5f104b60b445c4878103ea429403a804703960bc43268cbb021e106a0f0c7dd17920fd41ed8e6a82eb13b40ba40d981b21d7205ec0970179077e822821b1d5d071e0e381f70006419a066c0cd1931028e05188e483bb137c29c87ba83b711ec1bd843e83ab0db4002403580b6040200cc019006a3ad41f48eae81271a8c1b680050802052c049851883a70fdc1ee8eb08183135c06080e105c5073e1e783cd016609320e1c14f079904561ac8114838307041ad41158a6a04520e0c8b707be0fac86241b99a0a280a0d8c535231e365a0cfccf1231a365a0cdc4e70391066629c819080bb181402e417d8a7211e40be41958ef632620c8c687114a2bc448e41878d0a07220bdc17b12b505c623c817082fb155c68d8c9882e7181410041718b4203420b7c6bf0422086c6ba415582aa34dc4bc416b8db211120a6c2e90d0e053424287f315b217fc3c787950e961c5c2b48ade82d341f446b416394ca042446b415f8d0e14e40af4161875a30ea0afc4810ab2349c3cf80e7826e0bfa04ec5ad0d0a181404e87cf0c52087c073414185fa05020aecf8304261dfa099c7610f3a04ca0adc63f0769055669b8e7282a305446be8cfd1cc5054610f8211044639ea0a7c40b095d05162d58c5682831664692860515d62b243d387a9052a44343e68c990c4e18a429d86f6826b159438c40418bfe0102063c7cd100a031a099c4f9015711e405540d38b3a034a097c4f91e6d01062ce804082570eac6418ca4823f11cc4f140d388f2034a050c479014103261d680c8821b1e7419c40fd8a722ef207dc6850c0a1b143e88d8a81a719c4068c6051b21031e30280c6819b49fc67740c98ce224ea063cae923f902e6811902507be35d204dc671013502be0d78070815721441ff40998f6a201404c40a7809211fa04bc0010b5e00fc0d680970a060b946f287e50fd61fb43d4872d0dd61c3c18d80d11539026e3fc86bd0191025e01f8097013613a441c80f71212068c95083748137025c0198c61254a140c09a4097807e06b407b887d012e24241ae910f028219fc952888f0c0e2db204bcc6110fa025c6f287eb0daa1bd43f287a90cfe15ac7ad85210c0a0f4c2c8409786362aa203ac027163500fe2d7803f00ea1b5c01fc503000202bc01f85290cf2025c628810c807f034c01f800301f500fe01f809b015602bc2fb8133025e469a04dcde50fd600fc00180af013603342fd8c6111064a9204dc0af0a4a37943f280030bee22842ff81f9254900fe095887d025602e405785f3000637943f287e30f1a443401f8abf023e026c0538483018e199c07e403f8be60b2412d8fad180200fc69f81e9112a1c7c20a835d15f617aa0a0c5f3121204be1ae910f0bfe2282095c0b9015e000c09580fb019902e634780b91136000c04bc67f012e468a05cc003015e04bc07d80b8825f14945f485f30d421ac43a881af0ca207ec0a9856f1a9102e66f287e501722ada073c217159102ae00180e7112202ac0978359197a23f2055c67f0156284482c8a1681cf000c33f80af1bca04cc8d187eb0bf6039c4418aab06b2240a09acde50fc6443433f8d1515960542099c0030cfe468c05589f2825f02bc2fd867f0ce22afc36284f311062e4c82c8b6e82571a842fd85251b461ac432a8651021d031e5e280c710c1047e4fe83591195043e12d8881197634fc3054097865a025a073cacd155902be0738003015e000408741158a7224f2087c31f167d02a60d380a881d3368416791a70c1e06bc0a940e7863602bc54e40e385d22cea057c67f010e075c1d5850303f902561d78496810f025404380950d1e028e00185ca813b15ac39b874912d2349204ac095011f023c07b409795320d4c46c4095812a000c38d4095812e1a4c18d80af013a025c2808003012a2b6c58980a311ce039c55580db8ada180c58340a380062b6c33786c70da61bf43e680a314f6020c3fb8aaa815f0c6c04b8501000602544ff40a395b60eac057409d812a038c04b8003012a028c18d8003012a027406d8ada813b025c04a867f0006)))) (q (q (ReplayFast.packedGroup 6 0x288422b82c9175618140a080ba81672e7c5d280210006268c04e8bab08ae2882058c0970e3500be238802e811713d429c9197222501de59f8313063a2a74001899080932a840018994808700245a1802782221da200ecaa706262d22004c01d151a01240138021035e002405892a30ece44bc6cf804311e22dcc04581bb0d521ab403b408b803a2a340248027004206bc3b38d9f16e60024478912f00862d8c1d48f731442115c04540b1803a2a3402480270042029c51087510592091c12482a90c2901de2928123099e13e45d48bab028a2e7a013c027009300745468001004100fe32789ad0709009e18d8009007e2a9a00ec00900ee000c00e803f0e35007603b8003001201240298aaf0206007409087b317022e9428783c3004e3de200ec0090092014c03b8003155e040c5c08ba50a46070c1e1801d1ef616745cf401d80922e945c083c309da002429180770006070c22180b1094a1b7c00e81af0ecd02c67ec813924663b4203bc04900ee029e07b8a3b134501de000801c80a7241c18d832311b2000c45c4049803a00244a580010242012448088fb11f223641e18107004e3dec2ce88fe809300244a5801d0002048434f84dd0052012402980a706b201dc5bf8b6500c62de203bc01d000200244a5812100521a7c0248053014e0d6426e807717462db40318b9880ef0074000800912960484014869f0092014c26e83c3004e3dec2d08b711b2a1de43c289231715009e1bd81cf079e0f346b680c50186009c2c6820b078a01dc09c885707d238a2053caa915422ab41e185a10c0a3dec6b68f8a8093252c00e800100520024090869f09ba01245548aa11302169c1e180671ef6073c71a4049862e01244ca407192da0c5c4f9405388ae0024000812105ae34cc44681cf141e284c5088a1b07520f0c2038f6a805304140818a9e803b0024010869f1296162c26e867d0052000c029831d16862d0447a8b4b003a371a029c995117201264ce80359326371c1e187790f0a12ec4cb402980520c4c46c8aa9153e2a841e18dc70ef21e1400c8ad680532a6c5a18b411696444c00ec3c30ef21e1425d8b4480332a8429e8aa2801300240d680290041002605980c50a4e01242c581ad0cae1974004801d0f8e100c00c912f00e2004c181826d0d72098200cc0490b1606b4062865d0012007420185270cae1f1c05980190d72407c1348244803301242c581ad018a197400480a714be339a004c049006a06b40618a8d0b1a02cc06280530012305c520822912ce01cc1bd801880132a340e784070011029e60b8a41107d014e024858b0cae19dc29380530d6101f609b8e2a80a701242c58657018a00d40d680c30cee40640018a8d0b1a252c059805300120f340e78027023609d41974009835a1b7c3b3800880a702cc062815b077a0b82024c1ad004300842e54035835a0122014c053005206b41b6402980a600a42c5865d035a294431080a7053e0aa41818229106a00d467340538052162c32e81ad00a601f41a38345080611fc0d587110536339c181883e80a72a3421381ad00522a341e78053078a01343618c1907862cbc7aa8e2a80a72a344a5869f09ba162c1e78029034a06ac6bc81ad02ca19f407f8177254e06240bd807300a63062039c16703a6429c1f28eb480a71b7c1d280530d86050c24083c3092a1de43c284bf027204a44958e1703163b3c72c85a100e6033c14581851d4214dc7494029a466162c32e80cb0182410a004c009005204dc60c8c1d0b3a02c2065d2a30a4e44c4008884081834a8c43d852702fe063c06e91310576004c6188243096e28b2058cf811ef60f4c2038f728113205c2d285bd1a66196c076912f0ece0eca03fc00300fd005e09280cb002e259c0a34017a44e0f2405887c301820c740658475109a038404481b510d2095434f8db5203e147407a8b7507120f3c00b80ac818305e4044814905ba030441782750979052634f86330f8d049606587fd0a2a339c025812504ba09a2092cce7024a489c23a8ea702723ee2092c0cb016204940a4898f01ba1f0a0a4cce706fa051e9138475027904960659093028e339c07f82eb024a085c4c7837d06fe372c52f816d1171049667385150096032c058904906fa02c44c791f70f85036648286051201032e310836d0196339c17580348197188403880b10e9a0a7c3e18834816302c4154874c8163071485780b1039a032c4b68233040e42f412c809f163a27ba065c0b112ce081c0e688a2816342bc05882270446071480d40b18196081c1048013016247da065cea7043e071473840b581960b4a054d1fd159618a204fc6050c0627a204ac10f0ea2184c05a40319a2a202436a8ab10e6200c466d40878cea30b2032cc75027e32aa012c1a7240e0e12010c0030111003e4b08cf7076a0094347800f035e172a007c9610ace1abc2938025010e019467b800f02ae0cd46b684d9004211a4318868f02a60e143a2402182ae0cd42348631010e036434784f712a200840a98385157100860d78ac2801f003c01083b7113e0cd2012c5670d5e33dc4b08025012a01941da809e80cb019457c929e813f049419a4095804a075c2b3852719ee25845cf809f02920254443892f184a117462580a9158502560a48cf712c22e7c04f802503ae159c29386af11e2058c5b98a71012a) (q (ReplayFast.packedGroup 6 0x3302087cc651941026e04d899c821314e48d3835d0335026e062805f05ee00b434f8597231219f432c865d19e621945bd8b991722286c29c81d901362cdc0238ba11b3620843d38ba3221a344c8d3409b86a2026a023c047197626a43e2888081e703146798a8f14d6139c29c84790a9243da062c05f05ee462432b865b035a03142918a1b01a331f4079400f8cee35842fc82d1001e18e2057c69f0b7a02ba062cb6d00be33cc0d689010cea0d6436386ff22262dea02fc001155100ee64890af070900b6679802d025e0314068803b021223ec482805f027223f202fc02d01a204bc01d8109120a33cc47d80c52312197407f830b021e017c47b860d118500ee068803b025e040c47c40d1818a00ec0168cf3035a03445b28b71024a2da2068c107025d031601d812f020e2db201dc12f0cea00b407f91890cb633cc2a087df0fb600ec5bd890116ba2e8c5c88b8706b211dc324403ba312196c07f84ab0d5e1f6c3ef84ad0a8204bc016867d0cb21a7c679803b0cea03445bf890516c20e3c5c58359090a44745d381a1029a031459d80df143d03462cb80d1024a2d52068c6050cea11dc068811522e104be01691890cba03fc185869f0b2e19f432d8cf315522ab4302812f0fbe1f6c5528a9d08a62eba097d1890cba03fc185802d155a2a7c8c4865d06162aa46798aa101de2a9a016d1890cba03fc185867d0d3e33cc2de812f15422aa44c08aa7078600b409f8a9e805b1a7c2de91890cb633cc016412f8d3e16f407f91890cb633cc097802d8fb612b4590806f005904be8c48657020e050431f812e8283041c5b58b6d19e62d945a9811716d206b4097c12f11f104fe27083ad02b904e630281dc825f462432e80ff061600a2087caa7021223fa076c14f053101fe076807f0161036e5d183c316fd02f64d08097863a2d3a041c083042e086c71e40839c72089c7ce4041842e0a0201dcb59171e01041d5803b172a11cc1948b9080831d040188317133100c65c880310bca2e52018c097172e2e4440b85bd05ae19f43458b77006217dc0208ce2806306fc018403b942e07640878998806302f45cb8b930ce2020c1a8803b142e07644cc810f17222e543428599006100ee04183510075020e05e8b970cee2e4c2b68b59166604ac5c1840501b62e541d58879115e020c3d38a170dce05641688d9304962eca095c377017a2e5c5c98a1703b22664087875117222e541ae86850b32009a01dcb930ada2d641d5803a8253139c4c5412589ce05f202cc371003a1a5c02c81251b6a04fc09c8f6108863eda092c6971d4a01666da8059024a399c101867b0d960c1c1778e25026204dc71e412580060fac0c09016823f16ac1d5811e824716ac07c91fc823713fc27c8b6881ab121429e819501a9041608281ca812b1a8404a41178b3a04aa046c06f011903b634780ec81af13fc06b406d855a01b2056c061015904462d088ec821b16ac63d40fd89f2318a02ac5b300a903e62b58605100a201c40487a90e922bba031c06316d103de5b483ad025d03d67bb80f91e9d02763de809d153503b604b802081c30e9404c40cf8b56181419588f30c4d02662d5886280bf0ebc2b5859919de017c3d4809881972f6455540b18d1e02c401040bb839a46dc13e40b39c6612e470e400f8aca158400740a78b6e25b204ec31d106901a63438481022d010e010804300d1022601080698002029a021c003155d00c63698640804f180c018401d801200740218b97004e1d045a38aa5063a000c4cc40438636010c0344027801200740138a171722115c5ca8b8f013a17944cc82fd0087000c55240278b1619f4004801d1722009c22b8b95171e1814338809d1b1602fc4cc40278012285c00ec089003a19c401380b3008613ac29c815f168202ec03d8a3d233102ee27586710e164662059c089003a009c189831d00921c2c55b80b3154213ac08640b386260c740598089003a19c4013804913021c2c05d80c311c613747a840bb8d3e205c26e868b036e2a82024c00312d9007600e8b4900060c744cd40278166002405d804306260c740138048818726840018aac8087022402180b281770224059800909d602ec2c586570186057c5f28b410a5606d2061c0bb09d617e438285390d0e0724060c379156d02ee0448671018602ec189884710962d3c5a58141032d02ee06180c1000614e4275867115362ab405d8aa881870c745a7809d1695030629c84eb0ce2263c4ce89a10177061c1bc819681172d0418e899281130004059858b0d1602245548b7b062e022c29c899d16da030450d4089801202cc05d858b0d1602245508317019619c40b880c28197215442c83770282030e509845716fd022629c8009016602ec338869f09ba162c32b80890b3a0f0c095819101fa030c22b80a5019626044c88fed0c7e22e2065c3170b6e2aac6059032811314e400480b3017619c434f84dd0b161a2c2ce83c30256064407e80c31a66073c8768c0b129a02245af40c3974e2ab45b08fed023a2412060c69f09ba162c33e865708ae1d4463e835d005e1dba05dc69f09ba162c345867716f214e40008aa70cea022c5b58fed11fe14ac0db8351166a286417d885f0e322e145ad8b9d0de22e6a059c0210166025c03f80b0816702cc053820d155e2e943428b9f0ce221cc437802106ee) (ReplayFast.packedGroup 6 0x22401081fb237a06b416b80250ade00540368a20802b17dc31c401380220c6c5cb84ff011200742df802112120d740c385351719004655480110032260400e8013154a007c2de800f1b6a030c553850b154203bc54f4013803e00644c0801d0b2e16f40618aa7005211e42b5879d0f421ea46f186d521622a7c67a80cb153900460098019130200740108a9b0b7a0d540618aa70ce2004435b8aa4802300742cb801300422a6c5538aa906aa008c008850b1b6a148c4fa8aa10386342a009c019130200742cb803b0032260400e859706ee007c34785bd01862aa455381230d0a18142f2835d0fe206b41c28039154a0ac43a484790f9e18aa008c019003a006c01f801f1302018433b85bd2546003c0618aa9154e137434b81a90ad604343b3912f03462a740098011002a00f4296811d010a0bd40bf8577208e19aa01fc981003a165c01dc021153616f40618aa9154e048c06080c6803700644c0801d0b2e006c0108a9b0b7a0d540618aa9154e19c407d402381922a7a00dc01b003f02c4021401b91b2007400c8981047e01842cb85bd2546003c0618aa9154e13742b5810d153a101c06e875b08920e142f98aff1556142c07e8a9e803308348218317041a027400d81ad154a022400784dd003a165c03380230a1a14ac00c801f00762a74553897d0ada2aac38c80708077083401d801a8033152400c83ca80770834044867717fa01c2011c06700460c5c106809d003606b45528089001e137400e85970a0e2a7c01d8a9d023a2aac5538c5700aa04dc0f8801e8077165c06b876111b62a9a011c317041a027400d81ad154a068c044800f098a04b4011803f0e1242940aa401f88f211c4556863f1539006e00d801d062e022404e800f00ce01e48aa8aa50076141c00f8057155a11e4717405781120274007801b062e0074033807922aa00ec283801f0c8608240388e2105a2085c712403b80ce0c5c04e84271542017c02b82d100762aa41e78083078601f203cc8d90b2e1374284850b0ac6109c5508a9f003e371c059877f0dd6301c1fe405f80ce0c5c5508aa9014e02941e183cf1cd5015e18b8aa5109e2ab200dc089013a003c02b8121094a128c0e8850b0036190c8aa81ef244a03b40b7401b8242128c044850b0816190c8aa8057244a017c3ab850701da1294913816f0035017e8eb89c88037022409085070946142c8aa80ed094a489c23a840b02762f9403c875700be02b476180af106a19dc8aa83370036272407686b1013e2c3431986de813f4554321871905a204ec30c89a100f2027c77340af906a075c283922709461294205850b00e21c641c281930c86455424991d701da27dc09d8d5d00f2264420e842a80df1a8c0ea406d8bf20b440dc405f817235d41f583c0808f1a244ce402989fe2f3a00fc02911f2041c46c400f99e600b40008aa10d3e017c00085bd005a260434f805f000216f401691890cae007c552800f015e02942db8174803f1a7c02f8001005a16f401385972312196432e89f30002007c02381991555017e000802d154e014401680270c0a33cc550856b00be2a941e18b07177a2a74298896080bf00b40138cf3024a2a82028c001155a00b6036806f00a20bdc8c4865b19e600b468b84ad1d56017c1c7854908160f340e0402d80a201b467980bb00a201b403782f7005a03340d6812101aa2e72066c05100da00b467980cc81ab3dbc1d68b70819b0bdc1c785491f0a24d41e680db21cd02ee5bf84e516e101b618b869f231219f467980b50d3e16f4679802d00de462432d806d05ee195c0d68d17001e048405280a71ead01b627c84ed09fe270468b89cc808f469c023819300da0dd205ac5bd01be25b203acb79171e06645cd406f8d3e01d40378cf306f616f417b80272312196432e8657016a003c8d3801f17ca064c0c188930366011c49f82ce816b2de417b83c3014a029c276902880eb01bc0288b9c80df01440378a1f19e601440378b7f004e15ac1d2802d0d3e165c8c4867d0cb201d406681d701b615fc3d387b10dca1c4c5158c39146a2e9c2ff89a9167501d6028806f062e2682037c2f7231219f432b869f19e616f403780d5001e469c16885f90176037c0a8804f00ea02d206fc5bd132a04244cc40d599e61a7c2de806f06f60bdc05280a703c103368c48657019a04ec2fd843b1569033616491890cb60ed43e48729246603742a084ab0d3a2172028c051074a009c06f80d5019a14c42b38cf70a4a0ed206accf3004e2de406a8b8481bf01441d280270d3e165c67980a0815323ec09288fc8143181404d8cef0f4e1ea488687cd0151026e5bc8125171d014604d9189005a009c09280a100a103166c586d31611014632d8b8f035a345c47f8b6b06b20142050c0270786187c34f8123177a17041ae853d0ea2285204dc61f004e1a7c67985c116f2048c1ae87511425017e91984ac804f33cc8c486590cfa1a7c2cb805f018a026c2d280df01e6009c5428c8d0ea20d7405040f3992e2a3c29c84e711561d42013ccf32312196433e869f0b2e017c062809b0b4a037c33a802708f204a45bd40278d3e1694106918900be165c33e865919e60ddc1a880f30ea20d740138479037a17fc0508c9513522f0a050c4e70141037e106867506ee321465c8a8119861d441ae810f06a22ccc013836701be))) (q (ReplayFast.packedGroup 6 0x96351800523a6259c0a5402383a2006200bc003002d006603f80190021002e00082eb0016339a010c3b5009e03ac29285fb02d5001e0038d62803f001c8a2401d800a266200ac00512cd004e0088003000a265a003c67b00210016008820d0112001c0028ce705d600040098db5004e083427680170a16002e52f851519ce012c1758001114e0402003c20d2085001600080131b6a009c10680150a16022c0358005000e002c43f83b50046019c73482111cf9002e035800702a200040098db5004e001400e820d05ba18cc41782da800f007c009806b041a005428580011b6a009c0028c4d0016075c04584dd06da1a1c29e8007080200843d1802303be02444f540078002004c6da80270a7a120434389650a36039c3c74005841a01bc002801f0a7a001a005c001002a009404b81d700d60834009850b01160db4626887f0046077c0208c1d023e002a012c20d0002004c285808b09ba36d401386870bf2024c00f87c71226313429e855f03820efc4f5802387520cf2010c001012e083416e80590566283200ac001002636d4013820d2312196c00a907909da005a00ac013231219740008db5004e083404584e1002e0c2a009c013004a008c106801f017a008429a802903a21524013831d041a2d2c5a483c3002a045c0338077080217dc294808d03b63b4a014c01f002600841068023017a00742cb80110116204418e8b49167e257c0828b4d11ea1a844424027863a2d0a012c20d062e023c02140238c3e08342e0801c80430c745a3401f80260c745a2401b8a16003a00cc001014500562999107090a1a241e184e701c9004e0008011802600644ce801b0022004c00f801d0cea165c2de8ba317322e4423c802116da07445bd8015166e0d440944015803a006c00985970b7a2e8c5cc801f172200845b6801106262d2c01384dd00460eac5ae852908f219dc6288bd911a20052011c01d0b2e008c3b0873b0f52160c17e8b04804700742cb80ab0f3a1ea404385831bda286c59b81d715da2e82010cde3075a04ca00fc013003600441898b4b004e00746da850b16da007c2de8b7b17462e640858ba1026a286a00fc0190026006c008831316960074013850b16da041c6da86750b2e26546ca899b0efa255417e87f88037004c008831b1749005633a87f4802700441898013003e009400a801a803f005400f81650026004400c8121004236d4011898d132626540238dc709021de4359856b1335008e6da81030cea00742de802301c62dfc5b880811739008e1898029005a13740118b3516d629d45c24023862600a401684dd1b6a040c00e85970ad6008c5b28b2d0e6a075c5088751059206744b18b1f0ac603d42fd847316a5008e1d68c3b11390086009801f002a004400e8597004616f40108b69171e15ac1d68c3b01ed008608d83590cea3d4459d8b71193e2e2a00ac0110626004c01080251b6a007c00c8029005a137400a8035132900561898029005a13740128db506b2040c00e85bd002a2de41c08b6a802b00742cb856b002a2dfc5b881611b8d00561ac801501922d9200ac3590cea1a2400a4029804a36d400e87bd16862d042de8b4f01de2d22012cdb5003a142c291800f23121ef45a1865b0b7a12a45a780e116910086008801f06b2004c1898675003a00843de87410b7a1adc5a740218022004c00e8019004a07440108999132a1a1409280b5134100860e8801d0d460c9c2cb85bd005200cc63e8075004204ac01840218042287a012c013003a004401684dd003e0d6433a80230b7a00945ca8063171d00960b88b71020a2e2a011c01f003226644c98105132d007e0088013003e008c01280190cee027445c82fb132200b44cc802f0a1a265442f8125134100be2388019013a004401684dd03a2264c08381b1132d009633b801d0b7a009401482fb11fe23f448280d90152275c0e888f8805300b426e801d0b7a165c01481d1005e026c5ce402f807200bc5ac8b7707560262017c039005e00ec0678b5480770eac0504039972a2dfc08b8b60805300742cb8029172a2e745b88b610ad60192014c01d0b2e00a45c7805d16b500a633a801d0b2e1a1430285e505fa0312012c01d0b7a0c4c3a08b4f08f21a144d381728047007c009867700220c4c00e8db5004616f401288f5169e2d245a1808509da2cfc1d58ca510160442012c01d0026008c2de8db5002200b428581ad11fe241447d80ef11f1008e00c8024803f004c0088019003e008c012c09d035a22e2011c01d0b7a36d418986750b2e00942b58023169e01440718b7f0a162dc408383ad00d100965a481ad11fd008e30286851b6a048c07c835d0d7606340118b29108e212c5a183610656033c37b8cd480471d440d688c2803f004c00883130037007400d85bd003e2d1c5ca8b8f024602fc50b401f803a004c00d85bd00220c4c27f801f16522d3c5a4835101a5007e00e85bd003e282c33a8171143d00860928a12803f00742de86770ea202541ae889317fa00bc2ae879b221a47f45b08b9d016e311200dc0130022006404e8999005a137400d8071234e0d7449081868037004404e80190d0a26341a88675003a165c4d080158c0a0312009c01d0b7e004c01089090111004e0088021003a16fc00981ad00a60c6c5cf8597002a1a8c5108bd301d22dcc07e8ba8802b) (q (ReplayFast.packedGroup 4 0x2400740158006328c0068005000204f402681b502321432005c001001500160068001000a002e003836c8013109c00d40058032002c6da8003000a0c2c370801a800b0064004800b03ca36d40018443002a142c015802510fe1c0c0108005002d002600c800b1b6a000c2a881310012006e94f804c801300640058003230a36d42a881310012005200bc0370225002600c80031b6a002c01580250032000c285855115a6002434b848f003d005600192270279003e098844305de0c32005c0190a2a00041b6802b1b6a0054285800f001604f200ac0010a2a000c00a801900060004015851506da36d400d801722be149c32e82ed0b1600140bb8027009214fc2e0402780060d342e0401b861a0bbc098804c802f006400b8003000200ac012851506da36d449b83cd000a159403980290091005e25e8018801b001c005c00100060052003c007001603c2003c0070011002e41b800a800f339c0008007002e0bac8af804b000600ac27f800b0202007441b818f00b6006c31081c7004d001e00c8ce705d6457c3518697000e0064000800b106e00340da4007894a001a007c00f0886251c255400f8032003c295804480370064285801b0a4600b48c480190a46142c32d865701a100b600c80030d3e0094014cbe50b81009e03d87fd024d) (ReplayFast.packedGroup 1 0x22000c0028001003a0024011808b09ea001c07f819f0025001e0158001000e0db4006830b009a0bbc1b140098016005400680030886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36525 : (runProg 6 (evenMask 217) (s36525,get4 s36525 0) p36525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h22 h27 h28 h36 h46 h54 h63 h64 h76 h80 h91 h94 h100 h104 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36525 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,Z7384,(R u1 Z6 1)⟩,⟨(R Z943 u27 27),(R (R Z5202 u22 22) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1871,(R Z5628 u109 109),Z1871,Z1871⟩,⟨Z2826,Z6708,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4524 u109 109),(R Z7680 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5293 u22 22) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5794 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,(R (R (R Z4961 u27 27) u91 91) u115 115),Z7850,Z450⟩,⟨(R u28 Z1302 28),(R Z5390 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2261 12),Z6006,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3447,Z6893,Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R Z5073 u27 27) u91 91),Z705,Z705⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5479 u27 27) u91 91),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2585 u54 54),Z6392,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3713,(R Z7165 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4192 u22 22),Z7538,(R u65 Z30 65)⟩,⟨Z982,(R (R (R Z5220 u22 22) u27 27) u91 91),Z982,Z982⟩,⟨(R Z1922 u109 109),Z5713,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2884,Z6735,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z308 7),(R Z4651 u114 114),Z7774,(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R Z5318 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R (R Z5818 u109 109) u115 115),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6832,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4985 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5409 u115 115),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6076,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z6924,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5099 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5499 u27 27) u91 91) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2672 36),Z6464,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3761,Z7219,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4303,Z7586,(R u65 Z64 65)⟩,⟨(R Z1017 u92 92),(R (R Z5242 u22 22) u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1972 u104 104),(R Z5740 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4921 u22 22),(R Z7798 u104 104),(R u71 Z330 71)⟩,⟨Z1210,Z5338,Z1210,Z1210⟩,⟨Z2217,(R Z5843 u115 115),Z2217,Z2217⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6857,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5023 u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1485,(R (R Z5433 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u63 Z2417 63),Z6160,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3589,Z7012,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),Z5148,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1768 36),Z5548,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6532,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3806,Z7259,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4348 u27 27) u91 91) u114 114),Z7627,Z141⟩,⟨Z1072,(R Z5273 u22 22),Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R Z5769 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6777,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4942,(R Z7823 u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1232,Z5369,Z1232,Z1232⟩,⟨(R u36 Z2244 36),Z5906,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3376,(R Z6874 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u109 109),(R Z5045 u114 114),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u63 Z1568 63),(R (R Z5461 u27 27) u91 91),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u80 Z2484 80),Z6248,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3653,(R Z7123 u104 104),Z3653,Z3653⟩⟩,⟨⟨Z891,(R (R Z5178 u114 114) u115 115),Z891,Z891⟩,⟨(R u36 Z1826 36),Z5599,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2757,Z6640,Z2757,Z2757⟩,⟨Z3854,(R Z7283 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z7489,(R u1 Z17 1)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z5206 u22 22),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1888,(R Z5633 u115 115),Z1888,Z1888⟩,⟨(R u63 Z2839 63),Z6715,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4562,Z7705,(R Z270 u22 22)⟩,⟨(R u7 Z1135 7),(R (R Z5300 u22 22) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6816,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,Z4966,Z459,Z459⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5394 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2274,Z6020,Z2274,Z2274⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z5081,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5484 u27 27) u91 91) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6416,Z2623,Z2623⟩,⟨Z3722,Z7171,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u22 22),Z7548,(R u65 Z34 65)⟩,⟨(R u28 Z988 28),(R (R Z5227 u22 22) u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1928,(R Z5719 u114 114),Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),Z6740,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4678 u114 114),Z7778,(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5322 u27 27) u91 91) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R (R Z5824 u109 109) u114 114),Z2183,Z2183⟩,⟨(R u126 Z3197 126),Z6836,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4989,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1449,(R (R Z5418 u27 27) u91 91),Z1449,Z1449⟩,⟨(R u126 Z2391 126),Z6100,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z6929,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z798 80),Z5112,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1723 36),(R (R Z5504 u27 27) u91 91),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2677,Z6480,Z2677,Z2677⟩,⟨Z3776,Z7229,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4318 u27 27) u91 91),Z7601,(R u65 Z68 65)⟩,⟨(R Z1022 u92 92),(R Z5258 u22 22),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1976 u104 104),(R Z5745 u115 115),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2947 57),Z6760,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4927 u22 22),Z7804,Z334⟩,⟨Z1219,(R Z5344 u109 109),Z1219,Z1219⟩,⟨Z2224,(R (R Z5853 u114 114) u115 115),Z2224,Z2224⟩,⟨Z3321,Z6861,Z3321,Z3321⟩⟩,⟨⟨Z602,(R (R Z5030 u109 109) u114 114),Z602,Z602⟩,⟨(R Z1497 u94 94),(R (R (R Z5437 u27 27) u91 91) u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6188,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3596,Z7031,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z5152 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u100 100),(R Z5562 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2719,(R Z6584 u104 104),Z2719,Z2719⟩,⟨Z3825,Z7264,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4356 u27 27) u91 91),Z7652,(R Z188 u76 76)⟩,⟨Z1103,(R Z5278 u22 22),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5775 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6798,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4946 u114 114),Z7828,(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),Z5375,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z5942,Z2248,Z2248⟩,⟨Z3385,Z6878,Z3385,Z3385⟩⟩,⟨⟨Z658,Z5052,Z658,Z658⟩,⟨Z1582,(R (R Z5466 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2507,Z6268,Z2507,Z2507⟩,⟨Z3663,Z7139,Z3663,Z3663⟩⟩,⟨⟨Z902,(R Z5183 u115 115),Z902,Z902⟩,⟨(R u36 Z1830 36),Z5604,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2767,(R Z6656 u104 104),Z2767,Z2767⟩,⟨Z3861,Z7287,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,Z7499,(R u65 Z21 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5212 u22 22) u27 27) u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1897,(R Z5639 u114 114),Z1897,Z1897⟩,⟨Z2855,Z6720,Z2855,Z2855⟩⟩,⟨⟨Z293,Z4579,(R Z7718 u104 104),Z293⟩,⟨(R u7 Z1143 7),(R (R Z5305 u22 22) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R Z5804 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u28 Z3081 28),Z6821,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z473,(R Z4973 u114 114),Z473,Z473⟩,⟨(R u28 Z1405 28),Z5399,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6032,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3500,Z6908,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5091 u27 27) u91 91),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5489 u27 27) u91 91) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6428,Z2634,Z2634⟩,⟨Z3738,Z7181,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4269,Z7562,(R u1 Z38 1)⟩,⟨Z1000,(R Z5231 u22 22),Z1000,Z1000⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5727 u109 109) u115 115),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2911,Z6744,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z321 71),(R Z4700 u115 115),Z7784,(R u71 Z321 71)⟩,⟨Z1182,Z5327,Z1182,Z1182⟩,⟨Z2188,(R (R Z5829 u109 109) u115 115),Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6849,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5013 u109 109),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1458,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1458,Z1458⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3563,Z6965,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5125,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1743,(R Z5513 u109 109),Z1743,Z1743⟩,⟨Z2681,Z6500,Z2681,Z2681⟩,⟨Z3783,Z7234,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4328 u27 27) u91 91),Z7612,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u22 22),(R (R Z5263 u22 22) u115 115),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u7 Z1986 7),Z5754,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6767,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4932 u22 22) u115 115),(R Z7810 u104 104),(R u7 Z340 7)⟩,⟨Z1223,Z5348,Z1223,Z1223⟩,⟨Z2236,(R Z5858 u114 114),Z2236,Z2236⟩,⟨Z3328,Z6865,Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z5036 u114 114),Z620,Z620⟩,⟨(R u62 Z1507 62),(R (R Z5441 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2452 u127 127),Z6208,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3610,Z7049,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),Z5163,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u115 115),(R Z5573 u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6596,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3829,Z7268,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4362 u27 27) u91 91),Z7660,(R (R Z192 u76 76) u100 100)⟩,⟨Z1109,(R Z5283 u22 22),Z1109,Z1109⟩,⟨(R u36 Z2041 36),(R Z5780 u115 115),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6802,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4950,(R Z7834 u104 104),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5379,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2253 36),Z5968,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3415,Z6883,Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5062 u22 22),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R Z1603 u127 127),(R (R Z5470 u27 27) u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2525 57),Z6284,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3675,Z7149,Z3675,Z3675⟩⟩,⟨⟨(R Z912 u114 114),Z5190,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1834 36),Z5613,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2800 126),Z6672,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3868,Z7314,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,Z7516,(R u65 Z26 65)⟩,⟨Z976,(R (R (R (R Z5216 u22 22) u27 27) u91 91) u114 114),Z976,Z976⟩,⟨Z1909,Z5648,Z1909,Z1909⟩,⟨(R Z2875 u127 127),Z6725,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z297,Z4614,Z7769,Z297⟩,⟨(R u7 Z1149 7),(R (R Z5313 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),Z5811,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6825,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z485,Z4981,Z485,Z485⟩,⟨(R u28 Z1409 28),(R Z5404 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2313,Z6052,Z2313,Z2313⟩,⟨Z3506,Z6913,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5095 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5494 u27 27) u91 91) u114 114) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6444,Z2667,Z2667⟩,⟨Z3756,Z7209,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4278,Z7572,(R u1 Z43 1)⟩,⟨Z1008,(R Z5237 u22 22),Z1008,Z1008⟩,⟨Z1959,(R Z5733 u115 115),Z1959,Z1959⟩,⟨(R (R Z2928 u104 104) u128 128),Z6751,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4906 u27 27) u91 91),(R Z7790 u104 104),(R u71 Z326 71)⟩,⟨(R Z1204 u22 22),Z5333,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2207,(R (R Z5838 u114 114) u115 115),Z2207,Z2207⟩,⟨(R u63 Z3231 63),Z6853,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5018,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1469 u61 61),(R (R Z5427 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),Z6144,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3581,(R Z6987 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5141,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5538,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2685 36),(R Z6516 u104 104),(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3789,Z7244,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4335 u27 27) u91 91),Z7619,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R (R Z5269 u22 22) u109 109),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R (R Z5762 u109 109) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6772,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4937 u27 27) u91 91),Z7817,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1228,(R Z5365 u109 109),Z1228,Z1228⟩,⟨Z2240,(R Z5866 u115 115),Z2240,Z2240⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨Z637,Z5040,Z637,Z637⟩,⟨(R u62 Z1519 62),(R (R Z5457 u27 27) u91 91),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6224,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3620,Z7101,Z3620,Z3620⟩⟩,⟨⟨Z879,(R Z5169 u109 109),Z879,Z879⟩,⟨(R u36 Z1822 36),(R Z5579 u115 115),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2746,Z6620,Z2746,Z2746⟩,⟨Z3835,Z7274,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4407,Z7667,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5288 u22 22) u109 109),Z1121,Z1121⟩,⟨(R u36 Z2047 36),Z5786,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6806,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4956 u27 27) u91 91),(R Z7844 u104 104),(R u65 Z428 65)⟩,⟨(R u28 Z1289 28),(R Z5384 u114 114),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z5988,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5067 u22 22) u114 114),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u28 Z1607 28),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2563,Z6356,Z2563,Z2563⟩,⟨Z3707,Z7154,Z3707,Z3707⟩⟩,⟨⟨(R Z916 u114 114),(R Z5197 u22 22),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1838 36),(R Z5619 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2813 126),(R Z6688 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3876,Z7364,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7385,(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R (R Z5203 u22 22) u115 115),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1876,(R Z5629 u109 109),Z1876,Z1876⟩,⟨(R u63 Z2827 63),Z6712,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z247,(R Z4530 u114 114),Z7683,Z247⟩,⟨(R Z1128 u94 94),(R Z5294 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5796 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z6813 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4962 u27 27) u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1305,(R (R Z5391 u109 109) u114 114),Z1305,Z1305⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6008,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3449,Z6894,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),Z5075,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2586 u54 54),Z6400,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3715,(R Z7166 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4194 u22 22) u27 27) u91 91),Z7539,(R u65 Z31 65)⟩,⟨(R u28 Z984 28),(R Z5222 u22 22),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1923 u109 109),Z5714,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2885,Z6736,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z313 7),Z4663,Z7775,(R u7 Z313 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R Z5819 u109 109),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6833,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4986 u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5410 u115 115),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z6925,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5100 u27 27) u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1706,(R (R (R Z5500 u27 27) u91 91) u115 115),Z1706,Z1706⟩,⟨(R u36 Z2674 36),Z6468,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3762,Z7221,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4307,Z7587,(R u65 Z65 65)⟩,⟨(R Z1018 u92 92),(R Z5243 u22 22),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1973 u104 104),(R Z5741 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4922 u22 22) u27 27) u91 91),Z7799,(R u71 Z331 71)⟩,⟨Z1212,Z5341,Z1212,Z1212⟩,⟨Z2220,(R Z5844 u115 115),Z2220,Z2220⟩,⟨Z3318,(R Z6858 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5025,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1487,(R (R Z5434 u27 27) u91 91),Z1487,Z1487⟩,⟨Z2423,Z6168,Z2423,Z2423⟩,⟨Z3591,(R Z7022 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z5149 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1773 36),(R Z5554 u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6572,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3808,Z7261,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z4350 u27 27) u91 91) u115 115),Z7628,(R u36 (R u12 Z159 12) 36)⟩,⟨Z1073,(R Z5274 u22 22),Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z5770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6793,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4943,(R Z7824 u104 104),Z387⟩,⟨Z1233,Z5370,Z1233,Z1233⟩,⟨Z2245,Z5910,Z2245,Z2245⟩,⟨Z3378,(R Z6875 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u109 109),(R Z5047 u115 115),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u63 Z1569 63),(R (R Z5462 u27 27) u91 91),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2487 80),Z6252,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3654,Z7124,Z3654,Z3654⟩⟩,⟨⟨Z892,(R Z5179 u114 114),Z892,Z892⟩,⟨(R u36 Z1827 36),(R Z5600 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2758,Z6644,Z2758,Z2758⟩,⟨Z3858,(R Z7284 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z7490,(R u1 Z18 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R (R Z5208 u22 22) u27 27) u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1893,Z5634,Z1893,Z1893⟩,⟨(R u63 Z2840 63),Z6717,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4566 u114 114),(R Z7707 u104 104),(R Z271 u22 22)⟩,⟨(R u7 Z1137 7),(R (R Z5301 u22 22) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6817,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z460,Z4968,Z460,Z460⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5395 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2280,Z6024,Z2280,Z2280⟩,⟨Z3491,Z6898,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),Z5086,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5485 u27 27) u91 91) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z6420,Z2625,Z2625⟩,⟨Z3733,Z7172,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4246 u22 22),(R Z7552 u104 104),Z35⟩,⟨(R u28 Z990 28),(R Z5228 u22 22),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1931,Z5721,Z1931,Z1931⟩,⟨(R (R Z2904 u54 54) u64 64),Z6741,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4682 u114 114),Z7780,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5323 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R (R Z5825 u109 109) u114 114),Z2185,Z2185⟩,⟨(R u126 Z3198 126),Z6837,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z5007 u115 115),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1450,(R (R Z5420 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u126 Z2393 126),Z6104,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6931,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z799 80),(R Z5119 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1724 36),(R (R Z5506 u27 27) u91 91),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2678 36),Z6484,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3778,Z7230,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4319 u27 27) u91 91),Z7605,(R u65 Z69 65)⟩,⟨Z1023,(R Z5259 u22 22),Z1023,Z1023⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),Z6761,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4929 u22 22) u109 109),Z7806,(R u7 Z335 7)⟩,⟨Z1220,Z5345,Z1220,Z1220⟩,⟨Z2232,(R (R Z5854 u114 114) u115 115),Z2232,Z2232⟩,⟨Z3322,Z6862,Z3322,Z3322⟩⟩,⟨⟨Z606,(R Z5032 u109 109),Z606,Z606⟩,⟨(R Z1498 u94 94),(R (R (R Z5438 u27 27) u91 91) u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2449 u109 109),Z6192,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3603,Z7044,Z3603,Z3603⟩⟩,⟨⟨(R u65 Z847 65),Z5155,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5563 u109 109),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2731,Z6585,Z2731,Z2731⟩,⟨Z3826,Z7265,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4358 u27 27) u91 91),Z7654,(R (R Z189 u76 76) u100 100)⟩,⟨Z1105,(R (R Z5280 u22 22) u115 115),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5776 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z6799,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4947 u115 115),Z7829,(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),(R Z5376 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2249 12),Z5956,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3386,Z6879,Z3386,Z3386⟩⟩,⟨⟨Z660,Z5054,Z660,Z660⟩,⟨(R Z1600 u91 91),(R (R (R Z5467 u27 27) u91 91) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2509 57),Z6272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z7145,Z3668,Z3668⟩⟩,⟨⟨Z904,(R Z5184 u115 115),Z904,Z904⟩,⟨(R u36 Z1831 36),Z5605,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2769,Z6660,Z2769,Z2769⟩,⟨Z3862,Z7288,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,Z7500,(R u65 Z22 65)⟩,⟨Z973,(R (R (R Z5213 u22 22) u27 27) u91 91),Z973,Z973⟩,⟨Z1898,(R Z5641 u114 114),Z1898,Z1898⟩,⟨(R (R Z2872 u115 115) u127 127),Z6722,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨Z294,Z4594,Z7720,Z294⟩,⟨(R u7 Z1145 7),(R Z5307 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),(R Z5805 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u28 Z3091 28),Z6822,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z476,Z4975,Z476,Z476⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5400,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6036,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3501,Z6909,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5092 u27 27) u91 91),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5490 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6432 u104 104),Z2635,Z2635⟩,⟨Z3739,Z7182,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4271,Z7564,(R u1 Z40 1)⟩,⟨Z1002,(R Z5232 u22 22),Z1002,Z1002⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5728 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2917,Z6745,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z322 71),Z4711,Z7785,(R u71 Z322 71)⟩,⟨Z1200,Z5329,Z1200,Z1200⟩,⟨Z2189,(R Z5832 u109 109),Z2189,Z2189⟩,⟨(R u63 Z3228 63),Z6850,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5014,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1459,(R (R Z5424 u27 27) u91 91),Z1459,Z1459⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,⟨Z3566,(R Z6966 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5138,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1756,Z5517,Z1756,Z1756⟩,⟨(R u36 Z2682 36),Z6504,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3784,Z7240,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4330 u27 27) u91 91),(R Z7613 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5264 u22 22),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5755 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6768,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4933 u22 22),(R Z7811 u104 104),(R u7 Z341 7)⟩,⟨Z1224,Z5350,Z1224,Z1224⟩,⟨Z2237,(R Z5860 u114 114),Z2237,Z2237⟩,⟨Z3331,Z6866,Z3331,Z3331⟩⟩,⟨⟨Z621,(R Z5037 u115 115),Z621,Z621⟩,⟨(R u62 Z1510 62),(R (R Z5454 u27 27) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6212,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3611,Z7062,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5166 u109 109) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1819 36),(R Z5574 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6600,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,Z7269,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4363 u27 27) u91 91),Z7661,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5285 u22 22) u109 109),Z1114,Z1114⟩,⟨(R u36 Z2042 36),(R Z5781 u115 115),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6803,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4952 u27 27) u91 91),(R Z7836 u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z5976,Z2254,Z2254⟩,⟨Z3422,Z6884,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z679 80),(R Z5063 u22 22),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5471 u27 27) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2550 121),Z6288,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3677,Z7150,Z3677,Z3677⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5193 u22 22) u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1835 36),Z5614,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2806 126),(R Z6676 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3873,Z7326,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u27 27) u91 91),Z7518,(R u65 Z27 65)⟩,⟨(R u28 Z978 28),(R (R (R (R Z5217 u22 22) u27 27) u91 91) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1919 u109 109),Z5710,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z6726 u104 104),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4627 u109 109) u114 114),Z7770,Z298⟩,⟨(R u71 Z1158 71),(R (R Z5314 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2163,Z5812,Z2163,Z2163⟩,⟨(R (R Z3120 u92 92) u128 128),Z6827,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z486,Z4982,Z486,Z486⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5405 u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6056,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5495 u27 27) u91 91) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z6448,Z2668,Z2668⟩,⟨Z3758,Z7215,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4291 u114 114),Z7576,(R u1 Z44 1)⟩,⟨Z1009,(R (R Z5239 u22 22) u109 109),Z1009,Z1009⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R (R Z2929 u104 104) u128 128),Z6752,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4908,Z7792,(R u71 Z327 71)⟩,⟨(R Z1205 u22 22),(R Z5334 u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2210,(R Z5839 u114 114),Z2210,Z2210⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6854,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z5019,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1470 u61 61),(R (R Z5428 u27 27) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2411 63),Z6146,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3583,Z7001,Z3583,Z3583⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5142 u114 114),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5540,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u36 Z2686 36),Z6520,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3801,Z7247,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4340 u27 27) u91 91) u109 109),Z7621,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R Z5270 u22 22),Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R Z5764 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6773,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4938,(R Z7818 u104 104),(R u71 Z363 71)⟩,⟨Z1229,Z5366,Z1229,Z1229⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨Z3372,Z6871,Z3372,Z3372⟩⟩,⟨⟨Z646,(R (R Z5042 u114 114) u115 115),Z646,Z646⟩,⟨(R Z1521 u22 22),(R (R (R Z5458 u27 27) u91 91) u114 114),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6232,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3644,Z7107,Z3644,Z3644⟩⟩,⟨⟨Z884,(R Z5170 u109 109),Z884,Z884⟩,⟨(R u36 Z1823 36),Z5581,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2748,Z6628,Z2748,Z2748⟩,⟨Z3837,Z7275,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4408,(R Z7668 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5289 u22 22) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2048 36),(R (R Z5790 u109 109) u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6807,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4957 u27 27) u91 91),(R Z7846 u104 104),(R u65 Z430 65)⟩,⟨Z1294,Z5386,Z1294,Z1294⟩,⟨(R u12 Z2258 12),Z5996,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3441,Z6889,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5068 u22 22) u115 115),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1608,(R (R (R Z5476 u27 27) u91 91) u115 115),Z1608,Z1608⟩,⟨(R Z2581 u54 54),Z6368,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3708,Z7156,Z3708,Z3708⟩⟩,⟨⟨(R Z938 u27 27),(R Z5198 u22 22),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u36 Z1839 36),(R Z5625 u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2818 126),Z6692,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,Z7367,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R Z7390 u104 104),(R u1 Z15 1)⟩,⟨(R Z966 u115 115),(R Z5204 u22 22),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1879,(R Z5630 u109 109),Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z6713,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4546,Z7697,(R Z268 u22 22)⟩,⟨Z1129,(R (R (R Z5298 u22 22) u114 114) u115 115),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5797 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6814,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4963 u27 27) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1313,(R (R Z5392 u109 109) u115 115),Z1313,Z1313⟩,⟨Z2269,(R Z6012 u104 104),Z2269,Z2269⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),Z5077,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2619,Z6404,Z2619,Z2619⟩,⟨Z3716,Z7167,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4196 u22 22) u27 27) u91 91),(R Z7541 u104 104),(R u65 Z32 65)⟩,⟨(R u28 Z985 28),(R Z5224 u22 22),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2888,Z6737,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z314 7),Z4667,Z7776,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R (R Z5320 u27 27) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z5820 u109 109),Z2177,Z2177⟩,⟨(R u62 Z3190 62),(R Z6834 u104 104),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z491,Z4987,Z491,Z491⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5412,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R u126 Z2388 126),(R Z6084 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,Z6926,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z788 80),(R Z5109 u114 114),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,(R (R (R Z5501 u27 27) u91 91) u115 115),Z1712,Z1712⟩,⟨Z2675,Z6472,Z2675,Z2675⟩,⟨Z3763,(R Z7222 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4313 u27 27) u91 91),Z7597,(R u65 Z66 65)⟩,⟨(R Z1020 u92 92),(R Z5244 u22 22),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1974 u104 104),(R Z5743 u115 115),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2945 57),Z6758,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4923 u22 22),Z7800,(R u71 Z332 71)⟩,⟨Z1213,Z5342,Z1213,Z1213⟩,⟨Z2222,Z5847,Z2222,Z2222⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5027,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1495 u94 94),(R (R (R Z5435 u27 27) u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2432,Z6172,Z2432,Z2432⟩,⟨Z3594,Z7026,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),Z5150,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R (R Z5560 u109 109) u114 114),Z1791,Z1791⟩,⟨(R (R Z2717 u100 100) u115 115),Z6576,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3823,Z7262,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4352 u27 27) u91 91) u115 115),Z7632,(R u36 Z160 36)⟩,⟨Z1074,(R Z5275 u22 22),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6794,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4944 u109 109),(R Z7825 u104 104),(R u1 Z392 1)⟩,⟨Z1234,Z5371,Z1234,Z1234⟩,⟨(R u12 Z2246 12),Z5918,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3382,(R Z6876 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z5048 u115 115),Z652,Z652⟩,⟨(R Z1574 u27 27),(R (R Z5464 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u80 Z2493 80),Z6260,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3656,Z7127,Z3656,Z3656⟩⟩,⟨⟨Z895,(R Z5180 u114 114),Z895,Z895⟩,⟨(R u36 Z1828 36),Z5601,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2761,Z6648,Z2761,Z2761⟩,⟨Z3859,(R Z7285 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,Z7495,(R u65 Z19 65)⟩,⟨Z970,(R (R (R Z5209 u22 22) u27 27) u91 91),Z970,Z970⟩,⟨Z1894,Z5636,Z1894,Z1894⟩,⟨Z2848,Z6718,Z2848,Z2848⟩⟩,⟨⟨Z288,(R Z4570 u115 115),Z7708,Z288⟩,⟨(R u7 Z1139 7),(R (R Z5303 u22 22) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R (R Z5802 u114 114) u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3069 u91 91) u115 115) u127 127),Z6818,(R (R (R Z3069 u91 91) u115 115) u127 127),(R (R (R Z3069 u91 91) u115 115) u127 127)⟩⟩,⟨⟨Z465,Z4969,Z465,Z465⟩,⟨(R Z1339 u94 94),(R Z5397 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6028,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3493,Z6899,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5088 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1677 1),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2630,Z6424,Z2630,Z2630⟩,⟨Z3735,Z7179,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4254 u27 27) u91 91),Z7554,(R u1 Z36 1)⟩,⟨Z997,(R (R Z5229 u22 22) u114 114),Z997,Z997⟩,⟨Z1937,(R Z5725 u109 109),Z1937,Z1937⟩,⟨Z2905,Z6742,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z319 71),(R Z4683 u114 114),Z7781,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5324 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R (R Z5826 u109 109) u114 114),Z2186,Z2186⟩,⟨(R u126 Z3204 126),Z6838,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5008,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1453,(R (R Z5421 u27 27) u91 91),Z1453,Z1453⟩,⟨(R u126 Z2394 126),Z6108,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z800 80),Z5120,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1726 36),Z5510,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2679,Z6488,Z2679,Z2679⟩,⟨Z3780,Z7232,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4320 u27 27) u91 91),(R Z7607 u104 104),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R (R Z5260 u22 22) u109 109),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1981 7),Z5750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6762,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4930 u22 22),(R Z7808 u104 104),(R u7 Z337 7)⟩,⟨Z1221,(R Z5346 u114 114),Z1221,Z1221⟩,⟨Z2233,(R (R Z5855 u114 114) u115 115),Z2233,Z2233⟩,⟨Z3323,Z6863,Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z5033 u109 109),Z609,Z609⟩,⟨Z1499,(R (R Z5439 u27 27) u91 91),Z1499,Z1499⟩,⟨(R (R Z2450 u109 109) u127 127),Z6200,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3608,Z7046,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z849 65),Z5158,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5564 u109 109),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,⟨Z3827,Z7266,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4360 u27 27) u91 91),Z7658,(R Z190 u100 100)⟩,⟨Z1106,(R Z5281 u22 22),Z1106,Z1106⟩,⟨(R Z2024 u104 104),(R Z5777 u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,Z6800,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z415 65),Z4948,Z7830,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5377 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z5960,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3388,Z6880,Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z5058 u22 22) u27 27) u91 91),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5468 u27 27) u91 91) u115 115),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6276 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7147 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z907,(R Z5185 u115 115),Z907,Z907⟩,⟨(R u36 Z1832 36),Z5606,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2770,Z6664,Z2770,Z2770⟩,⟨Z3863,Z7289,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,Z7506,(R u65 Z23 65)⟩,⟨Z974,(R (R (R (R Z5214 u22 22) u27 27) u91 91) u109 109),Z974,Z974⟩,⟨Z1900,(R Z5644 u115 115),Z1900,Z1900⟩,⟨(R (R Z2873 u115 115) u127 127),Z6723,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨Z295,(R Z4598 u114 114),(R Z7723 u104 104),Z295⟩,⟨(R u7 Z1146 7),(R Z5308 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,(R Z5807 u115 115),Z2160,Z2160⟩,⟨(R Z3092 u64 64),Z6823,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z483,Z4976,Z483,Z483⟩,⟨(R u28 Z1407 28),Z5401,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2306,Z6040,Z2306,Z2306⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5093 u27 27) u91 91),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5491 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2637,Z6436,Z2637,Z2637⟩,⟨Z3741,Z7185,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4273,Z7565,(R u1 Z41 1)⟩,⟨Z1003,(R Z5233 u22 22),Z1003,Z1003⟩,⟨Z1955,(R Z5730 u109 109),Z1955,Z1955⟩,⟨(R (R Z2925 u104 104) u128 128),Z6746,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4722,(R Z7787 u104 104),(R u71 Z324 71)⟩,⟨Z1201,Z5330,Z1201,Z1201⟩,⟨Z2194,(R Z5833 u109 109),Z2194,Z2194⟩,⟨(R u63 Z3229 63),(R Z6851 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5015 u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1461,Z1461⟩,⟨(R u63 Z2404 63),Z6128,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5139,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5519,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u36 Z2683 36),Z6508,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3786,Z7242,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4333 u27 27) u91 91),Z7614,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5266 u22 22),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6770,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4934 u22 22),Z7813,(R u7 Z344 7)⟩,⟨Z1225,Z5363,Z1225,Z1225⟩,⟨Z2238,(R Z5863 u115 115),Z2238,Z2238⟩,⟨Z3335,Z6867,Z3335,Z3335⟩⟩,⟨⟨Z623,Z5038,Z623,Z623⟩,⟨(R u62 Z1513 62),(R (R Z5455 u27 27) u91 91),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2454,(R Z6216 u104 104),Z2454,Z2454⟩,⟨Z3613,Z7089,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5167 u109 109) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1820 36),(R Z5577 u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6604,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3831,Z7270,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4392 u109 109),(R Z7662 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R (R Z5286 u22 22) u109 109) u114 114),Z1115,Z1115⟩,⟨(R u36 Z2043 36),Z5783,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6804,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4953 u27 27) u91 91),Z7841,(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R Z5382 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u12 Z2255 12),Z5980,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3425,Z6885,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5065 u22 22) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5473 u27 27) u91 91) u109 109),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2551 121),Z6292,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7151,Z3689,Z3689⟩⟩,⟨⟨(R Z914 u114 114),(R Z5194 u22 22),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1836 36),Z5615,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2807 126),(R Z6680 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3874,Z7337,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4172 u115 115),Z7531,(R u65 Z28 65)⟩,⟨(R u28 Z979 28),(R (R (R Z5218 u22 22) u27 27) u91 91),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1920,(R Z5711 u114 114),Z1920,Z1920⟩,⟨(R (R Z2877 u115 115) u127 127),Z6731,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4635 u109 109),(R Z7771 u104 104),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5316 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z5814,Z2166,Z2166⟩,⟨(R Z3121 u92 92),Z6828,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4983 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5406 u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6060,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z6921,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5097 u27 27) u91 91) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u36 Z2669 36),Z6452,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3759,Z7216,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4298,Z7582,(R u65 Z62 65)⟩,⟨Z1012,(R Z5240 u22 22),Z1012,Z1012⟩,⟨Z1969,(R (R Z5738 u114 114) u115 115),Z1969,Z1969⟩,⟨(R (R Z2930 u104 104) u128 128),Z6753,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4915 u114 114),Z7793,(R u71 Z328 71)⟩,⟨Z1207,Z5336,Z1207,Z1207⟩,⟨Z2212,(R Z5840 u114 114),Z2212,Z2212⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6855,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5021 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R Z1472 u61 61),(R (R Z5429 u27 27) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),Z6148,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3585,Z7003,Z3585,Z3585⟩⟩,⟨⟨Z811,Z5144,Z811,Z811⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5545 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2710,Z6524,Z2710,Z2710⟩,⟨Z3803,Z7257,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4342 u27 27) u91 91),(R Z7623 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R (R Z5271 u22 22) u114 114),Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z5766 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6774 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4939,Z7820,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1230,(R Z5367 u114 114),Z1230,Z1230⟩,⟨Z2242,Z5890,Z2242,Z2242⟩,⟨Z3373,Z6872,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R Z5043 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1553,(R (R (R Z5459 u27 27) u91 91) u115 115),Z1553,Z1553⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6240,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3645,Z7112,Z3645,Z3645⟩⟩,⟨⟨(R Z885 u22 22),Z5175,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u36 Z1824 36),Z5582,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2749,Z6632,Z2749,Z2749⟩,⟨Z3839,Z7276,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4445 u114 114),(R Z7673 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5290 u22 22) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,(R Z5792 u109 109),Z2054,Z2054⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4959 u27 27) u91 91),(R Z7847 u104 104),(R u65 Z431 65)⟩,⟨(R u28 Z1299 28),Z5387,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2259 36),Z6000,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3443,Z6890,Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z5069 u22 22),Z696,Z696⟩,⟨(R u28 Z1611 28),(R (R Z5477 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2582 u54 54),Z6376,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3710,(R Z7158 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z940,(R (R Z5200 u22 22) u109 109),Z940,Z940⟩,⟨(R u36 Z1842 36),(R (R Z5626 u109 109) u114 114),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2821 u114 114),Z6700,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3878,Z7377,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7393,(R u1 Z16 1)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z5205 u22 22),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1885,(R Z5632 u114 114),Z1885,Z1885⟩,⟨(R u63 Z2836 63),Z6714,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z269,Z4548,Z7699,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5299 u22 22) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z5798,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6815,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4964 u27 27) u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1322,(R Z5393 u109 109),Z1322,Z1322⟩,⟨Z2271,Z6016,Z2271,Z2271⟩,⟨Z3454,(R Z6896 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R Z5080 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),Z1659,Z1659⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,⟨Z3719,Z7169,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4201 u22 22),(R Z7547 u104 104),(R u65 Z33 65)⟩,⟨(R u28 Z987 28),(R Z5225 u22 22),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,(R Z5717 u109 109),Z1925,Z1925⟩,⟨(R (R Z2899 u54 54) u64 64),Z6739,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4674 u114 114) u115 115),(R Z7777 u104 104),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5321 u27 27) u91 91) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R (R (R Z5823 u109 109) u114 114) u115 115),Z2180,Z2180⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6835,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4988,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1447,Z5413,Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6092,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z6927 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z794 80),Z5111,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1720,(R (R Z5503 u27 27) u91 91),Z1720,Z1720⟩,⟨(R u36 Z2676 36),(R Z6476 u104 104),(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3775,Z7227,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4317 u27 27) u91 91),Z7599,(R u65 Z67 65)⟩,⟨(R Z1021 u92 92),(R Z5245 u22 22),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1975,(R Z5744 u115 115),Z1975,Z1975⟩,⟨(R u57 Z2946 57),(R Z6759 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4924 u22 22),Z7801,(R u71 Z333 71)⟩,⟨Z1217,Z5343,Z1217,Z1217⟩,⟨Z2223,Z5848,Z2223,Z2223⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩,⟨⟨Z599,(R Z5029 u109 109),Z599,Z599⟩,⟨(R Z1496 u94 94),(R (R Z5436 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2434,Z6184,Z2434,Z2434⟩,⟨Z3595,(R Z7030 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R Z5151 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,(R (R Z5561 u109 109) u115 115),Z1802,Z1802⟩,⟨(R (R Z2718 u100 100) u114 114),Z6580,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3824,Z7263,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4354 u27 27) u91 91),Z7637,(R u36 (R u12 Z161 12) 36)⟩,⟨Z1075,(R (R Z5277 u22 22) u109 109),Z1075,Z1075⟩,⟨(R u71 Z2021 71),(R (R Z5774 u114 114) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6795,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4945,Z7827,(R u1 Z398 1)⟩,⟨Z1235,(R Z5374 u109 109),Z1235,Z1235⟩,⟨(R u36 Z2247 36),Z5930,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3384,(R Z6877 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z657,Z5051,Z657,Z657⟩,⟨Z1581,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1581,Z1581⟩,⟨(R (R Z2501 u104 104) u128 128),Z6264,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3658,Z7137,Z3658,Z3658⟩⟩,⟨⟨Z901,(R Z5181 u114 114),Z901,Z901⟩,⟨(R u36 Z1829 36),(R Z5602 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2766,Z6652,Z2766,Z2766⟩,⟨Z3860,(R Z7286 u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4058,Z7498,(R u65 Z20 65)⟩,⟨Z971,(R (R (R Z5211 u22 22) u27 27) u91 91),Z971,Z971⟩,⟨Z1895,(R (R Z5638 u114 114) u115 115),Z1895,Z1895⟩,⟨Z2854,Z6719,Z2854,Z2854⟩⟩,⟨⟨Z289,Z4575,(R Z7713 u104 104),Z289⟩,⟨(R u7 Z1141 7),(R (R Z5304 u22 22) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u109 109),(R Z5803 u114 114),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨Z472,Z4972,Z472,Z472⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5398 u115 115),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6030,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5089 u27 27) u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1678 1),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,Z6426,Z2632,Z2632⟩,⟨Z3737,Z7180,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4263,(R Z7557 u104 104),(R u1 Z37 1)⟩,⟨Z999,(R (R Z5230 u22 22) u115 115),Z999,Z999⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5726 u109 109) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2908,(R Z6743 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z320 71),(R Z4694 u115 115),Z7783,(R u71 Z320 71)⟩,⟨Z1177,(R (R Z5325 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2187,(R (R Z5828 u109 109) u115 115),Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z6848,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z541 u76 76),Z5010,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1455,(R (R Z5422 u27 27) u91 91),Z1455,Z1455⟩,⟨(R Z2396 u109 109),Z6116,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3551,Z6963,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z804 80),(R Z5121 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1729,Z5511,Z1729,Z1729⟩,⟨(R u36 Z2680 36),Z6492,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3782,(R Z7233 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4326 u27 27) u91 91),Z7608,(R u65 Z71 65)⟩,⟨(R Z1046 u22 22),(R (R Z5262 u22 22) u114 114),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1984 7),(R Z5753 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6763,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4931 u22 22) u114 114),(R Z7809 u104 104),(R u7 Z338 7)⟩,⟨Z1222,(R Z5347 u115 115),Z1222,Z1222⟩,⟨Z2235,(R Z5857 u114 114),Z2235,Z2235⟩,⟨Z3326,(R Z6864 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z5034 u109 109),Z615,Z615⟩,⟨(R u62 Z1504 62),(R (R Z5440 u27 27) u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6204,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3609,(R Z7048 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R Z5159 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5572 u114 114) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2738,Z6592,Z2738,Z2738⟩,⟨Z3828,(R Z7267 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4361 u27 27) u91 91),Z7659,(R (R Z191 u76 76) u100 100)⟩,⟨Z1108,(R Z5282 u22 22),Z1108,Z1108⟩,⟨Z2033,(R Z5779 u115 115),Z2033,Z2033⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6801 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4949,Z7831,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5378,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2252 12),Z5964,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3390,Z6881,Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),(R Z5059 u22 22),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5469 u27 27) u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6280,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,Z7148,Z3672,Z3672⟩⟩,⟨⟨Z911,Z5187,Z911,Z911⟩,⟨(R u36 Z1833 36),(R Z5611 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2771,Z6668,Z2771,Z2771⟩,⟨Z3866,Z7291,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,Z7514,(R u65 Z25 65)⟩,⟨(R u28 Z975 28),(R (R (R Z5215 u22 22) u27 27) u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1903,Z5647,Z1903,Z1903⟩,⟨(R Z2874 u115 115),Z6724,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z296,(R Z4603 u115 115),Z7728,Z296⟩,⟨(R u7 Z1148 7),(R Z5310 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z5808 u115 115),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3105,(R Z6824 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z484,Z4980,Z484,Z484⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5403 u114 114) u115 115),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3505,(R Z6912 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5492 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,Z6440,Z2666,Z2666⟩,⟨Z3752,Z7206,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4274,Z7567,(R u1 Z42 1)⟩,⟨Z1006,(R Z5236 u22 22),Z1006,Z1006⟩,⟨Z1957,(R Z5732 u114 114),Z1957,Z1957⟩,⟨(R Z2926 u128 128),Z6748,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4904 u22 22),(R Z7789 u104 104),(R u71 Z325 71)⟩,⟨(R Z1203 u22 22),(R Z5332 u109 109),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2198,(R Z5835 u109 109),Z2198,Z2198⟩,⟨(R u63 Z3230 63),Z6852,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5017,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1464,(R (R (R Z5426 u27 27) u91 91) u115 115),Z1464,Z1464⟩,⟨Z2405,Z6136,Z2405,Z2405⟩,⟨Z3570,Z6986,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z808 80),(R Z5140 u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1760 u100 100),(R Z5534 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2684,Z6512,Z2684,Z2684⟩,⟨Z3787,(R Z7243 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4334 u27 27) u91 91),(R Z7618 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5268 u22 22),Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z5759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6771,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4935 u22 22),Z7816,(R u71 Z361 71)⟩,⟨Z1226,Z5364,Z1226,Z1226⟩,⟨Z2239,(R Z5864 u115 115),Z2239,Z2239⟩,⟨Z3337,(R Z6869 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z625,Z5039,Z625,Z625⟩,⟨(R u62 Z1516 62),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6220,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7091,Z3619,Z3619⟩⟩,⟨⟨Z864,(R Z5168 u109 109),Z864,Z864⟩,⟨(R u36 Z1821 36),(R Z5578 u115 115),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6612 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R Z7273 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4405,Z7665,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R (R Z5287 u22 22) u109 109) u115 115),Z1118,Z1118⟩,⟨Z2044,Z5784,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6805,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4955 u27 27) u91 91),(R Z7843 u104 104),(R u65 Z427 65)⟩,⟨Z1288,Z5383,Z1288,Z1288⟩,⟨(R u36 Z2256 36),Z5984,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z689 80),(R Z5066 u22 22),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1606,(R (R Z5474 u27 27) u91 91),Z1606,Z1606⟩,⟨(R (R Z2556 u114 114) u115 115),Z6352,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3696,(R Z7153 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R Z915 u114 114),(R Z5195 u22 22),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1837 36),(R Z5617 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2812 126),(R Z6684 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,Z7347,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4180,Z7533,(R u65 Z29 65)⟩,⟨(R u28 Z981 28),(R (R (R Z5219 u22 22) u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1921 u109 109),(R Z5712 u115 115),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2878,Z6732,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),(R Z4636 u109 109),Z7772,(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z5317 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2167,(R (R Z5817 u109 109) u114 114),Z2167,Z2167⟩,⟨(R (R Z3123 u92 92) u128 128),Z6831,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4984,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1412 28),(R Z5408 u115 115),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6068,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z6923,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5098 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5497 u27 27) u91 91) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z6460,Z2671,Z2671⟩,⟨Z3760,Z7218,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4299,Z7584,(R u65 Z63 65)⟩,⟨Z1015,(R (R Z5241 u22 22) u114 114),Z1015,Z1015⟩,⟨(R Z1971 u104 104),(R Z5739 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2936 57),Z6755,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4917,Z7796,(R u71 Z329 71)⟩,⟨Z1209,Z5337,Z1209,Z1209⟩,⟨Z2213,(R Z5841 u114 114),Z2213,Z2213⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6856,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5022,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1484,(R (R Z5432 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u63 Z2415 63),(R Z6152 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3587,Z7008,Z3587,Z3587⟩⟩,⟨⟨(R u1 Z814 1),Z5145,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6528,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3805,Z7258,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4346 u27 27) u91 91) u114 114),(R Z7625 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z5272 u22 22) u115 115),Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z5768 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6775,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4941,Z7822,(R u71 Z366 71)⟩,⟨Z1231,(R Z5368 u115 115),Z1231,Z1231⟩,⟨Z2243,Z5902,Z2243,Z2243⟩,⟨Z3375,Z6873,Z3375,Z3375⟩⟩,⟨⟨(R Z649 u109 109),(R Z5044 u114 114),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u63 Z1557 63),(R (R Z5460 u27 27) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2481,Z6244,Z2481,Z2481⟩,⟨Z3649,Z7122,Z3649,Z3649⟩⟩,⟨⟨Z888,Z5176,Z888,Z888⟩,⟨(R u36 Z1825 36),Z5598,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2751,(R Z6636 u104 104),Z2751,Z2751⟩,⟨Z3840,(R Z7278 u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4514,Z7674,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5292 u22 22) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z5793 u109 109),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6811,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,(R (R (R Z4960 u27 27) u91 91) u114 114),Z7849,Z440⟩,⟨(R u28 Z1300 28),Z5388,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6004,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨(R Z703 u94 94),(R Z5071 u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1617 28),(R (R Z5478 u27 27) u91 91),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2584,Z6380,Z2584,Z2584⟩,⟨Z3712,(R Z7164 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R Z942 u27 27),(R Z5201 u22 22),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u36 Z1844 36),(R (R Z5627 u109 109) u115 115),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2825,Z6706,Z2825,Z2825⟩,⟨Z3879,(R Z7383 u104 104),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36525 ok36525)
