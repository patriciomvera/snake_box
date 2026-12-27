import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s31319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85765396955164) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 125358016593996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503843527) (lf 6272568599774962565128) (lf 15503843527) (lf 15503843527)) (node (lf 210014640521278) (lf 8560226090190170095654) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9740205152082650513412) (lf 1026920777309929512) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1400875) (lf 666609718516678668) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8191020978444014092300) (lf 14966972619) (lf 14966972619)) (lf 3260711)) (node (node (lf 1204243) (lf 1026920777309929524) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 1130512368456482842) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 7305703368091958116372) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 85232590957989897477251082) (lf 12214796342) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844192414) (lf 1130511270421233712) (lf 105015844192414) (lf 105015844192414)) (node (lf 663601) (lf 7674737332057157451802) (lf 663601) (lf 663601)) (lf 85771236081692))) (node (node (node (lf 1335429) (lf 819740899725983772) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 15436824666) (lf 11476967587) (lf 11476967587)) (node (lf 12175256454401242972170) (lf 7453205256490795139080) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 3482023) (lf 936853188446388286) (lf 3482023) (lf 3482023))) (node (node (lf 81000833945388945089052676) (lf 13690830888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 1103490769752735756) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 7674566187574735667212) (lf 1728595) (lf 1728595)) (lf 3391797)) (node (node (lf 46732801122309) (lf 12885426228) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 1130517866417356832) (lf 100617327796375) (lf 100617327796375)) (node (lf 128108474425541) (lf 7305604289999667413014) (lf 128108474425541) (lf 128108474425541)) (lf 3391845)) (node (node (lf 18143888236557) (lf 119859250413626) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 138004280049768) (lf 141300197695665) (lf 141300197695665)) (node (lf 2007219) (lf 891813892027105312) (lf 2007219) (lf 2007219)) (lf 11543085067))) (node (node (node (lf 2483101701) (lf 864776898415689756) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 138000521404464) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 7674611221371986198536) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162383) (lf 8560181067388035842110) (lf 3162383) (lf 3162383))) (node (node (lf 1215988393138274310) (lf 864785690750517292) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 130303739076749) (lf 1130511268542185492) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827015) (lf 1044936278015803404) (lf 1827015) (lf 1827015)) (lf 3375425)) (node (node (lf 1499287) (lf 14630469684) (lf 1499287) (lf 1499287)) (node (lf 1414164371814563866) (lf 1130525563267301412) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108013067185963174) (lf 7674638250666331865110) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 105561170018368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 1103509465343000646) (lf 14161584323) (lf 14161584323)) (node (lf 2007269) (lf 7305658340891777351716) (lf 2007269) (lf 2007269)) (lf 12214951990))) (node (node (node (lf 13221798021) (lf 15436316700) (lf 13221798021) (lf 13221798021)) (node (lf 100066766635142) (lf 1103478674856214536) (lf 100066766635142) (lf 100066766635142)) (node (lf 130305886871693) (lf 7674755336560062316552) (lf 130305886871693) (lf 130305886871693)) (lf 3195163)) (node (node (lf 2214731785) (lf 11543412780) (lf 2214731785) (lf 2214731785)) (node (lf 12886352044) (lf 1103490770423824406) (lf 12886352044) (lf 12886352044)) (node (lf 122610245066907) (lf 828747003763834900) (lf 122610245066907) (lf 122610245066907)) (lf 3457353)) (node (node (lf 12416360585) (lf 837769594302578742) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 1103509463195516966) (lf 1564735) (lf 1564735)) (node (lf 1908964) (lf 8560289131788860375062) (lf 1908964) (lf 1908964)) (lf 105562176487435)) (node (node (lf 12819112095) (lf 119853210615880) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 5903624711100845686792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056413) (lf 828759099599880230) (lf 2056413) (lf 2056413)) (lf 13690830859)))) (node (node (node (node (lf 286727) (lf 8043555121041219354652) (lf 286727) (lf 286727)) (node (lf 10805813393) (lf 14630469716) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 7305586267904576503816) (lf 40136939708425) (lf 40136939708425)) (node (lf 3195139) (lf 7674737340853250474026) (lf 3195139) (lf 3195139))) (node (node (lf 1138699) (lf 102262634922024) (lf 1138699) (lf 1138699)) (node (lf 1342104577679573002) (lf 1130488178260787212) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 53331750395977) (lf 7305586270103599759372) (lf 53331750395977) (lf 53331750395977)) (lf 3195179)) (node (node (lf 5570224147) (lf 918836583665713204) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 1130493677161185312) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 936849887495585812) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1103496269726875696) (lf 175926223028256) (lf 175926223028256)) (node (lf 1657384043480219696) (lf 7674584212968361459744) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 112159246352424))) (node (node (node (lf 1335431) (lf 819740902141902876) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 15436021856) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 6125057697579801018376) (lf 113813212455107) (lf 113813212455107)) (node (lf 3178761) (lf 1044942878038360132) (lf 3178761) (lf 3178761))) (node (node (lf 112711552868493) (lf 8053751848) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 1130525561656688652) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794259) (lf 8560027917512914272268) (lf 1794259) (lf 1794259)) (lf 3359031)) (node (node (lf 10537312389) (lf 589876) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1103473179177041956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003074085041039229092) (lf 7305631311597431685142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457393)) (node (node (lf 1279038238836817932) (lf 102262635233338) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933595480224) (lf 1130517868430622782) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603)) (lf 112159514787892))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 1103463281693196296) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 8560081958509419560968) (lf 59928820162629) (lf 59928820162629)) (node (lf 3293455) (lf 7674755369545411149892) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 8412535047308448284716) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 1103509461987557396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1630359) (lf 8560172032700990390284) (lf 1630359) (lf 1630359)) (lf 3522881)) (node (node (lf 10134659209) (lf 786484) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 1130500274633703462) (lf 105015911211163) (lf 105015911211163)) (node (lf 8121032805) (lf 1044936278686892054) (lf 8121032805) (lf 8121032805)) (lf 3416479)) (node (node (lf 2214846491) (lf 1026926274868412480) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1130525566220091472) (lf 15235342531) (lf 15235342531)) (node (lf 974903) (lf 828759099465662500) (lf 974903) (lf 974903)) (lf 12482723847))) (node (node (node (lf 319495) (lf 918828887084204072) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 138001058430984) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 5682263784414951669772) (lf 121509793800333) (lf 121509793800333)) (lf 3440925)) (node (node (lf 5436088337) (lf 11543511084) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1130525562327777302) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 6272613642368306118676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244363)) (node (node (lf 1319049) (lf 105565330604086) (lf 1319049) (lf 1319049)) (node (lf 4362592287) (lf 138001058709546) (lf 4362592287) (lf 4362592287)) (node (lf 892973) (lf 7010483408616565243930) (lf 892973) (lf 892973)) (lf 774704907143184412)) (node (node (lf 14966579355) (lf 15301640264) (lf 14966579355) (lf 14966579355)) (node (lf 112163408068740) (lf 828743704423596040) (lf 112163408068740) (lf 112163408068740)) (node (lf 2105565) (lf 855785095410728998) (lf 2105565) (lf 2105565)) (lf 14630469639)))) (node (node (node (node (lf 548875) (lf 837755296490618908) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8053850196) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 5903651732698609958920) (lf 57729796874309) (lf 57729796874309)) (node (lf 3260675) (lf 7305793455477668479024) (lf 3260675) (lf 3260675))) (node (node (lf 614411) (lf 112155286896680) (lf 614411) (lf 614411)) (node (lf 102266125508746) (lf 1130494775330652172) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436416017) (lf 6272586616372495335436) (lf 5436416017) (lf 5436416017)) (lf 3391789)) (node (node (lf 14161191059) (lf 1026922976333217844) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 134702523744288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 7674728321559367811092) (lf 15504007363) (lf 15504007363)) (lf 3162463)) (node (node (lf 120409073868947) (lf 918836584202731578) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 134702926594110) (lf 106115691389089) (lf 106115691389089)) (node (lf 811091) (lf 7305658338692754096160) (lf 811091) (lf 811091)) (lf 9060679720))) (node (node (node (lf 1597579) (lf 8043618171436002656284) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 15301804132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 8560027915313891016712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3293449) (lf 1044946176573243466) (lf 3293449) (lf 3293449))) (node (node (lf 112711552966797) (lf 8053850152) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1130491477332590612) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 828755799320117260) (lf 14698569875) (lf 14698569875)) (lf 3359035)) (node (node (lf 1252017190627065862) (lf 13690830900) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526455) (lf 1130500274499485732) (lf 12953526455) (lf 12953526455)) (node (lf 128108608643271) (lf 7305649325995941199894) (lf 128108608643271) (lf 128108608643271)) (lf 3252619)) (node (node (lf 86322065875085) (lf 12483231802) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130512371275055172) (lf 5033730115) (lf 5033730115)) (node (lf 1859795) (lf 7453376406470775062560) (lf 1859795) (lf 1859795)) (lf 1138740))) (node (node (node (lf 10000343173) (lf 10469670940) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642884) (lf 1130485978969063432) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124496039062568972) (lf 936849886690279432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 3227925) (lf 8560289163674697580624) (lf 3227925) (lf 3227925))) (node (node (lf 1695879) (lf 837764095133827116) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 1130493676490096662) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568218308758) (lf 8560289126291302236172) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227973)) (node (node (lf 12416458903) (lf 1884212) (lf 12416458903) (lf 12416458903)) (node (lf 9224227824150619963546) (lf 1103489671985922086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139051561) (lf 8560172038198548529174) (lf 57731139051561) (lf 57731139051561)) (lf 3539325)) (node (node (lf 2080595991) (lf 126456723079232) (lf 2080595991) (lf 2080595991)) (node (lf 42336097181763) (lf 5534653800828964536328) (lf 42336097181763) (lf 42336097181763)) (node (lf 1693419988264583272) (lf 891813892295540772) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 105562176749632))) (node (node (node (lf 1368199) (lf 94566053412904) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 1103490769484300296) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 6272559594774731063308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211553)) (node (node (lf 11879456909) (lf 11543707692) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1130493676758532122) (lf 12550856883) (lf 12550856883)) (node (lf 14832738461) (lf 8560009907512451268628) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 1269787) (lf 100062001266742) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 1130514568553513002) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676941) (lf 7305703371390492999706) (lf 15906676941) (lf 15906676941)) (lf 864776899690758172)) (node (node (lf 8191210140627843104918) (lf 981896874993287244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358017388676) (lf 7453151213295266594824) (lf 125358017388676) (lf 125358017388676)) (node (lf 2007229) (lf 936849888703545382) (lf 2007229) (lf 2007229)) (lf 15301640199)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658752028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 983124) (lf 2886000675) (lf 2886000675)) (node (lf 12101532530700077023300) (lf 6493974564656153624584) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3326211) (lf 8560181059691454447664) (lf 3326211) (lf 3326211))) (node (node (lf 1663115) (lf 589864) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 134702523580428) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 6272613637970259607564) (lf 114912791199888) (lf 114912791199888)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 105558753935412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 891800695001890848) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731139018789) (lf 7674755343157132083220) (lf 57731139018789) (lf 57731139018789)) (lf 3408225)) (node (node (lf 8043618171440365453450) (lf 102261024522298) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744801) (lf 134704134553680) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023669) (lf 7231916398394055458848) (lf 2023669) (lf 2023669)) (lf 94567328809004))) (node (node (node (lf 7158066364012550996100) (lf 7527136358968959959068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 137998776573974) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 7305658325498614562824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 7527046286980976582794) (lf 1884200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1130500273425743892) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685190164) (lf 7674638245168773726220) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3244351)) (node (node (lf 12282159251) (lf 688180) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 1130512369127571492) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 7305658333195195957270) (lf 128108608413863) (lf 128108608413863)) (lf 3449251)) (node (node (lf 103914654638221) (lf 918839885153534016) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570650179) (lf 1130514570432561222) (lf 5570650179) (lf 5570650179)) (node (lf 991349) (lf 8560226086891635212320) (lf 991349) (lf 991349)) (lf 100064618610742))) (node (node (node (lf 11074117765) (lf 126454306963484) (lf 11074117765) (lf 11074117765)) (node (lf 1324080283297005574) (lf 1130493675550572552) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 121509793849541) (lf 7674728314962298044424) (lf 121509793849541) (lf 121509793849541)) (lf 3277079)) (node (node (lf 1140957193) (lf 864785694508711980) (lf 1140957193) (lf 1140957193)) (node (lf 4362477585) (lf 138001058545686) (lf 4362477585) (lf 4362477585)) (node (lf 1558297154224275530) (lf 7674521155976508391444) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227975)) (node (node (lf 1515671) (lf 8043618185729653817398) (lf 1515671) (lf 1515671)) (node (lf 12685107357) (lf 1130514568285077542) (lf 12685107357) (lf 12685107357)) (node (lf 66527500509225) (lf 7674755344256643710998) (lf 66527500509225) (lf 66527500509225)) (lf 3441023)) (node (node (lf 6375596055) (lf 112158239719496) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 7231754255613330292744) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056379) (lf 7674737337554715590692) (lf 2056379) (lf 2056379)) (lf 6443040775))) (node (node (node (lf 40134926016521) (lf 426024) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 1130517864806744072) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 7231790286609372577804) (lf 14027448523) (lf 14027448523)) (lf 3195173)) (node (node (lf 14026940553) (lf 918834384642424884) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 138001058578458) (lf 12550824083) (lf 12550824083)) (node (lf 1576312652513886238) (lf 828753600833699860) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3244369)) (node (node (lf 50031738740763) (lf 12214599734) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299327646) (lf 1130531061228175402) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 893009) (lf 1044936278955327514) (lf 893009) (lf 893009)) (lf 10469212171)) (node (node (lf 53330676293661) (lf 119860458373196) (lf 53330676293661) (lf 53330676293661)) (node (lf 179225227747334) (lf 5682272789415183171592) (lf 179225227747334) (lf 179225227747334)) (node (lf 9445858999802391134396) (lf 7674728331454972461094) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 983047))))) (node (node (node (node (node (lf 155653) (lf 1026906483658653724) (lf 155653) (lf 155653)) (node (lf 10625756967207516209168) (lf 15436709964) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035941177349128326) (lf 6493929528659879837704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2105536) (lf 7305703380186586021930) (lf 2105536) (lf 2105536))) (node (node (lf 9740205152083120300038) (lf 12214255656) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10994520700901422022666) (lf 1103463281961631756) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14966972615) (lf 8559955859918876213260) (lf 14966972615) (lf 14966972615)) (lf 3309863)) (node (node (lf 1543675923) (lf 12214255668) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1130514567479771162) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818512) (lf 7674638249566820237332) (lf 193520556818512) (lf 193520556818512)) (lf 3424597)) (node (node (lf 85232590957989897410068490) (lf 864793388674187322) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1103490772168654896) (lf 1581121) (lf 1581121)) (node (lf 7315726385) (lf 6125057710773940551712) (lf 7315726385) (lf 7315726385)) (lf 100059182333963))) (node (node (node (lf 1597573) (lf 819740900531290140) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 14630715482) (lf 12013838499) (lf 12013838499)) (node (lf 1486229663507824650) (lf 7674566185375712411656) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3514795) (lf 1044939579503476798) (lf 3514795) (lf 3514795))) (node (node (lf 81000834017446539126980612) (lf 6443139112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1130512367516958732) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8560009903114404757516) (lf 6107603027) (lf 6107603027)) (lf 3424565)) (node (node (lf 10182836931262867980292) (lf 105561169854516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 1130525562998865952) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474425509) (lf 7674539171474529533974) (lf 128108474425509) (lf 128108474425509)) (lf 3457381)) (node (node (lf 15944730714125) (lf 981886981401952314) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1130511271360757822) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056439) (lf 936849888300892192) (lf 2056439) (lf 2056439)) (lf 11543863340))) (node (node (node (lf 4630585349) (lf 85767544700956) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 138001460928574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710789) (lf 828759097586614280) (lf 59928551710789) (lf 59928551710789)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535))) (node (node (lf 1187979) (lf 94564442865708) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 1130512368053829652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2023647) (lf 7674701295563557027852) (lf 2023647) (lf 2023647)) (lf 3408193)) (node (node (lf 100615985488019) (lf 119854821228596) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414162721943142426) (lf 1103509463061299236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076843046387410583718) (lf 882806692101259286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 981890278326222912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 1130517869235929162) (lf 15235326147) (lf 15235326147)) (node (lf 2023543) (lf 7674593222366639472676) (lf 2023543) (lf 2023543)) (lf 100064887242806))) (node (node (node (lf 1105927) (lf 10469965852) (lf 1105927) (lf 1105927)) (node (lf 126455045701766) (lf 1130500272620437512) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301381) (lf 8560226073697495678984) (lf 121510062301381) (lf 121510062301381)) (lf 3244315)) (node (node (lf 3288473609) (lf 94566053740588) (lf 3288473609) (lf 3288473609)) (node (lf 11879678096) (lf 1130512368188047382) (lf 11879678096) (lf 11879678096)) (node (lf 122610245001371) (lf 7010456383720266088468) (lf 122610245001371) (lf 122610245001371)) (lf 3490121)) (node (node (lf 1220745) (lf 864791189650931766) (lf 1220745) (lf 1220745)) (node (lf 35738356244535) (lf 1130531060959739942) (lf 35738356244535) (lf 35738356244535)) (node (lf 1941613) (lf 6125039693076896153626) (lf 1941613) (lf 1941613)) (lf 112159246352395)) (node (node (lf 14966595743) (lf 14630469704) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 6051198663690790535176) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056381) (lf 7305703377987562766374) (lf 2056381) (lf 2056381)) (lf 13691347020)))) (node (node (node (node (lf 548871) (lf 8412490002516081475612) (lf 548871) (lf 548871)) (node (lf 12953329821) (lf 119854821228628) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874311) (lf 7453160220494521352200) (lf 57729796874311) (lf 57729796874311)) (node (lf 3219847) (lf 891813893100847152) (lf 3219847) (lf 3219847))) (node (node (lf 106507) (lf 1026926274868150312) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 1130491476795719692) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448841) (lf 7674521151578461880332) (lf 5436448841) (lf 5436448841)) (lf 3244331)) (node (node (lf 10134659219) (lf 102260219002932) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1130494776672829472) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 1044936278552674324) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 120407060603027) (lf 864793391090106426) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 1130517867491098672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 974947) (lf 8560027928508030550048) (lf 974947) (lf 974947)) (lf 9060483112))) (node (node (node (lf 1597575) (lf 7084387479601361141788) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 983136) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 6493992579054663139336) (lf 120410416455883) (lf 120410416455883)) (node (lf 3211529) (lf 936857586492899398) (lf 3211529) (lf 3211529))) (node (node (lf 95118293049477) (lf 14630469672) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292772) (lf 1103509461450686476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 828753600296828940) (lf 1728707) (lf 1728707)) (lf 3408183)) (node (node (lf 85771907383428) (lf 8053653556) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 1130494776941264932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003056068993060733092) (lf 7674566193072293806102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3482023)) (node (node (lf 1279039888305586188) (lf 125356808634426) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602263833815416992) (lf 1130525565012131902) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056419) (lf 7305793446681575456800) (lf 2056419) (lf 2056419)) (lf 9328820276))) (node (node (node (lf 2483200005) (lf 918820093944234012) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642914) (lf 1130484879457419272) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 882806691161735176) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326223) (lf 8560226106682844512324) (lf 3326223) (lf 3326223))) (node (node (lf 1302667) (lf 100067101294636) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 1130531059751780372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967005383) (lf 7674737324360576057356) (lf 14967005383) (lf 14967005383)) (lf 3547567)) (node (node (lf 12416376981) (lf 8053850164) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 134702523793446) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258185) (lf 7674701301061115166742) (lf 7047258185) (lf 7047258185)) (lf 3441021)) (node (node (lf 2214846487) (lf 12885688384) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1103509466014089296) (lf 15235375299) (lf 15235375299)) (node (lf 2023655) (lf 7305703376888051138596) (lf 2023655) (lf 2023655)) (lf 12482723851))) (node (node (node (lf 581639) (lf 94564442800168) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 1130507969201946632) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 5903624713299868942348) (lf 130305886822541) (lf 130305886822541)) (lf 3490077)) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1103509462121775126) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 7010483405318030360596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260747)) (node (node (lf 1515681) (lf 864791192066850870) (lf 1515681) (lf 1515681)) (node (lf 4228341815) (lf 1130507971483648042) (lf 4228341815) (lf 4228341815)) (node (lf 7315693645) (lf 7305631313796454940698) (lf 7315693645) (lf 7315693645)) (lf 85771235524636)) (node (node (lf 12819095703) (lf 125352379449416) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 7010429355525432049672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2105533) (lf 882806693175001126) (lf 2105533) (lf 2105533)) (lf 14630871130)))) (node (node (node (node (lf 286739) (lf 864776894657495068) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 15301640276) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 7674539163777948139528) (lf 44535120437257) (lf 44535120437257)) (node (lf 3285391) (lf 7674728336952530599984) (lf 3285391) (lf 3285391))) (node (node (lf 1155211) (lf 5637734440) (lf 1155211) (lf 1155211)) (node (lf 837764100167843978) (lf 1130496974353940492) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632368042000) (lf 828747003226963980) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3457325)) (node (node (lf 10403111059) (lf 12482723892) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 138001058627616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 7453376399873705295892) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 6862900449933387776138) (lf 918836585008037946) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744825) (lf 138001461477438) (lf 141300197744825) (lf 141300197744825)) (node (lf 811059) (lf 7674593220167616217120) (lf 811059) (lf 811059)) (lf 9329115176))) (node (node (node (lf 1335443) (lf 837755299040804892) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1884280) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 6494001586253917896712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3326217) (lf 999913478834339920) (lf 3326217) (lf 3326217))) (node (node (lf 6346382602072256233604) (lf 126459138834472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 1130493676355878932) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304900) (lf 828759097855049740) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3391803)) (node (node (lf 1252030384766599174) (lf 112158239719476) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12886417590) (lf 134702523777060) (lf 12886417590) (lf 12886417590)) (node (lf 128108608643239) (lf 7674584207470803320854) (lf 128108608643239) (lf 128108608643239)) (lf 3375481)) (node (node (lf 103914386186389) (lf 105559559307328) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 1103496271069052996) (lf 5033746499) (lf 5033746499)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763)) (lf 837769595577647158))) (node (node (node (lf 11074084997) (lf 85769960718364) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 1130488177992351752) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 1044936277747367944) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3162391)) (node (node (lf 1695903) (lf 102266124582956) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 1130494776001740822) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 5682272796012252938260) (lf 1794139) (lf 1794139)) (lf 3342661)) (node (node (lf 1319063) (lf 983092) (lf 1319063) (lf 1319063)) (node (lf 9224218816401005428890) (lf 1130511269750145062) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8121032777) (lf 7453376400973216923670) (lf 8121032777) (lf 8121032777)) (lf 3359103)) (node (node (lf 4228112411) (lf 12885884992) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 5903588682303826657288) (lf 46734143692867) (lf 46734143692867)) (node (lf 1693419988264583272) (lf 936849888569327652) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12885426183))) (node (node (node (lf 1630343) (lf 100059182432296) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 1130512367248523272) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 6493920523659648335884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3244321)) (node (node (lf 14026940557) (lf 837769590141796404) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1130494776270176282) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 7305649324896429572116) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 32437673631771) (lf 12214501430) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405471) (lf 1130517867088445482) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676909) (lf 855785094605422618) (lf 15906676909) (lf 15906676909)) (lf 85770967351324)) (node (node (lf 1318945) (lf 112156629172300) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7674512142180183867400) (lf 1630279) (lf 1630279)) (node (lf 1941725) (lf 999900283486847014) (lf 1941725) (lf 1941725)) (lf 15301640203)))) (node (node (node (node (lf 1106053) (lf 10469408796) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 14630518874) (lf 3422904355) (lf 3422904355)) (node (lf 12101532530700077006856) (lf 828750301493461000) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3350935) (lf 8560226095687728234544) (lf 3350935) (lf 3350935))) (node (node (lf 1155085) (lf 8053653544) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 138001058463756) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791199888) (lf 6493974566855176880140) (lf 114912791199888) (lf 114912791199888)) (lf 3260721)) (node (node (lf 1220629) (lf 981890277923356724) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1103490771094913056) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930162274341) (lf 8560226080294565445652) (lf 59930162274341) (lf 59930162274341)) (lf 3440993)) (node (node (lf 8043618172539877081226) (lf 12482936890) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 138002669437008) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056437) (lf 7305703374689027883040) (lf 2056437) (lf 2056437)) (lf 981879282806915079))) (node (node (node (lf 1089541) (lf 8043645193033766928412) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 137999045009434) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 7453232278088559411208) (lf 1679437) (lf 1679437)) (node (lf 3260685) (lf 7674728344649111994430) (lf 3260685) (lf 3260685))) (node (node (lf 7527046286980775231620) (lf 15436021800) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 134702523645972) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827027) (lf 855785093665898508) (lf 1827027) (lf 1827027)) (lf 3277119)) (node (node (lf 1237139) (lf 8053751860) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 1130514568150859812) (lf 32439015923739) (lf 32439015923739)) (node (lf 127008828350631) (lf 7674593214670058078230) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 6936696433977169445004) (lf 105559559405632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6644392003) (lf 1103496271203270726) (lf 6644392003) (lf 6644392003)) (node (lf 958565) (lf 8560289137286418513952) (lf 958565) (lf 958565)) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 10469769244) (lf 13221601413) (lf 13221601413)) (node (lf 1324087979945549830) (lf 1103473177297993736) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 130305886871749) (lf 8560172030501967134728) (lf 130305886871749) (lf 130305886871749)) (lf 3293463)) (node (node (lf 2214731789) (lf 11543314476) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132547092496) (lf 1130507970141470742) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1558297154224275482) (lf 8559964871516177481748) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260743)) (node (node (lf 10805747849) (lf 837769592691966006) (lf 10805747849) (lf 10805747849)) (node (lf 12953559213) (lf 1103496269055787046) (lf 12953559213) (lf 12953559213)) (node (lf 15638249700) (lf 8560199059796312801302) (lf 15638249700) (lf 15638249700)) (lf 3506559)) (node (node (lf 6375858207) (lf 6443139144) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 7674476113383164837896) (lf 55531042054213) (lf 55531042054213)) (node (lf 25502318700) (lf 8560199067492894195748) (lf 25502318700) (lf 25502318700)) (lf 1105992))) (node (node (node (lf 9740061023700435124228) (lf 8053489704) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 1130525561388253192) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448519) (lf 7305577262904345001996) (lf 14027448519) (lf 14027448519)) (lf 3162407)) (node (node (lf 11879587985) (lf 100061195714612) (lf 11879587985) (lf 11879587985)) (node (lf 837769598262853778) (lf 1130507970409906202) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967070927) (lf 7305658332095684329492) (lf 14967070927) (lf 14967070927)) (lf 3260753)) (node (node (lf 50031738707987) (lf 100063611977782) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935583414) (lf 138001058758704) (lf 105565935583414) (lf 105565935583414)) (node (lf 892977) (lf 7305793443383040573466) (lf 892977) (lf 892977)) (lf 10470121500)) (node (node (lf 53330676293649) (lf 1026932871938179148) (lf 53330676293649) (lf 53330676293649)) (node (lf 179225160597510) (lf 5903633718300100444168) (lf 179225160597510) (lf 179225160597510)) (node (lf 974943) (lf 7453376409769309945894) (lf 974943) (lf 974943)) (lf 983051))))) (node (node (node (node (node (lf 286725) (lf 10469310492) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 13691191372) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 828744803935240200) (lf 44535120453701) (lf 44535120453701)) (node (lf 3162371) (lf 1044936280029069354) (lf 3162371) (lf 3162371))) (node (node (lf 9731907717) (lf 102261024309288) (lf 9731907717) (lf 9731907717)) (node (lf 1342096881098178570) (lf 1130484879725854732) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 999913480378728646) (lf 5682272791614206427148) (lf 999913480378728646) (lf 999913480378728646)) (lf 3457321)) (node (node (lf 1812111379) (lf 100063611633716) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 1130517866014703642) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818464) (lf 855785094202769428) (lf 193520556818464) (lf 193520556818464)) (lf 3490133)) (node (node (lf 102815008792731) (lf 8043645209526441345082) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 1130512369932877872) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315529777) (lf 6493992592248802672672) (lf 7315529777) (lf 7315529777)) (lf 102263909990440))) (node (node (node (lf 1138823) (lf 1035927980322766876) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 15301640288) (lf 15235063971) (lf 15235063971)) (node (lf 1486237360156401674) (lf 8191075019440519381000) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 95118293082253) (lf 125351037141032) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 1130514566540247052) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933443) (lf 828752500785184780) (lf 5704933443) (lf 5704933443)) (lf 3506485)) (node (node (lf 10182981046450943836164) (lf 119852807815220) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1103509462792863776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108474179749) (lf 8559982887014198624278) (lf 128108474179749) (lf 128108474179749)) (lf 3506533)) (node (node (lf 18143888187405) (lf 1026922976333529146) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 1130512370872401982) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2023651) (lf 1044936279357980704) (lf 2023651) (lf 2023651)) (lf 100064886702132))) (node (node (node (lf 1409392645) (lf 85768350007324) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 138003608412254) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 7231916385199915925512) (lf 42336231399437) (lf 42336231399437)) (node (lf 3244303) (lf 8191246189211708604484) (lf 3244303) (lf 3244303))) (node (node (lf 1187975) (lf 11543150636) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1130514567077117972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1826967) (lf 7305793435686459179020) (lf 1826967) (lf 1826967)) (lf 3440961)) (node (node (lf 12282159251) (lf 125351037239348) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 1130496976098770982) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108012517094375590) (lf 891813891356016662) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375485)) (node (node (lf 8117414157133615890572) (lf 119859653066816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 1130525565817438282) (lf 13624729795) (lf 13624729795)) (node (lf 991351) (lf 8560036937906308562980) (lf 991351) (lf 991351)) (lf 102263910203450))) (node (node (node (lf 73735) (lf 819749693805658152) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 101164197519368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 8560289124092278980616) (lf 114912724033677) (lf 114912724033677)) (lf 3277083)) (node (node (lf 5435957257) (lf 119858310889516) (lf 5435957257) (lf 5435957257)) (node (lf 12886352016) (lf 1130514567211335702) (lf 12886352016) (lf 12886352016)) (node (lf 9224371956933029675210) (lf 7305604288900155785236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162443)) (node (node (lf 1515669) (lf 8043645207327418089526) (lf 1515669) (lf 1515669)) (node (lf 4362592315) (lf 1103478677137915946) (lf 4362592315) (lf 4362592315)) (node (lf 893029) (lf 6272613645666841002010) (lf 893029) (lf 893029)) (lf 9060483083)) (node (node (lf 10671579287) (lf 786504) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 6124985639985762959368) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105589) (lf 7674638259462424887334) (lf 2105589) (lf 2105589)) (lf 688139)))) (node (node (node (node (lf 155659) (lf 94568469331996) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 15435825236) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (node (lf 3227907) (lf 936849889374634032) (lf 3227907) (lf 3227907))) (node (node (lf 221195) (lf 12885426216) (lf 221195) (lf 221195)) (node (lf 837764100167843978) (lf 1130493675819008012) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223437) (lf 8559964867118130970636) (lf 6510223437) (lf 6510223437)) (lf 3260715)) (node (node (lf 10403094675) (lf 981886979388424244) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 1130496975696117792) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789635) (lf 7674701299961603538964) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 120409073885339) (lf 102261024423994) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 1130525564072607792) (lf 175926222913568) (lf 175926222913568)) (node (lf 974931) (lf 6494001599448057430048) (lf 974931) (lf 974931)) (lf 125353654517800))) (node (node (node (lf 1204363) (lf 7527109337371195686940) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 15436906596) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 828752500516749320) (lf 120410282221763) (lf 120410282221763)) (node (lf 3227913) (lf 1044943977549987910) (lf 3227913) (lf 3227913))) (node (node (lf 112710479093893) (lf 125351037239336) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532857727317475340) (lf 1130485979774369812) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 7305658327697637818380) (lf 1728659) (lf 1728659)) (lf 3424567)) (node (node (lf 1237015) (lf 981896874993221684) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1130496975964553252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003074083391570215076) (lf 8560009908611962896406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359091)) (node (node (lf 88521223397525) (lf 1026922977675739194) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1130531062570352702) (lf 1597507) (lf 1597507)) (node (lf 2056403) (lf 7674728328156437577760) (lf 2056403) (lf 2056403)) (lf 119856096297012))) (node (node (node (lf 4630683653) (lf 981870486714220572) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 675614718748180488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386436) (lf 891813890416492552) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 3178773) (lf 8560289157077627813956) (lf 3178773) (lf 3178773))) (node (node (lf 1695883) (lf 7084387488397454164012) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 1130488178931875862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577716423) (lf 8560181039900245147660) (lf 16577716423) (lf 16577716423)) (lf 3178821)) (node (node (lf 1237141) (lf 15301640244) (lf 1237141) (lf 1237141)) (node (lf 9224227824150620029098) (lf 138001058676774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258153) (lf 7305793441184017317910) (lf 7047258153) (lf 7047258153)) (lf 3473789)) (node (node (lf 4228128799) (lf 105561170116672) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1103509466953613406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781943) (lf 7674638258362913259556) (lf 16577781943) (lf 16577781943)) (lf 12483387450))) (node (node (node (lf 1122439) (lf 126455380279336) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 1103489669972656136) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 6051198665889813790732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3522845)) (node (node (lf 9731940489) (lf 1026915281094344748) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 1130531059885998102) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 7305631310497920057364) (lf 14832853197) (lf 14832853197)) (lf 3293515)) (node (node (lf 1515657) (lf 12214403126) (lf 1515657) (lf 1515657)) (node (lf 4228341791) (lf 1130511270018580522) (lf 4228341791) (lf 4228341791)) (node (lf 7315693613) (lf 828753601236353050) (lf 7315693613) (lf 7315693613)) (lf 819740903416971292)) (node (node (lf 14966579351) (lf 1884232) (lf 14966579351) (lf 14966579351)) (node (lf 125357547602052) (lf 7231790284410349322248) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007277) (lf 891813892429758502) (lf 2007277) (lf 2007277)) (lf 15436144736)))) (node (node (node (node (lf 548883) (lf 981870486713958428) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1884244) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 6051252706886319079432) (lf 57729259970569) (lf 57729259970569)) (node (lf 3293443) (lf 7453376415266868084784) (lf 3293443) (lf 3293443))) (node (node (lf 1269899) (lf 125351037042728) (lf 1269899) (lf 1269899)) (node (lf 102266058326154) (lf 1103478675124649996) (lf 102266058326154) (lf 102266058326154)) (node (lf 14027440332) (lf 7010456379322219577356) (lf 14027440332) (lf 14027440332)) (lf 3522861)) (node (node (lf 12013756563) (lf 102262634922036) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1130507970812559392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 7674737328758622568468) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 112162668904506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 138001998348358) (lf 106115691323553) (lf 106115691323553)) (node (lf 679987) (lf 7305676353091263610912) (lf 679987) (lf 679987)) (lf 94567328546860))) (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 137998105485324) (lf 29139809902627) (lf 29139809902627)) (node (lf 981897982156300426) (lf 828753600028393480) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3178765) (lf 1044949475108126800) (lf 3178765) (lf 3178765))) (node (node (lf 7526974222789667537028) (lf 15301640232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 1130494775867523092) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 7231916387398939181068) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3440955)) (node (node (lf 1252030385236402182) (lf 119852807913524) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1531963) (lf 138001058660388) (lf 1531963) (lf 1531963)) (node (lf 135805324288199) (lf 8560027923010472411158) (lf 135805324288199) (lf 135805324288199)) (lf 3408249)) (node (node (lf 103914386186381) (lf 918839882737614912) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 1130525565414785092) (lf 5570617411) (lf 5570617411)) (node (lf 1728691) (lf 8560181050895361425440) (lf 1728691) (lf 1728691)) (lf 100064886947894))) (node (node (node (lf 13221568645) (lf 119857237147676) (lf 13221568645) (lf 13221568645)) (node (lf 30239321546787) (lf 1130491476527284232) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 7674701293364533772296) (lf 114912724082885) (lf 114912724082885)) (lf 3211543)) (node (node (lf 927828394321723526) (lf 8412580083304722071596) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4362477613) (lf 1130496975025029142) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 6493929535256949604372) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 12416376969) (lf 7084387493895012302902) (lf 12416376969) (lf 12416376969)) (node (lf 12953559227) (lf 1103490771497566246) (lf 12953559227) (lf 12953559227)) (node (lf 8121032745) (lf 7674737329858134196246) (lf 8121032745) (lf 8121032745)) (lf 3383707)) (node (node (lf 6375596059) (lf 112155823800392) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128323) (lf 6493884492663606050824) (lf 46734412128323) (lf 46734412128323)) (node (lf 206716307161204) (lf 1044936279626416164) (lf 206716307161204) (lf 206716307161204)) (lf 12885426187))) (node (node (node (lf 1122313) (lf 105557411659816) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 1130514566271811592) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 828743704692031500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277089)) (node (node (lf 10805715081) (lf 864791188308672564) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1130496975293464602) (lf 12282388627) (lf 12282388627)) (node (lf 6510338139) (lf 7674584206371291693076) (lf 6510338139) (lf 6510338139)) (lf 3178833)) (node (node (lf 50029725442067) (lf 1035947773277192246) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372703) (lf 1130525563669954602) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906480301) (lf 891813891624452122) (lf 15906480301) (lf 15906480301)) (lf 981870486713761799)) (node (node (lf 35736342749213) (lf 13690896460) (lf 35736342749213) (lf 35736342749213)) (node (lf 1468213065706651654) (lf 8191020976244990836744) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1941693) (lf 1044936279760633894) (lf 1941693) (lf 1941693)) (lf 15301959780)))) (node (node (node (node (lf 1138821) (lf 85769960456220) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 119854821277786) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 7231844327605877866504) (lf 1663051) (lf 1663051)) (node (lf 3416479) (lf 882809992917844030) (lf 3416479) (lf 3416479))) (node (node (lf 42334217805837) (lf 112155823800360) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 1130507969470382092) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027440272) (lf 7010483400919983849484) (lf 14027440272) (lf 14027440272)) (lf 3309873)) (node (node (lf 46732801122323) (lf 105559559241780) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 1130512368859136032) (lf 135802102669479) (lf 135802102669479)) (node (lf 107598678076773038304280644) (lf 8560289130689348747284) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 1286173) (lf 102262635135034) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 138003608961118) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007267) (lf 7674638256163890004000) (lf 2007267) (lf 2007267)) (lf 981879286095626284))) (node (node (node (lf 872488965) (lf 864776896805077020) (lf 872488965) (lf 872488965)) (node (lf 29139809902597) (lf 137999447662624) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388921925) (lf 7674593206973476683784) (lf 44535388921925) (lf 44535388921925)) (node (lf 3293453) (lf 7453376422963449479230) (lf 3293453) (lf 3293453))) (node (node (lf 253969) (lf 983080) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 138001058529300) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728711) (lf 891813890684928012) (lf 1728711) (lf 1728711)) (lf 3309887)) (node (node (lf 12282224791) (lf 119853210615860) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371814629418) (lf 1103496268921569316) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805189808295) (lf 7231916392896497319958) (lf 135805189808295) (lf 135805189808295)) (lf 3506553)) (node (node (lf 8117288054694580748428) (lf 126456722784320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 1130517868967493702) (lf 13356277955) (lf 13356277955)) (node (lf 958549) (lf 6494001601647080685604) (lf 958549) (lf 958549)) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 85769960816668) (lf 11074183301) (lf 11074183301)) (node (lf 1324087979878400006) (lf 1130494775062216712) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 112713566560397) (lf 7674737322161552801800) (lf 112713566560397) (lf 112713566560397)) (lf 3326231)) (node (node (lf 3288473613) (lf 112161729380396) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1103489670912180246) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 6125012668180596998164) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293511)) (node (node (lf 12416458901) (lf 1035930181090885686) (lf 12416458901) (lf 12416458901)) (node (lf 12953559197) (lf 1130517866820010022) (lf 12953559197) (lf 12953559197)) (node (lf 15638249700) (lf 8191291199919214952470) (lf 15638249700) (lf 15638249700)) (lf 3539327)) (node (node (lf 10805829787) (lf 688200) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 5534689829625983565832) (lf 55531042086981) (lf 55531042086981)) (node (lf 2105595) (lf 8560226089090658467876) (lf 2105595) (lf 2105595)) (lf 9060679752))) (node (node (node (lf 9740205138888510980100) (lf 837769590141796392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940892388331929636) (lf 1103509461182251016) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966989007) (lf 7453151215494289850380) (lf 14966989007) (lf 14966989007)) (lf 3211559)) (node (node (lf 14027071633) (lf 981884780365135924) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1130511268944838682) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070879) (lf 7674593213570546450452) (lf 14967070879) (lf 14967070879)) (lf 3342673)) (node (node (lf 85231410240267290920763402) (lf 125356540198966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583390) (lf 1130507971886301232) (lf 105565935583390) (lf 105565935583390)) (node (lf 860241) (lf 7674728324857902694426) (lf 860241) (lf 860241)) (lf 85769960259591)) (node (node (lf 10625612834976808796176) (lf 13690994764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007486173379) (lf 6051207670890045292552) (lf 127007486173379) (lf 127007486173379)) (node (lf 974911) (lf 7674737338654227218470) (lf 974911) (lf 974911)) (lf 1138808))))) (node (node (node (node (node (lf 548869) (lf 774704901304713244) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 119853210615892) (lf 12953329823) (lf 12953329823)) (node (lf 57729259987013) (lf 7231799291609604079624) (lf 57729259987013) (lf 57729259987013)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075))) (node (node (lf 79174032212100) (lf 12482723880) (lf 79174032212100) (lf 79174032212100)) (node (lf 1342104577746755594) (lf 1130485979237498892) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1712209) (lf 6493929530858903093260) (lf 1712209) (lf 1712209)) (lf 3162411)) (node (node (lf 1812127763) (lf 864793387331960884) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1130525562596212762) (lf 1499191) (lf 1499191)) (node (lf 193520556703776) (lf 891813891221798932) (lf 193520556703776) (lf 193520556703776)) (lf 3539285)) (node (node (lf 120407194837147) (lf 864793389479493690) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 1130514568956166192) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047094321) (lf 7305649331493499338784) (lf 7047094321) (lf 7047094321)) (lf 9328721960))) (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 125352379449440) (lf 11476983971) (lf 11476983971)) (node (lf 1486237360089219082) (lf 8560009900915381501960) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 3383707) (lf 936856486981271620) (lf 3383707) (lf 3383707))) (node (node (lf 112710479126669) (lf 688168) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 1130517865075179532) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 7674584201973245181964) (lf 5704933395) (lf 5704933395)) (lf 3522869)) (node (node (lf 10537312403) (lf 6443040820) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1130531060557086752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003074085041039229124) (lf 6493974572352735019030) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3285391)) (node (node (lf 1279039888305635348) (lf 12483035194) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595545760) (lf 1130514569895690302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023635) (lf 7305766425083811184672) (lf 2023635) (lf 2023635)) (lf 102263909990452))) (node (node (node (lf 2483134469) (lf 10469572636) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 1130480481410842632) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 7674638242969750470664) (lf 59928551710733) (lf 59928551710733)) (node (lf 3260687) (lf 8560181070686570725444) (lf 3260687) (lf 3260687))) (node (node (lf 1302673) (lf 94566053478444) (lf 1302673) (lf 1302673)) (node (lf 8707655931444491223180) (lf 1130525562193559572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023623) (lf 7674728317161321299980) (lf 2023623) (lf 2023623)) (lf 3506497)) (node (node (lf 10805764245) (lf 15435825204) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276699) (lf 1103478676869480486) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908841) (lf 936849887629803542) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 1302559) (lf 981890279936835648) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1103509465611436106) (lf 14161600707) (lf 14161600707)) (node (lf 8121147447) (lf 828755800930730020) (lf 8121147447) (lf 8121147447)) (lf 981886982677020730))) (node (node (node (lf 188423) (lf 864785690750451752) (lf 188423) (lf 188423)) (node (lf 126456052375686) (lf 134702523547656) (lf 126456052375686) (lf 126456052375686)) (node (lf 121510062301325) (lf 5534689831825006821388) (lf 121510062301325) (lf 121510062301325)) (lf 3391773)) (node (node (lf 3288604689) (lf 1026915279752134700) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1130517865746268182) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 7674539170375017906196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195211)) (node (node (lf 12416458889) (lf 864791190456238134) (lf 12416458889) (lf 12416458889)) (node (lf 4362592311) (lf 1130500274902138922) (lf 4362592311) (lf 4362592311)) (node (lf 893005) (lf 828750302701420570) (lf 893005) (lf 893005)) (lf 85771235426332)) (node (node (lf 12819095707) (lf 8053850184) (lf 12819095707) (lf 12819095707)) (node (lf 125358017388738) (lf 6493920521460625080328) (lf 125358017388738) (lf 125358017388738)) (node (lf 2105581) (lf 8560081975002093977638) (lf 2105581) (lf 2105581)) (lf 1138772)))) (node (node (node (node (lf 286731) (lf 819740897712701468) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 786516) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259986953) (lf 8559964864919107715080) (lf 57729259986953) (lf 57729259986953)) (node (lf 3252619) (lf 1044936280431722544) (lf 3252619) (lf 3252619))) (node (node (lf 352267) (lf 105561169854504) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 1103473177566429196) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510223433) (lf 6125012663782550487052) (lf 6510223433) (lf 6510223433)) (lf 3309867)) (node (node (lf 12013707411) (lf 102261024309300) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1130500274231050272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 7305793440084505690132) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 120407194820755) (lf 12482838586) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 1103509463866605616) (lf 106115691389105) (lf 106115691389105)) (node (lf 974899) (lf 828753601639006240) (lf 974899) (lf 974899)) (lf 1138728))) (node (node (node (lf 1335435) (lf 837755298235498524) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 126459138998372) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 7674584199774221926408) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260681) (lf 936859785516154954) (lf 3260681) (lf 3260681))) (node (node (lf 112711552835717) (lf 786472) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1130488178797658132) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7674593209172499939340) (lf 14698569923) (lf 14698569923)) (lf 3522871)) (node (node (lf 10256632915856606773254) (lf 112156629106740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1103478676735262756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041038983332) (lf 828752501456273430) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391859)) (node (node (lf 88521223397517) (lf 15436562490) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (node (lf 2056371) (lf 8560172043696106668064) (lf 2056371) (lf 2056371)) (lf 1105972))) (node (node (node (lf 9463472261) (lf 85768350105628) (lf 9463472261) (lf 9463472261)) (node (lf 125355399856260) (lf 1103464381204840456) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124497688531386380) (lf 909828288926007304) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157))) (node (node (lf 1302663) (lf 8043618180232095678508) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1130491477466808342) (lf 1450033) (lf 1450033)) (node (lf 14966907031) (lf 8560226075896518934540) (lf 14966907031) (lf 14966907031)) (lf 3195205)) (node (node (lf 10805764233) (lf 125352379449396) (lf 10805764233) (lf 10805764233)) (node (lf 9224227824150620029082) (lf 1130507971215212582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500738601) (lf 7674728322658879438870) (lf 66527500738601) (lf 66527500738601)) (lf 3506557)) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 2023607) (lf 8560081973902582349860) (lf 2023607) (lf 2023607)) (lf 102263910498362))) (node (node (node (lf 1237127) (lf 11543085096) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 1130511267736879112) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 6124985642184786214924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178785)) (node (node (lf 10805715085) (lf 15436447788) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1130491477735243802) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 7674566191972782178324) (lf 14832853149) (lf 14832853149)) (lf 3391821)) (node (node (lf 828750302433935496) (lf 112162400469046) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417495893935570974) (lf 1130512369530224682) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7315497005) (lf 7305658335394219212826) (lf 7315497005) (lf 7315497005)) (lf 837755301926486044)) (node (node (lf 14966841503) (lf 983112) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 7305577260705321746440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007261) (lf 909828290939273254) (lf 2007261) (lf 2007261)) (lf 9060679776)))) (node (node (node (node (lf 548899) (lf 85768349843484) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 15436021844) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874249) (lf 6125039683181291503624) (lf 57729796874249) (lf 57729796874249)) (node (lf 3318163) (lf 7674737344151785357360) (lf 3318163) (lf 3318163))) (node (node (lf 1400971) (lf 15435628584) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1130500272888872972) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 7305604284502109274124) (lf 114912791199888) (lf 114912791199888)) (lf 3178801)) (node (node (lf 14161240211) (lf 918839882200645684) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1130511269347491872) (lf 105015777091751) (lf 105015777091751)) (node (lf 59930430971973) (lf 8560181044298291658772) (lf 59930430971973) (lf 59930430971973)) (lf 3342687)) (node (node (lf 8043618172539944263818) (lf 918836586618650682) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744817) (lf 138002266783818) (lf 141300197744817) (lf 141300197744817)) (node (lf 13651122103079349665842) (lf 828759099197227040) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 819749699509993516))) (node (node (node (lf 1597603) (lf 837755300651417628) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 137998642356244) (lf 55528088969251) (lf 55528088969251)) (node (lf 981896882577490058) (lf 7231871349203642138632) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3195149) (lf 1044957171689521246) (lf 3195149) (lf 3195149))) (node (node (lf 7527046280383705464964) (lf 125352379449384) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 1130496974890811412) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308434414017740820) (lf 7305703363693911605260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 6443139124) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576115755) (lf 1130507971080994852) (lf 34638576115755) (lf 34638576115755)) (node (lf 135805324288167) (lf 828753600967917590) (lf 135805324288167) (lf 135805324288167)) (lf 3424633)) (node (node (lf 88521223348365) (lf 112163071557696) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 1103509465208782916) (lf 6644359235) (lf 6644359235)) (node (lf 9224480056518695862450) (lf 7674755349754201849888) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981884783653765174))) (node (node (node (lf 10000375941) (lf 1026906483659112476) (lf 10000375941) (lf 10000375941)) (node (lf 10846928731713944436742) (lf 1103472077786349576) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082829) (lf 7305793433487435923464) (lf 114912724082829) (lf 114912724082829)) (lf 3227927)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 1130500273559961622) (lf 4362477609) (lf 4362477609)) (node (lf 50033349713947) (lf 7305586274501646270484) (lf 50033349713947) (lf 50033349713947)) (lf 3211591)) (node (node (lf 1237129) (lf 837769591886659638) (lf 1237129) (lf 1237129)) (node (lf 12685107373) (lf 1130512369261789222) (lf 12685107373) (lf 12685107373)) (node (lf 7047028777) (lf 8560181045397803286550) (lf 7047028777) (lf 7047028777)) (lf 3408255)) (node (node (lf 4228112407) (lf 13690830920) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 828739306377019400) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056411) (lf 7305766427282834440228) (lf 2056411) (lf 2056411)) (lf 9060384840))) (node (node (node (lf 40134925950981) (lf 6442876968) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727649128485) (lf 1103496267042521096) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 7010429357724455305228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326241)) (node (node (lf 11879456905) (lf 100060390408244) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1130500273828397082) (lf 12550824099) (lf 12550824099)) (node (lf 6376087583) (lf 8560027921910960783380) (lf 6376087583) (lf 6376087583)) (lf 3211601)) (node (node (lf 50031738724379) (lf 119858981978166) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 1103509463463952426) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307430383788) (lf 936849887898239002) (lf 130307430383788) (lf 130307430383788)) (lf 85770967449628)) (node (node (lf 53330676293663) (lf 112158239785036) (lf 53330676293663) (lf 53330676293663)) (node (lf 1468213065706651654) (lf 8559955857719852957704) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1810621) (lf 7305793449980110340134) (lf 1810621) (lf 1810621)) (lf 1884171)))) (node (node (node (node (lf 1204357) (lf 7084369465202851627036) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 125358956118106) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 7305631303900850290696) (lf 50032947060803) (lf 50032947060803)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251))) (node (node (lf 80999653353768227677749252) (lf 1026932871938015272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1130511268005314572) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027423888) (lf 7305631306099873546252) (lf 14027423888) (lf 14027423888)) (lf 3375413)) (node (node (lf 46732801187861) (lf 1026926274868150324) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 1130514567882424352) (lf 105015642841255) (lf 105015642841255)) (node (lf 107598678076773038304280612) (lf 5903651740395191353366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 18143888236565) (lf 1035947773545627706) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 134705745166440) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007251) (lf 855785095008075808) (lf 2007251) (lf 2007251)) (lf 94567060471852))) (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 137999716098084) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162635) (lf 8560036922513145774088) (lf 59928820162635) (lf 59928820162635)) (node (lf 3326221) (lf 7674737351848366751806) (lf 3326221) (lf 3326221))) (node (node (lf 253963) (lf 819749693805723692) (lf 253963) (lf 253963)) (node (lf 103915460010125) (lf 1130507970007253012) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728663) (lf 936849886958714892) (lf 1728663) (lf 1728663)) (lf 3350935)) (node (node (lf 1302679) (lf 126458467663924) (lf 1302679) (lf 1302679)) (node (lf 1414164371814629402) (lf 1130517866685792292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108013067185963206) (lf 7305703369191469744150) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3539321)) (node (node (lf 8117414157133615939732) (lf 12885590080) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1130525565549002822) (lf 13624713411) (lf 13624713411)) (node (lf 958517) (lf 828753601907441700) (lf 958517) (lf 958517)) (lf 12214255627))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1130496974085505032) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 8560181037701221892104) (lf 121509793849485) (lf 121509793849485)) (lf 3162395)) (node (node (lf 5435957261) (lf 94564443127852) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 1130511268676403222) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510733439131) (lf 6272586620770541846548) (lf 121510733439131) (lf 121510733439131)) (lf 3342663)) (node (node (lf 1319061) (lf 102266795671606) (lf 1319061) (lf 1319061)) (node (lf 12684992669) (lf 1130525563401519142) (lf 12684992669) (lf 12684992669)) (node (lf 1908966) (lf 8560226081394077073430) (lf 1908966) (lf 1908966)) (lf 9060024331)) (node (node (lf 10805829783) (lf 8053751880) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 5682263782215928414216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056429) (lf 828755801064947750) (lf 2056429) (lf 2056429)) (lf 9329115208))) (node (node (node (lf 79791760605864921497911300) (lf 100060390408232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940892388331913224) (lf 1130531058946473992) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13893198023) (lf 7674512144379207122956) (lf 13893198023) (lf 13893198023)) (lf 3227943)) (node (node (lf 14027202705) (lf 100062001020980) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 1103490770692259866) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 7231916391796985692180) (lf 122610177917086) (lf 122610177917086)) (lf 3375445)) (node (node (lf 85232590831888008332066826) (lf 15436529718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550622) (lf 1103489672657010736) (lf 105565935550622) (lf 105565935550622)) (node (lf 860209) (lf 7453376403172240179226) (lf 860209) (lf 860209)) (lf 85770967646236)) (node (node (lf 10625756950164884652048) (lf 112158239883340) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503777987) (lf 6124994647185017716744) (lf 15503777987) (lf 15503777987)) (node (lf 778303) (lf 8560181054193896308774) (lf 778303) (lf 778303)) (lf 774704900767809564))))))
set_option maxRecDepth 524288 in
private def p31319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d46046808f15e93d2e07580e314f1187610f81b780b20922005c0931e8e01c42f185df0bba17642d785ad058a002c30e837d07020e0c18b83230f360eac06a8f391e9606dc08c8f5115b22dec57c81d1011a024c2d685ab00ce3bac07580e3173629a4027847908f602dc746846507993d8e57b81d115ad3d465bd8f51166906de04981b71dcd3d4614c8b689e9f1d043294f4b8bb20e0418b8f51009e3d3a30ec00b01263d1c03880c7038e07ac0f381e10c3a023c7b18f4b04c20c5c7a08f4c9ec72cc45688af116123d860738f5e9e97024c7a3800b0c3a023c0f081e703d607bc0e380c70bc6177c16285d71e962c3c57b8ad7171a3d74531804f016e3d7c0748b8b08ae2e1c26a88aa9ebf019c7874f5d80ce01047adc0e11eb301ec7abc0c11dd33ba43144f4b81263d1c005861d042a07840f381eb03de071c06985e30bbe0b1403882991dba3d2a7aacad900ce03027a5c0930bae160456c8b9b00ce3d4c77c8b969e4701c476ec31704c118760388261062e2da2005c5e30bbe024c7a382c50bc2175c0108033006e3c1c30e8f51018e034c0e381ef03c202dc0598439037e10ec0ce800b03d63b72005c0331e0e08442f185df1e8e0b140478f4b00ce002c7aa8af7171a2e1c08384d5084a3c8c0bf46658e4e19927aac27505323d4c5cb816114e93d4e04785d711ca0a14344860b0c8603040738aef09aa2c8a005cb3115e22c245a08b3b020e039c0054f518bc6177c0498f47058a17742ec837d07020c5c3cd83ab041602ca7a7cb351e9b2dec13a8a689e97178c2ef8f47058a17647a48381062e0c8c56c4f4980663c1c01b85d701a607bc0f5843915ae2b445668ae515d20a6426a88e49dbb3d2456a461d8c3a097c45c479b8bc617742ec80c701de3b7230ec0331e0e00dc01085e30bbe024c7a382c504a617642eb836106f63b8c1c08383016e02cc06981c703de07ac0f0843b033a10e430e8ad715aa2b3c5748ad1159a2b9404780e709aa0a643cd8eea8c3b178c2ef82c500ce3d247a5861d11053d2e0478b8716762c7c14c80e71dd518762ec85d710de221c45582ef0b920c3c355861d0d660cfc26a8b4105322e327a4cb0d16ce2bd45ba8b7101ce0234083800b89aa002a7a3c5d9044e0a527a2c5d9071e0c5c1bd4f4380da3d0602780868c271a043098659025d3cfe03485d901823bac32283830c1e0dec33f830704ad3cf61c1830706f53bf677e867a9e7707440974f39835e3c6a79bc6070ca604c279ac7410cf53cce3a186609e63178c2ef8f2f8bb20b241668f2b812e3caa796c2cd1e57088414a4f29890213fa36ac7410da93c9e30786d907e91bae3a18642801705fc33086650c16184c32186eb0182002c2104f2583c217641ca837c9e47199439386ea9e4319bc0ff4f1f81ce3c7276fc5e30bba176476f4f1d83fa0304774866e9e3717642eb8f19812a065a78bc5d907013c562d785a300de01c41958ee49e27181c314807a9e2317640f0839106f93c3e0838f0d81821914785c60f0cae04c2784c0590126178c2f080ed049202cc0198161037e3c1e0f38ed29e0b04bc12b8f038cb21c9c3404f01825e01ec77fc6531dfb1d04314464f8e86193a77dc5d9012e0a4277cc45708693bde30b86829deb1a0c06086170c913bb62ec85d71dd909462ec82908497092c01082509de7176418c839106f53bc604a8eec9ddf086412b4eed8226066a775c2db01821a5c774c7410c813b9e02b80b29dcb176406783809db73b6c0434ee38bb2031c1c04ee180e21ca610f82608c4318843944edf81ee3b761d5837c9db7177c2d5859b00a601542964ed9804600dc1244ed780aa39b276ac7530c4e1d163a285da9da717642eb8ea9812a066a357c48f0aa63aa2312c6250d5d3b4619f86b10d66189c30e869f0e661aac17f85d304da0c3a75bceb70d613b3e114822b0b6d3aae1ae84f11d55188e311873c9d9b05041954ecb82ee069a764c7330c4e1d4c763c5c50c013b1639a8ec38e921a8230fc7370c3e1b141c34ec1844a00e275fc6270d813af62e486008d531d543544ebb8a061c043a487188d471a8c1c4861f0d893ae63a98eb78eaa1a7a75ac3011d17176c74586a29d6716e42ea47038e721c0a384c7550e113ac630f86ad06213abe2ec834f06a20bdc1474ead8e721a8a755c20d014e0702754c5d1093f140c39b87390e35125624a80c9093d3a9e2e48367061d3a9600f803507d13a8e11182211d353a8674d8e9f812e08841474e75878a39d274ec09908fe0f1421c43538bb20d5c1a94e9b8bb20d4a74cc0c7019213fa74bc0730b96100a74ac6db1d271c9c32c4e9180e611fc747c4030a6214d42db4e8d819a034401c4e8b8e721d2a112c223044a16da744c09914f6120421c4e8789a639ac73947118e821c42742c0c5019e083a741c8d906ae262a740c47d093939fe0368e7d81ee021a73dc06d010d39e607d8e77873e0b9273ac09908fe10c2739ca7509aa29ea733c099077e399a738c073077a100a737c47b093939b603680f9010d39ae0f18e6988fa13fa733c45508f210c2732c5db070e1d1c3a486c29cc713c41af85f89cc313c42fc4e5f8bb61c2472ec7550e891c863a487209cb71d543a94e598b72171c2ea4e5785de0d8c19e444d8ace113272ac2d50ad20aaa2e8c5b90ba1394e245848f13fd) (ReplayFast.packedGroup 6 0xd841b2836b111a220c19883a6a0132b647438af88e031d2438048af915e1d5c7f6c7490d663fb2457c5d7115622f476384f5115d401e2df82eb06014016175833e9fdb17647f688869ffb0a545b54ff9870617647fe8ff8a003176480050038bb2234c1b288d6a0033ff44c44fff95e62bec2d785a30bb22b34197830b12be3ff61b5836512d13fee19f8ebf870e3afc3584ff986ce257a7fbc2eb05fd094604a82509feb079c1c04ff385020e7c79c8fa9152e0a7c5984e8783ca3a1a7f8c0950bae176408681b103313fbe177836b067d3fb619f82eb10f13c2643782cf00163c245a6826904de2cd45348f611dbf031c07a8ede9ce739cc5294feb82f213dc5834edd80ce2dd476e81d9026d3fa62ec81eb06320e027f3c0ed1f1d3f960868f069e133c241678ef29fc7087c1244ee7818e032c7734a899fc63f94542819f15113f960d281a1155d3f8e5588aef03462a2a7e0c5d91f813f5e2df8fd69f830e04198837c9e133f0478481c70bae1764472886f11a609a40bc8fe302ce05547d54fe38bb2234c1b08ed30066007c1248a3f118a3f5e1758eb69f833c2405f81c700d23bec2eb85d911ca21bc469826f04e23f040bc84f714be29fc52982191da60a14019801f006a0404086868b049a3a2452587310a4a29d43068a6f0762013400c4fab9f562b340e48ace9e1301a477d81591e1221bc1378fd702ce05745288a5f1496023c10c81031fc304bc32c8fdf8e4e1a341424fd790de09bc1348efb1fae05b47e98a5e9fbb04bc0838103155d3f6e0348fd98c8e03027ebc0d71f5e039c7b08b089e1321bc2ec830706f60e447718efb04d209bc12a8f091fae297c7b08b2c9faf01a47eac08f050a3efe06086eb0d111a1e3a086869e1303747d780e715163c245844fa99f7e3ea45494fd380d2182e04780c10c86182c344821905093f462eb8b711d3a2dba307c06901821914307867f1ef13cfe04b85d905220a5414b82111e7d3f3e2eb84351f6210ec7e6c03d01413f2e10c825c9f931cc433f4fc7820e3eea7e2c12f15a93f0e07180dd148d3f06134826f14b13efe151829b16593ee62c08b209f6719cc316c7310c593e9e2eb8a751d3a29ca78ec06904de3e9a779c00b0bb23ee40448fb303d63a1c18c8ef315e60dec5858383039205540a58a5d156a01940cf8f1c9f67002c0448fb90bae2b4c7d981cb03b22c2c5af8e6b1e9316045ae40898bb20224046808f15e62d140f38f489f73039c7dc8b0a9f67002c56980670182191430786571f663ef603381309f77019c7b74fb981c6059c52e4fb38202041c7d94fb781d6030275bc2ff1d6e0cfa7dac7550d613ece7838af29f63175c04c8e9d086a2a8c22b8bbc9f5f039c0718a549f5b3b142e94fab839607445774fa985322a327d3c03f00f53e9635082fe9e2317642d785a303c23c4419583808c6f1d0c31b4e5d8b2e176c72e872c9f473b543004fa18b723b5476346278c4e1d4c3004f9f977a133c5e44f9d80b202ca7cdc08f00d208647bc82850cfa3e663a186888f371e6c33f4f9780d23de27cac1c903423e4e06080a11f2319043a086349f1f024c02780b29f1b17644d74f838bc617840a78149829206fa77cc5e30bc2013c02881c28c3711e477c46178dbe030430d864a8c0f19ec34186070c2e18a436e8f829f17183c7c4c64501813e1e2c08b729f0b030432086450c0e183c31486d91f073d2c03f4f818e621b627bfc06900d62d5a7bec58116ba2ef47bc86830c2e1b741fc4f7b84220a527bcc21904b13dde7b98b849df3024c2eb8ef89eeb178c2ee85d90b5e168c19583ab06f53dce1d983fa9e933b4c01982949ddb0ecc26a84269d0f02547764009811e0a6c06e80088c3b3a745df400b80163cc477d861d1d0e2da276ec101020e3c1c57a4e87801618742f185dd0bb2023c76e8f4907560dec1be83070646071c0f38e869ee3041c7b74f499dba002c30e85d903c20df41c0830706463d2454d4f6b80f6000c0974f6180a639ea7a4cad91e920744083806701ba3d560478f6e9ea716045cd4f4995f2082c78d4edd801618745bd4809813211e406a461d9e623bec03885e30bc217642eb83171e220e0413080cb01a6071c0f781e7006e084410f81c10872187476e8b0f15ee2a5c5988b67171a2e1c0d084d5053e202276ec0671ea23b747a48f5305320a6c5464f49963e3d845814edd8bc617840e085d715262cb457a8b0d16e22dd415181a109aa202230ec1eb01963bec7a48ad4801701c4005821f1dba178c2ee85d90c3a071c0f581e703c20eac1bd83071ea92e865d080c09ecf1cc432b4f5581263d1c7a88b7b1d0f2b645898af900ce041c073812f1eaa2e8632b879b8e62191230ec79b0016087c02c80931e8e01c42f185dd0bb20df41c080d507060eac18383231e72187414b8f511d0e098c7b38af916f601c42d585a31ed614fc23d80871ed209ec5d04f6b80e214e40438ad900ce041c7b580e31edf03043228f6d8c1e195c09b4f6b8b5a168c7b4847d09a13da62c08a788d3b185c34e4f6795b2074457c4e878bae3a1c7b18f671cd63da40e8858115cd3da62c08b049ecf3d9458381d915993d960e881d515d13a1e7438b7a9e97001c1fb4e879ea2002407180710bae021c5298f4b08f23a1c455400985b63bac34b800900ce181c56a86870509)) (q (ReplayFast.packedGroup 6 0x1ce43628ebf05fa3ba4198891312423fce1b283869d7f22bc13c8fe50b723adc39b87390d8a09d411983191d0e0254103807503e6077475f8ed31e7200cc7e282511ffe08e41c689211fe60e7c5b34fff8632025411981dd1e723b4c0198fc50bb201d445782071d0e3afc46288d30d660cc446b4fe5915e08cc18c809515e207747698f390066254c11c88f11f8b178c2ef85d9052a0b2a7a6c58f0c013afe2d785a306523c947a64af192a6081c18c80751dd20cc445785d913a626c4359c3651d7d0bf6457823904f209d41198207063201d477483310b7e3a1c04a85e30b5e168c2ef85d91d6e1acc39b82eb05fa1ce44c488d30d8a0e1c1b0832f1e8e3f941658ff1156d1ace45782790b7e081c18c80751dd23adc39b87390d8a1cd43a486b30d4208e411a827504660cc40328e87012a0c1c2d785a30bb20c0457880e11ffe0e1c1b081cd06ca400c19787cb1fca030432287310cae3d1c56a81031f893f962ef85e31fc93ffe2ec87d513120d0c19f8285039a3efa7fdc7431fc3190c0604af186323a1c10383070bb22b3c1c681030faa26241a18af11fc13f961408fdf858a3f761658fd781e20b9275fc2eb1fae0cfc13a8ebe9dd33a1c2d785a302de3f941944af183b2075c763833f0eae28ee3a486b2946f019407081cb03fa04bc4bbcf670ce51efe06382e48f7b03ec17247bb8dfa1afc31f431986322abc0b28af88e171a3c360c7150c791ac607882b905bd0c6657c816b15f2081c57786b1039a3eac18c8afa8d631ac457b85e30bc2046c0df8af9040e0cc43608a890a9e2bc40788093060e1c2c3dd831b159a3d1c16f80671fba2bd47a882970cb208547ef47bb840e2be419888af15e63ffc135815514a51c2e3588af70bc6178408d81bf15f2081c19886c11512153c57880f1060e0c5c18c8af3159a0b7c03482131fba0a5c158865915ea3d447ef46c18bb2206c41f883505d60d947fd46b182362bbc073820715f20cc418388af0bae05640b68acd1f56294c0338fdd007e09bc3298af30e820c5c314866f15f601f41c289c513a60804346c5c509ea1aba2a7c09301e20ae47ce423da0221b12103c6c10a9e0dac2f1820703e6178451d823d037e2abc4138903023e25ca11ec5dd0bc6153c7fc900106c2081c0f983a914761b043de88af06d61ac40f48ed30066098411e8ab5146e240c80f898105d60c0455986a704da1b2c39f8eb6847b22bc2a786c11476081c11e836b120616fc34646b1915e153c3608a3b040e08f41b59013158e2914346423d86d6175c4bb8e8703e608f438581e90d622ba2385c5dd0bc63fe4800836103e6407c1d4423d8bae25dc3df87bb1d0e02542ee85e31ff240041b083a90bc217645688903046a08f411c88cb0e16065c76981c5016200d408082b112de10dc56a8ae5050a107c30ac68f00321c5430a470b9d0e1c2a582c2b905c5174e2e98b018bb61cd43a48746956307f47858672947b1cac34242078a9e1b041b58a3b0d82153c7fc90010bae17643dd87bf12ee1f041b68a3d1562082c103819712f22abc27a803f160e13fc7358483160a2c04072840d01823ba403e4ab182d2153c360836d0f7e3fe48008a531d0e07747698f3914a204045238a69073e298c06e8fba947b28ec5778a3d15623a1c3468acea013007c02781c503311a36081854f0d820db43df87bb115e04bc32c890313021c9c17585c50baa1a3439a87490d421acc17f8343046a08e41424a3b8a9e175c2ec8a3b012a04340cc81ad2011404e2eb86b112ed40262f18ff9200217741b08165074d28ee2a783611ff240040ad8a5302361b0451d87bd86d61ef251dca3b0d8222bc804890313020bac18086a70d961cfc75b827904e62bc43948af2a0131b041b5854e82b7178c2ee815b02c20e9a3a9c14b028e0e9a385c1e90bfe2ba2360c5d912be17242eb89a1122626c42df899b0946175439a87490e161b0426d46238c461c122a7c8af0a9e176448985bf0ea626c42ac898e8ea7175c2ec89a10ea626c278bc835023e266a768c5d9071e0dea3a9ceb70e661d543a98ec70d8313d44d346b189ea25e22a7c6c112061b0445782eb067e1ac43aa869f0e6626042df859b0b56177c2e285d305fe151c2a782330a5225f275bc5c50ba51b0636085d905de40241198ed106f6290c75b89209da33b445c98f1703ce2be2768c5d920263b441c050199e161a2a768d01303ce07bc58385c9115e175c7685013a012172445785d715f6404c5be839f203e07a45d58ed1a0323b444a084f51291407e04a85d70bb2066c0cb85e30bc200cc00f810d203e0922809c0950bc6175c2ee85d9059e404c1d4501f8572071280ecef31691406e3a4870aa01317241779009067e1adc365875d20321802804c5c9115e16e476890090ba61cd43a486b31fdd40262cd85ab0bbe151c2a7852912993b462dc82ef1da11b06457900905de1b0280cc5d7202f288c27a8a2aa02b3d9c3455009915e240c17586c1867e1ac43aa86c11fdb0b5c1c348af8bb222bc4439009111a0d940f983891fda1b0a804c8af2012405457d839115f1405645785d70f1e1764809c1dd0416065a804d009025a176444385af0b460d841b5888306620ca2808c7390e6d403e32480c0a01b2bec7438adaa01340240b588aea0173c9479848af8bb2221c2f185dd115e) (ReplayFast.packedGroup 6 0x22634c86530d6202241838ed11699022634c865301123ffc57980e1038e01947b846b18d32194c0f9812d16923bcc7ba46539562038403286b10ca619643a087270c52191c557807b000240c2557c0e11ffe071c032826f15ee023406046b1838e17742ec86b1060e0dec2f181f315620eac7ff80651e1e04c40818165155d3c3e0e38ab5820e04c2558c6b1060e3b447ff8af9011a03840e380651e1d1ac67ff81c7206a40bc57b8af9071e40da34dc06504d6010403d46998d3240bc0cb469983e604b47ff85af0b460cbc35880e1038e01945588af3169e02340838f3715221a6c0ce819f156a3b9c14b8699168a0ce481c854f1656085480c8282a0732d3c2f185dd0752400234cc29700ca3ba415a8b49165609d402082db00f618b434c469b9e6e2a447ff8af30d6203840e380cb00ca17640fe8f0b0cea0ce43938b450d360a541488ee904420a5c5a48b2b04ea0b6a79bcfff15e6023435880e1038e032c03285d9034207f4785867506721c9c5a2863b05220a5c01e809e9e17041c0468f0a95633ffc07081c700ca0c2c57d81071e6e06745584f379ffe0c2c57d808d01c204b40e380c7019601947e68f37007600f40208a9d166e02cc2a782971f8209bc77546b181c204b47ff81c700ca17641c19039060e0dec81d830b15f602343588fcd1e6e00f40208a9d166e153c7e0826f1eae020a79bcfff15f6041c07081c700ca01f479b86289ffb032c2ec821104323ff27e6c1f3025a3ffc0f8904317523f345d184092081410e206904189822e927e6cfff15f6041c04680e1038e034c06380650262194c3a086352082125c21d84651f9a2a72820c0c70196067c0d08abf153a015c81fc46501691ac62f185e103e63ffc0e085d9060e0dec1858afb020e04b40f881c701a6031c03281310ca61d0431486b109822e94204840d17462ea481ec465092d1ac62f185e103e63ffc0e0819d0bb20c1c1bd830b15f604b40f884f301c2019403e8083008209bc3588fc0a0770e0c2ec9039060e0dec1b38b4e9e1705f47858662a0730e0c0708fff038e019481b8af3011a3dc2819c03d206540de7ff81c7018e40d481782e515ed40d6070826f0f3540ce0d0809ea063071c060502f811a40ba358cee90d622d0459681ef1f4a2cda817c1c700ca40bc3938659026940be32380e1038e0194060502d80063dba815c0d30196175c5d390299d3a10e45d283ad07f5409e0678728a04b10241fb4f6b87060b92780c0cb0bb23bbc12b8f7b16191e6e032879b0e2a1a0c12b8013000a3c023cdc0650c62196c7b5425b8f36096a811c5d70bb20d944ac501580ca04d2806c5ff16e9402e586898f16112c1606380e101b22c245828a8a9fff05c40cb4ff587063f9614b82de9f8b3ba45434fc196fa0c2c56b4fb38bb23fd27d2c10703a2023c19c830b02fa1a147c8cf670cc53cae7fc89888dd7006406086eb0c111a3e38a868e966317645988f2b16cd263e110898e8da31cc43684f5584420b2236fc6bf0dbd3c8e1c782e49dd3024c2ec82b105213afe7c880c09d6f016415a8bad844209225b1cb6706722df2593c0971e8d2bc611e838c953706740d0854f1535263e2ec8097055e0a4a457cfb303f91cde10f8f228d67019406c809f00fa1a8631686388d0b041c09745d586720a0a19bc5d905fb079c1be4253811e0a0a0cbc0750b5e168c457820706323a1c17e83370d663adc5788ee906621a145938253065e079c80f819704e62d22129c8af040e0bf418c83371d6e2bc403a8ee906621a1459385c50b72094c5b185590baa1cd439b87490e721a843628ebf070e17641b2898e96c72acc13ec27d147a1cea593c5b904f609bc5b18ab3164e0c5c39a8bad0e920e143508ebe8d0b0c6410388af00ea0bf419b8eb71dd22bc42dc83311d0e16bc2d1854715661cd439d87490e561a843428ebf032e079c197825305ae09f20cbc319040e01d419b8eb71dd23a1c2d785a3032e3f041974197866e1acc457820706320bf475b85e3012a175c2ec81970bc23b4c08681c5056a040403a8ee906622bc42dc8ab30e6a1d243508ebf0e761cac34282971d0e0c1c0328253062e09f40718f55159e2c3458a808f03ae0d940979015050d3d561c2900d16d6072c7aa4ebf8bb226247fb89209d6f3a1c04a85e30b5e168c2ef81dd1e72402c75f8328956716e475b46b3866e0c6404a86b303ba3b4c79c80331f891ace17e8a3f06323a1c5688337012a081c18388af00ca01d42f185af0b46177c5788ee91612171407081cb1f4a0cbc1298f4705960b147f882cf156600fc08185d5025e1cec329872b0e821a14314827d0ab201f219bc2fd0632081c45780751fca1acc7ff8ee906620cdc7d2c1e71f810cde1288b2d147e176459b900320422cc413d82d11d6e26244908735066e1d247d25021812a178c2f085d70bb20b7c06380f1032e404e769810d03893ffe18c82fd1fca094404a88af040e175c2ec81dd032e3ce459a820b04123ffc59b90031f520b7c5984fff9e4a0c5c598826f16551ace18c8af1012a175c2ec81dd032e22bc10589d313621acc4a94fe58632081c7f282491d0e16bc2d18033043e3c1c1974fe5812a178c2f085d70bb2007c02e80590332066c0ee81c49d7f0cbc7a38e7905910bf67f285b9115e09e413a8319040e01d42ec8eb70e6e))) (q (q (ReplayFast.packedGroup 6 0x3ffc004807700162c9c4b389588d83034c06580650bae2f1474e8439177e0eb41df86c09563078c80649679ea2071c18c8ff9060e259c58681df14733f1c56a4967838e0ce47df85d9050e0b444434959964e3d440e38955a06a2c5457d8a4316d62eac0ef8adb0182041c32187430cc21a24373895509aa109c1dc801703060eec2fd828506760a7472e4955838e030432287310db240aa466c009164e2dac7ff8f51042a0a1203bc009164e178c2ee85df03e6002c1d488cd00ee0e1416b8b9312aa087c162886e92ab00247ff8afb164e3d440e380cf00ca0984183831b1ee22b6a03bc009001617742f181f30752233403b90011ffe00245938f51038e019406086470e4e1aec32087410cde175c183836f063227140bb81fc80ef3ffc0048b271ea2071c0328afb018201dc77548cd85a60b54446407784ea191459b80770e62409c56d8657060e1a1234ccbab03da2b6a309c6410181057630d8ba681130e1419c88cc80ef2cdc5c9831b204d00260ae800903d602247ff807716be2eac583869916ea0ce4309461d8c3a2f12309c69916ea08647ff8b07011a184a360d02517691a667ff8b07011a071c06580650bb20a5410882211682194e135820480ef057400481eb0d3201dc360865312b22554137826b166125660f585ff1ff925560e38065011a0812360c00903d63ffc2ff8afa80ef1a647ff81c7011e01dc5798af7043209bc7874699832e00240ef81eb0d3217fc58a469982ba071c032808d018201dc32087410c6a00240f585ff011a032c2ec8b6b05223ba414b9033153901de0ae81c700ca023406086450e6219fc36c86430e861b9c34486410e8218d400481df03d6034c06585d70d323a7421a843908760eb436083bf090e186c4aa895900ee2a8c0d08fce92b302345a98a91008606840504077811a01947bc83f700ee10247ca8a9e92ab019458e9025162d1b0606580d30bae00240f581df038e019404680c10c861d0c34486e70d3210e41d68e9d0c8a1cc436c86c116422c7443ec40d07ed1b0600480cb0bae034c0f581c700ca023406086430e861a243738699086a10ec74e86410e821bd42ff8ba9174a140420684928d3302342eb85d90bfe2d3c7fe8a43174e13544d08285084a109c19d85fb0d3104de2eb85d9026e2c520aec00903be07ac0448fff0bae176407080e301b203945778b1516462c3c5458b211dd2186c5868137963e0ce426a89a0801300247ff81c7019601942ec8acd15a6023409b815d15aa0a541108ad104d6081407180d91f8a2b5a0aec00915a6022457481371ffe2b340468a39038e01942eb85d902ba2b9426a89a10bf617fc19d8adb1e222b3c07080c10c861d0c34486e7050a109421386998ade0ee41dd8e5c82bb04dc7ff8acd011a071c06980cb00ca175c74e843915c60eb41df8adf008610241fb86d70db21d0c39886090c8a0064060810501c22ab4567815d15b1022600481ed15a602241378ad71ffe2b340f78adb04d62b444c78ad5067204dc04681e3159e0384309c1c700ca3efc1444089801207b4569813700ca022412c4137819617641088219052a2b52044c1ed0012078c56780e11ffe2b3404681c700ca3bd2004c5af0b4604b40448699156200241b0832f026e0c2c4b38b05020e0d840968fff038e019430981f10d8225641098f048c27071c1858967160a041c03281e30c251b061b08fff0bb207c45ce8b8d073e1ac43608954826f022434c8ab100120c2c09685af0b460d841978967160a019416780e30bfe21f458283610bc617740f183a9026d21f604685d91e022dd419c887c9e03071c06585d905220a5c7754b059ffe2c124b3cfff12ce2c162ff8ef292cf09ac137830b038e02344b38b0f160a402c19c836f0d761c9c7ed496784d609bc18581e312b23dd45ce839f171925664ac833916622abc1cf86b109ea259a557cb69131e2cd24acc5d70bb22abc4ac40098d3202247808b15001209bc5c98b7d073e40da004cfff1e022bec0448b150d3204b481a9019156240bc5c980091ffe2bec7fe80650bae096434187150dba40a45d384d513893c3e03280e3040b030432287310cfe0962004cfff15f602340e380c7019601942ec8205073e3f040718eeb052e0a445b5800905322a747ce8b369e0304b404486991ffe3c445778f0f1e023ffc577808d038e2c4c1c78b0f01c62c3c79f860f16193c3e063826f16263c8c5874ab1811204b47ff8ab11e1e2bec7888aeea06b078c0f78b149e1f2ac41c18699011204b4063903504de40dc7888f0ea06f031c1728b7ca06b022455883831e022c54818c16b172540a606980cb0bae40a2397c7490e5e165a817cffd020e071c0328f049e031a64044812d0bb23c441bd830700ca041c0e386138c263c0280ccbab1e222c8a558c3830d3202240968fff0b5e168c1b0830b065e2ac477981371eea4062811c22105991b0604680cb00ca176419c817716ea0a541488ee904220a5c554825701b200f404f86c10d0540662ec836510f93dd6063826f05ca2e3209bc30b026d3cde10c83390cb30a5c141413783c6041c0e380c700ca04dc32c87270d023c041378f0f85ca2c3a779cb0703c62bba558c30b20460d94557c5d909ea256a4b2c36720451ac62eb85d912ca0dac4c2469981122c2c0f18b5f025a3c44329c5ff169d) (ReplayFast.packedGroup 6 0x2c9c7ff8adf1ea2071c2eb84d5158a3a747af8ae4958b1aec7ff8009164e3d440e38f5f15c52b067ff8009164e3d4435d81c700ca233406086430e861a240ce8177158e05dc0ce8fff00122c9c7a886bb038e01944668adf0182191439886570c861d0c34485d709aa2e8c74e8b1f033e06845628aa515823b9a5d1c175038e3e745714adf80121aec59388cd1ffe3d440e3806503d62adc19c80c115be190c3a186610d122bde0be801305112b7e0ce8009164e1aec46681eb156e0ce47ff8f51038e019406086430e861a2456f8ac79646067c0d08ac715523b9c14b828695bf17fc55bc5d7174a2eac74e84d5174d23367e884d516e91aee0cb85d70bb22adc46689a1156e23345d186bb038e019457b8adf03de3c2c56d4adf9ffe00245938f51038e01940608af7156e2b7a57bcab702ea3c9a55bcba3156d23364668fff00122c9c7a881c700ca3c040608ba30d7601dc7ff8009164e3d440e386430e8619840bf810715ee2b6a780c8cd1ffe00245938f51038e01940bd80c10d76071c32287310cae2b7c27981ef0d333e7434c4adf8c8a1cc432b86410e8219bc5d1807700123ffc0e380650bb207c47a28b1315be3bb60fe8f3d0d092b7e5d180d30196175c57484d515ca10e478083bf15bd2e8e35d8fff00122c9c7a881c700ca04b40f586990182190c3a186e717463bb45d34ba39ffe00245938f51038e019435d80c101a6032c2eb895988723c041df8ba2919b0fcc2d185ad12b223340f788cd03d63c3a793c8cd03d601dc0048f451ffe2db65938f51038e019406086450e62195c7ce8ad8919b067435d80771ffe00245938f51038e019458a819f0342030455f8a9d0c86153c7738743166e0a5c34488cc95830a5c7ff8009164e3d4414346bb832e259c35d4ab783c63c3a35dcfff00122c9c7a881c700ca030432287310cae19043a0866f0d762adc7b88b0c956f1aec7ff8009164e3d440e380650182190c3a186890cc201dc063833902fa004c1418a9f852e0b8a360c43b08691aee7ff8009164e3d440e380650182190c3a186890cc2031c065819d1ed61aec54486c106723dd40c18013020a0a0c560829700b602ca360cb0d033e2ada35dcf6b033a1b047ff8009164e3d440e380650182191c39386bb0c861d0c344866100ee031c0658fc106722db40c18f85002a004c54f8283052e02cc793840d154d3f060ce86c11ffe00245938f51038e019406086410e8218a403b8b73161a10340d08a930a9e2cb4020807c9ed700245938fff1ea2071c03280c10c861d0c344817700ee191439886470e4e1aec5b68f8502ea067432b8f6b03da3f047e28131159d3f160cf8f9d15593f067ff8009164e3d440e38f9d1f7f2b545438ad11dce196610a86589f3b01940984f8583422c345848215053e0a0a7b5cfff06c207c47b5819f029a17fc5634a9f80122c9c7ff8f51038e017c02b8f75153d3dae0048b2706c23ffc7a881c701a6032c2eb8b0d16463dd409b8b17077e10e25b6c009038e031c067821f1ed51b067ff8009164e3d440e380650182191439886570c821d0433786c1032e3e145b88ab1161a3cfc5b68f7195fa40325b6c3b30c861d0c37386090c821d04366862900ee3ffc0048b271ea2031c0658065033a067c2a78ab7165a015c0208f71016a2db421d840908420f7c03f8175046e00627c2c1971ffe00245938f51038e019406086430e861a2419c8f9d05060a5c7c24f9d832e0ce47ff8009164e3d440e380650182191c39386bb00ee031c06782111ed709841838f6b06dd3e1603b8f79818e0b8a793cfff00122c9c7a881c700ca030479386449eeb019406086450e621b6420483af07ed3dc606380cb207d2bf67ff8009164e2bd40e3806515f93cfe0048b27161a3ffc57a81c700ca2a4c0d085ff16ea2bf60f68ad50d0a3c2c1b181fc8d83034c06585d7083a10d421c84550c3610ec01b8fff00122c9c7a881c700ca03043608f0115fa2a7c01e8f111f2a077c58b4f1189e63c3e1f98f058b4616b42684f018c8a1cc436c83ad00ca4092360cfff00122c9c7a881c700ca030432287310db23c040f186c09e033ffc0048b271ea2071c03280c10c821d043148f011e0a2c5a780cfff00122c9c7a880651e0207b45838bb51e1e2aa2780cfff00122c9c7a880651e022b7c5438acd1e1f010c7ca4f019ffe00245938f51038e019406086450e62195c32087410c52033c7808afd1e0b010c204807c9e031a1418382609deb3d145ce4af79e8a2b6255cc62d0df101de00480771572002c5be4ab980122c9c03b8b671ffe2bdc19c8a411ea2071c03285d70bb2030432187430d121b9c55c8b851d3a2e1c57789a105120a1c21185fd09ae3bce10e821b166315bc72e4aef8672005c1444ab99ffe00245938f51038e019406086450e62195c7ff807715ee00245938b670672071c03285e30bbe259c58785ff171a07b456b8107025e3c2c183819d033e068455c8a97204e0b14773496787e6168c2d6895983be078c268495580ca3e1230bc61707f101de03b8fff00122c9c7a881c700ca002c4aa895900122c9c00580771ffe178c2ee85d912ce2bbc58683a9160b0ce44c4496783c601dc0048b2712b23ffc7a881c700ca030432086470e821c9c34b86bb0bfe3bcc5ba833906de0c1c8138b4104ea0a6416d495980ca)) (q (ReplayFast.packedGroup 6 0x2d4c07080d901ca0574789800a96a72db458b83f70bfe02640ea808d00ca175c06086410e8218d476e800b16fa16045d48b5302b91b0614d86c09dbb02340ea8b1707ee17fc03280c10c8a1cc436c86410e821bd40048ab11dba2ea47a28b9a96a70a6c23c86c18d823c021fbcb17001217fc1fb80e101c60364072815d16a63c4e5588f2516410fde5b685ff0bae2c5c74e809903aa023403280c10c8a1cc433f8f711e263e147b28e6708f210e41d683f69f0b02340ea80651613030432287310db22c227bad01d16993c4e5ab8f1317093dc604681d516da17fc03280c10c8a1cc433f86d90c821d0437a8b1700122ac47b28edd8bae3a7400485d91dba2e565d2837d071e2e5279fc0090bb22d3c79f837c9ed70c1c1c04ab18132175c5584f65801201942ec8b5d175208641c0830704b92ac623c80ff156210e276ec065081a02642eb84f507ea124c1d6843b086d2db62eb8b171d3a00242d185d90b5a17fc5b68b2716d60e0419184d096db3b7458b8f0b16d93cfe1c78b4c96db175c04c85d9052a00dc21b843b087211e41108291052e168c74e85ab0a8a07540468065018219043a086351e022db40588f3d9f1a05dc4304edd8bfe2c5c0ea808d00ca2dac7858f8b0cae00242ec8381060e3b7456a8fe916d12d4e5a9861b17153c2e04c80090bb2035c07180d901ca06dc14a802901aa11e45c58ee9154d3c0601e80a296db2a9c5488aa3151a10341358954962f13540ea808d001201942ec8f0116e217fc5d38381060e2c5c06086450e62195c33f8b6d1e152c5e07080e3162e2c7a793c0c905c93c0626a81d5011a3c0407180d9170e3ba45524f1384de183a787c581170d3c2e00485d916b217fc5d3838106fa0c1c7854f0180ca176404b8f009e170194777826f172e0e3c5c34f019e8e0a545ac82211676030413580411e261902779c62d0d153bb60328ee7876621f25d1c06510f9259e4b38f6496f30e3c5ce4b6d86461a14560413780ca17647a3829516be088409b8b4096a7038c06c8a9687ef019436c867f07ee10245a98b8116630864137825880ef01dc0604b179e4a2e1a34cc5d9012e0a54014869881130a6c04446998bc6177c2ec809705220a5406a82210d312c26032840d07f12b1600a83f4957f019400b83f6956300ac06a49679fd22e7234cc0f30599196607780d4826f0304135804100ef1914316807e8013065c32c85d70bb2268409b81e101a601dc072800906721a645d4400980122c9c09b81e115622daa32cc65901a601dc06c80e51f62259c34c8bc292cf04dc26a807701ca078c5e486bb81a61a66063849c8cb3259c09b46159552186c5e4415d97562ea454e84d502b906de5ba8a9316e6135430d8b70826f01dc07180e100122c3c09b8f45162504de03b80e101b22a2c0728b210c362c7c0048b27161a175c2ec8b15026e0ce41d889a1162e107c2328994826f01dc07080d915160394590861b00122c9c58680e3161e3ffc7a88b15026e0ce459181ed159e041c30a8b09043e0ae40db461580ca010410a8615051101de0cb86bb1ffe00245938f51038e019434c807703be07840f180c10c861d0c33086890dce175c32c8e9d119a2db4083818306720cec5218bab174e109c212801707720eec2fd8b31050919665718b6f174a041c19c818280ef1a647ff8009164e3d440e38065157e07bc0f680770cb22b14563cffb0cc12b160bf8181020e0ce456d465980123ffc5938f51038e019456380c080ef067456280090d762afc0f781ed0d3201dc7ff8b271ea2071c03285d70182190432187410e8618a433086890dce196474e8b6d020e060c19c8b15174e3f34213800700f92db656d8ae515de109a32ccba506721962562cabf03de07b45624b2d9e8a2da255fc00900ee1aec34c8fff164e3d440e3806501822afc7a281eb1ffe00245938f51038e019406086430e861b9c34c85d7165a3a745b68015020e109c5724b6d9ffe2db40044b2d8d762e5255fc6430e861b9c3308f51038e175c55f818102fe00544668339174a3a742138ba6957f031c06585d7033a233457e8ba5162a3a740cf81a1174e2afc54e8057084a10ec05a4afd8bae176457bc339134123368068b6a8c97192c06046998d763ffc0048b271ea2071c03285d70d3207840f18ab7119a030432187430d121b9c5568e9d148a2b7e2ff8bc4948b0ce426a84d715de0a1c1448423148a17f47794ac195d213545724aad8bfe2efa34ccaad15823ffc0048b271ea2071c03280c10c861d0c3308689158e2bdc5608aad158e1914398865703de13cc0e3817b06721a62563c6450e62195c32087410cde07bc0048b2716d62bf45864ac38e621832556cac103de07b40bb819d0d7601dc7ff8009164e3d440e380c7019601942eb80c10c8619143a187310d121b9c32b8ac50cb23a745569035163e2bbc21182870876027414b80b915152ab60ba8177033a07b403b8fff00122c9c7a881c7033e06847ce8aad150e153c7df4659833a2c740cf81a115862a8c2a78ee70cb22ce2562cfff00122c9c7a881c700ca030432287310cae19043a0866f0d7601dc0678b6b16de2c3456a8f3f0a9e1a1459683071eba09e4133853916f12b067ff8009164e3d440e380650bb22b7c0f880c10c8219143a087310cde195c5608ac515d23bb45914ac58012) (ReplayFast.packedGroup 6 0x2a8e06480cd011a10ec21e844117622a8c774805b16de3cdc05b4007811a01940038aef00fe2dbc135898f16712c5e39886d907f12a9e5a28ee91521135e206808d00ca135c5d581d50c2d135e046806503a62c220bdc40d02eb019477341378012176409b84d702ea035c07080e301b203945d18b17154e3c941be809316420e3c23e817a9e1f2e942678adb020e07447864175826e175c004817509fd3c2e06086410c8a1d0439886290db23b9e7a5807c9747175c5d48e6b16292e6e0b885d903923eac58a8b9586460e02596c5d71cd63c945d449678bae10e604c843882f73c5406a4175826e120c0ba8edd02f622e62c08b8482f700242ec84d7026e120c5ca817589ae04dc241847d0b56168c0ba8ba902f62e2c0058b5d0a8a09bc45c417b8012176426b813708fa05d45d4837d071e2e6a0bac4d702f605d4005858116f905d609b847d02f605d420684810906023403285ab0b4615145d18967165a03025d1c065170e2d641378f7c92cf191439886d91dd905ee26b81370902259c0bd8ba71e8a2e5a0bdc17b02ea03240468eed0dae0b8c3a182970d120a1a0bdc967026e120426b80090bb205dc0bd8ba3174e0e041be8f25060e0c8c1c18b1f146e2b925d1c08d00ca05e4522c0c10c8a1cc436c8ee692cf259c09b85a3090616ac522496789ae04dc0ba8481011a002403285d902f2030432287310db219fc79f82191dda09747b58ba682eb135c0ba8967164e002c5b54967826e05d424084830b56168c2a28967165b05e47c6496792ce3c3a55fcf8716cd05d626b8175164e2cb45b54175826e120c2d585a30a8a05d47c64ab58bc2177c04d844108e617644ca417589ae023400485d902f205dc55a85fd02ea3ba45b5837d071e2da20bac137090205d45494ab5826e12040ba8b708bfb00f41d98441014218e439886d91745135e09b80090bae16bc2d185d906c2135c06b80e101c603640728b17157e0ce45538093156a3b745df85fd1cd62c7458584cf065e3bd456745fd86c213cc2d785a30bb23e7c2fe8b5d065e3bd6185895e9dbb11f42418bbc956b04dc00485d7156a13fa5dfc07101a92ad609b848115692a9e2eb8aa71cd62a2a58bc5d7161e39ac5c54abf8bae2afc7358b0d1dd22a2a55fcaa71dd22dca55ac4d701ca0364071813700ca11f45e18b8b154e0ecc7748b73067208743a186d707ea176403c8886843b198434486e7043928fe1f98b1689af04dc00485d71e52135a51ac413092521f61c2898889af21f40e98137011a019406086430c8a1d0c39886610d121b9c32b84d7043a2ee42678ab515c917f67cf8ae682bb074c046815c89af04dc00485d709fe21f404681d300ca030432187430cc21a24373821d0c8a1cc436c8339026e11f45e1840d157e0a0c14b8f0f05130324171421d8672074c04685d909ae2bbc21182890f9a0a1c21d856f0026085410e821b052e17f40be819d013a397451a8a3f00b202ea546c339162d21f609b887d09022de243ec1d3026e023403280c10c8a1cc436c8657151a2c9c5b8887d176b2dbc2678ab515a921f65938065076621f45bcc0091683175c27f487d88fa21f45b94a8d83a604dc20f8175151a04dc0e9808d00ca030432287310cae2d045b6c06516ae133c55a8ad29683019406084c1012e19043a086970c5217645c2826f16820a5c14982210d362ce25a0c5d705b60e142c08b1d1cd62ef2546c08d03a6019406086450e6219fc36c896716b22e1c1378259002e0fea4b3c08d07661a0e03283f78182191439886d907f505d604b808d00ca030409b80090bb2263c7748291052a0a5c10881750ca60fdc5dc46538bae120c27f43f78c861d0c30486410e8218d4046806516722a8c02083f682eb023403280c10c861d0c30486410e8218d434180410ca62d6454883b302e9194e03286528d07190c3a186090c821d0431a808d00ca2cec54683b3007a05d60ba809e883f02340e980650182191439886d916e22d143418b6f099e107a341c0651ee51856185879a883f2b540aec10706163eea09bc15d083e04dc30a86491756259c33dc683011a019410c867b16da0812324c615011a074c324461581b2039430a46498bae3a745a080650182191439886d9177e01941fc413782ba107c0468b7516f219245d581d3026d2de6785841e826f02647a38b5f1682175c74e8bbf026e25545b6c26f17192d062eb8e9d177e10242068bb51cce2f2209bc5d71d3a2efc04c8009026e2ac42068bc8883f057420f80e101c62c8c5c68e7917392c5e2d585a3148b1764307c545135d107e0ae8bc5083e2eac307868396be3bd4005460f82ba19245ba808d02e2176433d8b8d04de183c7f588868cf700242ec8b7906f91926046800900ca176404b8f471df62d7c14a838106fa0a5c1088221060e0e0c5a0826b04ae1a0c33d87150e82192434b80c105b607245c68f251645107e0ae808d00ca074c06086430e861a24373841f164e29145ba441f82ba02340e980650182190c3a1868916be107c5ba833904320a2220fc15d16be02340e980650182107c58b4b538182191439886d91ee52c5e5c6826f012e01942ec82950422081220fc0970c861d0c30486410e8218d40ae808d00ca17647748291052a2aa414b8211007a0fde780809f083e05d60ba801882bb002458b83f70bfe)))) (q (q (q (ReplayFast.packedGroup 6 0x2912003c1370bae22ac09b80070bae01e44f143b982a20cba19dcf330dad05ce1c289848263259435840b9870a1ac2004c5d70c39001e00381370676002400586850bae22aa004c33b077204dc04680650bae1ba406086430e86198434486e7001204c457e8ba9174a3a745d38b39084e109400a8017087605fc142819d052e0a6c54e80f3017104c600483b90dd20234032833b0182190c3a186e70c821d0431a81370bae04c45d48ac5174e026430d84790d822a72098c13100130ee4374808d00ca002459380c10c8a1cc432b8b6b16d205cc09b8ad90bf905ce0048b2707722dcc5b586e9011a019400380c10c861d0c37381370bc6175c2ee841f12ca1ac41d48e6b02e5107e593808d060e0c6c51c41738bfe1922004c3b90dd20cec046806501821914398867f0fd60022098c13715f900260b983b9000e00240988ba9087e1a645b5413182e60ee4374808d00ca030432287310cae04c45b68aee82630ee4374808d00ca0cec09b826f026205cc09b8fd1083a107c2fe4131812e030432087410d2e17640988205060e08444b28293052e0b6a3f5c7eb06722cc45a747eb826e175c2ec89a08dd3074c0e48ba3153519ee21d849886770ee400381370012175c2ec8b8b148219ec0058b490dd22e1423d869916ce2684455833b04e609ac4a08a2305fe17147d646e980162ba233dc00707722e2c33d847d16f10ee62c083b88d0b09bc7ba43b98772001c45c808d02e2019434280c103aa3d8c2678b8c8d0b190c3a186e70bae3a745c38137011a109424589e28cf72df42ff8b8c877304dc0038173164e002c2c085d70bb22d8c4d0417387e62ab2003c007001205cc1dc81d317363c945968a9a877305cc0038071026e023400480650bae17641dc86e907020c1c191867b0182191439886570fd61a1233dc08d00ca030432287310cae1a1423d867a8d0b01943428ae68dd30ee40b98007164e01c409b80090c2e1ba42ff8ae28dd32ea407f8b3a8c2f3b7421f85fd8bfe290a21fcba908f62e921dcc007164e00242ec83b907020c8c2fe8f11168210fa2fec3b9000e00242ec8381064605cc5938137011a0194788843f08fa12042fe8bc287770eec06045fd81822b141ddcaa30c850ee60b98137011a002403283bb0182190c3a186e7077217fc4ac43bb82e6023403283bb018217f45d4847d175517f632187430dce05cc09b808d0c9211f42408ac517850eee0b98137011a002403280c10c861d0c37385ff07732ea45588b1282e7001c0388137011a00242eb85d907760ee40e981d117363c9407d8a9b15b60354267809301321f1c5d28a9d174e05cc2fe43b98772001c00485d907020c8c1838f450c2d0ee61dd800700121ba41dc8ae31756194c5d24ae3964e04dc00485d709fe290a56cc0651769290e2eb85d915ee2dd21dcc08d00ca001c37480c10c861d0c3738b27026e175c2ec85ff14862dac5d28e9d07722e9a374c3bb011a002403285d70dd203044ac84ff1755256632187430dce00242eb84ff0c9304dc0468649158a2f12374c3bb026e023403285d70182190c3a186e70bfe2b145d3809912b10eee00380090bb20eec1b08f2507023d145cd83070646185a33dc68515c5185e04680650182191439886570d0a2b6221fc67b16e90eee30b83bb03a62a6c2418ba48777185c0038b27026e023403285d70bb2030432187430dce1ba45218b6b174a3a742418ba717560ee621389a1084a0ee41dd833b0bf610fc72e46e9800e2c9c30b81370bae17642ff8af716ea120c5b74617826e0234032840d0c2e074c54d8481174e0ecc2138b170dd12c4e5d38ac58766109a30bc40d011a019430b4a9b83a607545d547eb81fe1fac06a425b8a02286a003c007001217641be838f1e4a096c0e48b1284b7001c2ec800906fa0e3c5a68009000e17641c0830706fa0e3c1c18f25011a019406081310c8209ac3a08b13166a19bc54d81fc8263096c0604007800e04c45d480ff026e00245628ae9174a01cc59dc0d51673175c3f54ac5800e04c45d481370bae16ac2d1847b158904c60988b79026e175c2d585a309062b12098c007026204dc2eb85d9155a2bdc03980090bfe2f245ba80ff09ad2ab609b899f8bae16ac2d18ac48263001c0988aad08f617fc5e441318b56168c1f9854515de074c046806501821914398867f019a04dc2eb85d9133e0ce41b585ff16ea3dec12e4007800e04c409b808d00ca3c3c574c5d70b56168c1f98ac58a8a2882557c6d715471d0c3734007826200242eb800709fd135e04b80d4886b026421a400783a604c404680650906120406086450e621b640038b571dda2d62003c08d03a6019406086430e861b9c3448481090604dc003840d17722a8c2124007811a074c03280c10c861d0c37386890c821d043148483090204dc26b8bb91546001c21044d7811a074c03280c10c8a1cc436c86430e86198409b84d706722b140c144d7811a074c03280c10c8a1cc436c841f131e2554776826b167504c609b808d00ca175c26b8aaf17562e940ea8e9d174e030432186450e861cc43738657084e0054264813115b52abe26b8aad15de175c74e808d03a6019406086430e861b9c09b8b39011a074c03280c10c861d0c3308137002a005c0c18339040a057413585ff155e05645744b39884e2b7a577c5ff16bd) (ReplayFast.packedGroup 6 0x177c16486170172175c27f80690672074c0468483043a1d0c3218427147e2ef234ccb0d15260e14141c1a1107d05ce00385d914be29540adc33910f902e600485dd0bc60ea405c828302e6056c57746978bae17645a48b6716c61f244d0898906ce08743a1867d1f9519863308a7481132c2c0448a908cc3059c5cb465782ce2e720dbc5e30bba059c1d240b98bba178c00483a90bb205cc14180b9067219240db84d510fa2c8a0dbc5dd0bc60ea42d785a3036d19262d785a3171a17f626a81b7830217f409840b9813617742f183a9090e16bc2d18b67161a06dc05c81810bfb055419742838bc617842ef85d90592070414183390bfa185c26a8b2301122aa230bc5d70bb22614467838505362a2a2fec5d70bb22c3c54b8b8d0342135441842838bae2d9c5498b0d16ea06841c284d5107505ce00385d70bb2297c5318a551ce60ce40b941818bc616bc2d185dd064e0e94098415b81da01a40e9808d02920ce410c85fd0c861d0c330868905060a5c7c7815b033a06040be8107158117f62138b8b1642039c0604427818203ac0748b0e82b703b47c18f8e8293175c5b38b0d16ea2dcc1c284d50a02270a004c3190012032c00385d902b629ac0a488cd16d505260ad8009169e3ff40038a6b0292071c06380cf084e17f481a8f4100d2001c535808d153a036c06086430e861a24043828500a60a7c59b45fd800e29ac0f881671725109e06381df03da1b020adc0090196001c2d785a30bb2056c53a8b59084e0cbc572830b0d3223345b8442782b6001c30b8a7482b7002406585e30bc216bc2d185d90c920cbc2fe81e302b63ba414a81c10dd2001c52e8a5114aa195c523415b801217f40f185af0b46192419780c7019e109c7a0815a8d0b01a47d2415b8b5e168c19784270bc617842ec81c10d0a0ce47fc88351312056c5444685968a2a4c56a8b0d0caf0c2c0d088268bfb16bc2d18649065e002406585d90bfa0a5437486e68bfb403419c85fd0cad192600481ed03be031c2f185dd0dce05541d382e4829300240a48ba70b46001c53585ab0a8a178c2f085d9133e26bc26a8177175621845c981e30c1f05840df41498b4600242d585450b5e05245ac86490d2d052600485a30b5615147bf808d038e031c06780cb0bc617842d785d912b20cbc4bf81e302920a044c78ee905220a540e082970422183c3428b5715a62c2c5538b2b0766041c0d0804701b60064358809e8d0b001c1858a51159e2b44543868501b62bb413682048c1f175c2ec895d12ea05dc41241498b4616ac2a285d90292183c5a28339135d25fe78289598b4600242f185af0bba077c0f686e702aa0c9c1d3861d02611a5e197869715c919260f68ade8c1f0c2c7c6833915a9109e0038a5f06721922004c00915f6183c32984268c1f00245798afb0b5e16ac2d185450c1e0cbc5668697861625fa307c009000e294c0aa8af8801317640048097052a001c30786e914d5183e04685d90012025c14a802905220a5c774898f03a61a5c4af89590c1d25960148021010d183e003860f14e9257e07f847b01a9256600480970bb2233614a86e98052008473e460f800e2974034860e8d2f074c04685d90012025c14a80291dd216bc2d18697065e233445c86e916b22b945e18aa501be0572374cee9012e263c2ec8291052e0a54014808d03a61ba42d185ab0a8a3dfc140897f12b22a9c5ae8b2b0882037c0238b4d1f2a059c585495986162b9c543836b1569233604681d30b4616b434b84d08dd33dfc0038a750c1e22e437346979efe17640048097052a00a414882971dd2263c37488b902ae1a5a45cc0ff0fd711f406a46e982ae1b9e00385ff14f51ac656186388d2f001c53a860f800e29e452c8a47008e110406f825b9d7e028a004c5ab0b461764004831903a6074454d8adb099e15144cf8179135d00267a880070bae002418c860f0d2e1ac453580f71726059c12d84ff0d83001c53583f300e6175c55b808700a2013c77c8a8910a9096e241825a8d6316bc2d1832f0bb20ce43588b591dea2b92358c3390b5e168c19785d70bb21a6436089a10d32175c27f86b08d83120c2fec5fd0d631354560830b16bd1a6619c86568d2f001c34b8a6b02da2e4a34bc60f151a0c6232bc5d912bd192600385d914ba3bd4528460f8b5e168c004832f16d62d1456a830b0292130480641498b56168c2a2897e8013192418c860f029e192418c8149099e0fcc30785d700122c5455b8f830cae21540d08a9c8013133c1f983191ea21a5c2ff80088d2f0ce426785d70bb21f244d084d5043a2c8c3a186430182036c32b8aa88293183c0a785a30b56151430785e30bc217645468ba515d226bc0bb814910c1185e0aa8b9684b71a5c1f9847b0d32096c5d58b5f16462f24521806901d23fec10e425b8bae135430b85ff04b62c5234bc6970d332b7c5d346978d2e2a345d5469789aa267a342cedb0ab9183e00385d70b56168c2ec8a6b0672268473984cf0c1d19fe0038a5501d229e2324c00714be053c5b88b4500d2001c52f8f51161a192406080db1526195e02780f700de021a324cb4500d2191439886d9119a133c7b98b6e8c3b13545ce4337866e3ecc1c7832a832f019406080650c39001e00381968c3b098432283071ed910fe185812e884f17fc583441f8daa18a209bc0650122)) (q (ReplayFast.packedGroup 6 0x1c5314697800e297a349c00714b91a260038a588cc3001c52a465f800e294232bc0071495194e0038a468c93001c5294647800e29aa322c00714fd190e2b885f88c8322bc03d461d852e092230bc08d020a067c0be460f8c0617e22cdc72b0d2506f60718f1c837706f42fb81ba887f15d4162442781ce0e1416d43b983a60ee44bb81fc8773074c034843e875314941f543379f6e140432087410cde0b5410042939ece1ae20cdc7150d79021e00485af0b46021c7438336829f0a4c18c40878336053c0048ed102b6013c7728ee3010d053e18c80090bb2066c1c081ef1da23c942f185e10bae07040a783b9075221521dcc0090bb20e040f7861c829f001c739814e8753058c544419b8b5e168c0cd8ecc8527175c79e8a20833700242ec838f0f7e0df20a7c00714aa0c642f185e10bae070452381a110a9030631a80898e82197a004c089172e00240448b9280130024060814f02d20a4a0a7c08902b600240a7806d0336031c043419b8012053c03680950bc617842eb85d91e36066c08681c501da021a044c0c10012001c044816714ea29ac149c09103ba3c6c0d6819d1e723a1c0038a6314a23f0c5238a4b00ce075c02282931d7e027a149c007052e0a6c1288a5e8113001c1dc8007052603040448b270bba178c1d4800902da0244743800714c63ebc528806703ae109c52581031e19109e0038a5f14c6178c2ef8ff1148e0b2414d9002877305b4535429382da29d2103c103025d0306044807100123a1c04a85d70b5e168c2ec80c103ba066c01982611cf20ca2060c00901822e4c0b8800714d603dc141820681830224593807100123a1c2f185af0b4617742ef80c1074e0ca481087291fb903060048171040e030407b828281830224004800714ea030407f828386620b9210ec09503d222e2060c007164e297c7438a5100ce29540e680910cfe030432187430c12001c7438a5100ce024404a85d70bb217fc53d81e90ca6066c80f8a730202043452c83b3149608540258018836f176414a415b800e29a2044c0091d0e16bc2d1832f0111053e02880950bc617842eb85d9201104c6033806915a502260b8820680130c640048b9300120a4c0444009826202242d785a302b600240b3814f06520ee2004c08902b600240db415b801202240038a630bae185c3734009801201c40448b270292178c0ad85df043a0b2c02780fb010d087607d82e2829303ec0a482e482b7059c0ad417383be03520adc0710b5e168c394814f06510526003839f14d104c60048089000e2c9c52f816716d102260048b2700e2001c2f185df011205245358b7d026203e4043805100a6013c77c82c51f522a2440641318292022409841498bba178c04483a900122c9c2ec8149170e2c7c0ad8b708293002404485dd0bc60ea40b9814905060ce4213821c8523087c127421d81f20872141c0f90bba178c1d48b2700e22d9c58683851e822c342f185e103820a0c5494149801202242ee85e3075205cc5938abf0672109c0a48071010e175c74c4149829217fc19c8b8d16460e1414844278bb201440278ef9151220d210ec071010d05ce593800702e6298a044c21d0012001c0448a6a843b08740038a750112002210ec009164e3d4404481d3164e001c2eb85d914be295419c89a10f9208743a186430dae030406b80db148e109c5398007164e297c19c8f8d0a7229fc2ec859b0b56177c44382e30a9a0ae429489aa884f0ecc2ec87c907f50e9606086470e4e1c4c27c408981ee0b9407b8b270bc617742ef83a701120e9416582e2874b03dc0388f40811301c4198872880130c64044903100110a4e003816714d500260448009011a2c540e48b9316fa2c540738b4f00d2030432187430d12001c535806d026203e41d2808716d6007414943a5800e29ac2f185e104320a1414b829b153a183c7c7429381f201b42f185df0bb23d840438021009e0b34149413196fa16045d440898012175c04481311cd6109c7a980090112175c0988e6b0749185e7358180884f109c5bd43b98bb20ce479543a5884e059c0c0c0071ed104c60448131000e1982098c3a50112002400381310cae29ea098c5af0b4613540c083b90261109e003816714c50e962ee80090bc60e9404481670dcd022600485e30b5e168c2ee83a90112109c5c38b1f070a17fc5e281ed065e4002213c0890bba178c00483a9084e07b42d785a3065e3fe480044278bba178c00483a9000e109c3248a62852317644c440898012074c04685d701122d645c38b1f070a039c30b85ff178a0a442fe4617970e2c7c1c285dd0bc60ea42ec8b0516e1022600485d70112185c21385fd0c8a13fc23e8fb88c8b175c32284ff08fa3d22322c0e7070a074c04685d7052313fc03480970bb211f41488297056a16047758269167d10fe083843e884f002421380b90dcd109e2ee85e3075217840e086e7084e17fc5914427870a109c1418aa88c2f17742f183a9000e298c5a48b0f084e2e3430b804f01da001c73d8a628c2f01a40e9808d152e036c06086450e621b640ae8ad7099e3dda2fec0970bc6177c2ec8f2d0521109e2d785a30bf902262ee85e300120ea434b8173011202e60768f42811300242ee85e307521a5c2f085df0bb20b240e08699011202e42eb8e69001217742f183a90d2e17840e086990672) (ReplayFast.packedGroup 6 0x27c385825282fb0744083817c974f1c743a54ba581ca2e6a5d1c103020e31a25d0c6090c552e7636183889737019c7864b979de6094a5c9c29b171b08641294b8780c22dee292824e96f3018401c4b758a2217342db40a985ba0d6c2ba80a9059102ee29685710ae602ea5b9c0c912cb25941314b5f88fe2d7a5b8c1cb174204d25b7c1e706920de25b6c34905192dae1b0828106992da675686c496cf0dc4178834c96c713c405881c48eb71c743ad4b5f878a100a1f8c66d03510f9e1f3802307e12d7639686210b112d6602d845d16af0efc1f44b4f85d21a9c17f4b498e0a1d2a5a2c4f50a092d062dc86ee967f1c04390851d0b2212ca1a0c36506812cee0c681c29673050459bc5cf09a12cd62e7832896630ba41b38310965b1ad475690069657173c0a08328964713cc2734b1f8a921742589c4ef16252c5e335874a962b1c642814b13831a139a586c50f00712c2e382873d1d652c1e2518b058e1a2bf638184b495f717147594af98e6a3aca321c4ed0b82190a38dc7190e361c0457bd011096a16347594af38a1e143401c4aef896a12cc08d83cf038a11dc0f984870a0d2bb60c68ae98952139a573c3570bf12b9611e838895c7047c0d4434385d60d0a56fcb011d652b6e3868ad9a0223aca26ec4a309b92b5e03486dd1f023bdc7c4800f04b12b5604886128cb3024c32c4ad3803e0922568c4f11d560d7406a809303812b3e27684e88ce307f4338809e959b016c05a4ac58c6e1b5a561c3f5083f107c03f47eb83c603f43f54ac180ce3dcc74a812e957f011403380db156a081c55bcf4f0c692ad60d2809e95630e141b74aad8b82093a554c385201e066c1b74aa781ba1114024825a954b010c2048a9d87ea107c03e404f809e02d227dc4fb0952139254dc1e50226064a54bc57508e92a4e04f867103fd2a4607b8a8d80aa39ea545c1d7061604ba544c0df0092112c05143c981fe0b8a1e3c3c9078e16da543c38f14e929fe1d1839d0bf129ee23d840294f3084c34d8efd04ad29d607f82e494e73a2c1814a6f80de07ac06a439b873617e2535c03d0826112c03e8a698d420282531cf4f1e4105ce037817294bf0e543de4a5d86e6035252cc06107d119c631b8670867b0bac19e4a55919e01ea529c44b0141294601e807a94971934337812303fa0bfc76186c3070d291e7de8f0304b929167498610948711ec24b4a4181de1272160c2c1057e17e251fc97703f928e67da8744919f233c3144a35877a0fa2510c03707d525de4bb8fbc9387184c79049af9d4609224cfc19d0255263e7de8f9102fd26260148248930b0cd41bc497f866a05f24bac62d00fd257e1d783f4858f07440838fbc85870b1c2fa82c292bb159437749599d263ef231dc107039218e431a863b1ece022433a812f02fa07f4183833507060de2467cf4f0e4d23361de83ec915f18e47b38fbc90fb176c364838887870f0c1e085b690770164160846b016d20c60ea86128eab1d2c38e85028ea303f424b474f8de61d2a3a6c4a307ae12ca196c5cf065d0c9619285a90659065e0388196866f03ac19b425b8116096a102c06904091d2606d8f948e8f01cc747460780d6181a3a1c1cb1eb91d061e28e908bab023c2ea473981ca28d2398c09115891ace04586b2840f072c103472b80e6257a393c1cb1f391c8e0458f008e3f175c744407f80ca01fa03dc06500f50206032808080fb019403e408380ca020a0bec08d02f9095e03482568147022c0514285811e0a120bfc08d02fd060e0468182813f022c04f44238122108a1fac06b07e90fee03583fa87f301ac1fc425d80d2097212cc06904b104ce0338132826b019c09a412f80ce04ba210c0910841109604884248143022c050444d891a1132181c5bf06050c062df8300860b16fc18244b98b7a12e225bc5bd096d12d62de84b485ff16fc17f44b38b7a12ca143c08f050d14762dd851c8a3f16ec28f46ad8e721ab2377c7490e8d1b963a486ee8d231d2434846678e92199a306c7310c19194639886508c271d0430946058e821812365c7410dc91b2636586c88d6f1b2c35b46a78d961a9a34ac6cb0d2919b6365866c8e3b1c7c38e470f8e3e1c3a382c71f0e091bce38f86f28dc71c7c371466b8e3e19aa378c72b0de11b8639586e08e2f1cac39145978eaa165a35fc6bf0e2d1bf635f86fc8da71afc36946758e4e19d2304c7430c111b3e3a186ce8cf31d0c33c45db8ea2176a3a5c74f0bb51d1e3a385da8e5b1d342ed46198e96176a2cbc72d0b2d006630c80188c23184400c460d8c1a0062304c6090031181630280188c8303840328640904b01a477747c9820e019c79d46178392185a394c5bf1fed1c5607c8e6e8863026421840bb812602ea05bc093016d14a62e0852884c301c41304433813210ca21bc099086d0996038826484c701c4131426780e2099a14ac09705290a3604b828c851f025c147434f8bb20d3a273c5d709cd13a62eb84e889cb175c272440380e6100a05ac093016902ce04980b28a4f1704293452f8b8214ba295c5c10a5514b62e0852c86a317641a8434d8bb20d320cac0950329064e04a8192833302540cc44eb8bae13aa043c41d010d06de04b81b68e27001c7d346e980a639fa373c0f91ec11b660038a7a8d83001c53c46bd800e29d235cc00714e51ac60038a6e8d33))) (q (q (ReplayFast.packedGroup 6 0x1b42eb84ff0db13c3639a8ec305fd3c06036808b01221d8c5eb845d189d3bf6039806d189a102c6294ef980e601b45fb840b17dd2b0e00b80051585303e039806f00da303c2058c08984f01cc0368c270816307a772c3591dc93bd6021807d07be1b3c3154bed80e62fb420684131a1d2fb6039806d17de10145f64ef3881a104c7124de58aca0ce26f1c5730bf1370616b838c954b0ebc5524c3980e601c40368c391b8209d46f14dc380e201b461e8dc304ea3792777c3831b3d31261348c4896c70d7c5b14ee589de06340df4edd9d860c02758c1031735398627883e89b3f03141724d7389de17e26b4c29d200d30be038806d1ad235cc6e18273185d35ce038806d04da09e461e4d6980e201b46318e0104d637726b3c26f04d637226b2c01707f5358e28585429a3f01cc0368c4d04d63742682c01b0052093a3d5c7ab162933ae06880c509391db62f8876c99d30084130417b8c5e1b6c0bd4ab1839a2ac266fc60704b133761788c9586ae0d3a060c0df03aa068c26a8a5301823252669c4ef038932ee109825892eb124c4ba86f899630acc1714c9d88ba32661df8430992b04140d1817e992703747c444e189c23aa2648cecf04c1323e1ac8e60830713540c14c8580ce07648074ba783ae04ba5b3c4ed085613ea4c7c1d1020e067c4c74b1f86aa2d9a3e2c5d906aa17e23e0c5cf0b6d1ede0a085cf0f6913ae2c6858f09d51ed625484e516be13423d6c1e109ad1eae2b2854b07b62cfa3d4c72d0de2114a3a7c4f509b111363a7844c8f470d7c2ba80b105911e761b383888f3316fc6474797986a37ac2048dec8f2b186475682fe804b00943e6478d9c0a330414d8e0e804b00943fe476b805e098219ccba70a090aa638284b2804b1e8c19c87c1004a0aa23b3c4f108e50aa60a387c10b8e16e404980970ed63acc39a8ec30dde1ca415482a11961009617785b9019a032c0128093012a0d7410581c103762b44277811b0ece0c0435385db0ade1f8a19cc3390f6a1e8c2e385b90ad22b7a19cc7a3028e0ce23c2c5690ddd0ce619c8705033a024c016801d0f62047c09584b50b1a3acc63a8ed10e691da6377873515650ce639e8e590f81052e4bb8200828f1ea40a387fd0f0a1f340a5879706721da23bdc5c70ee316e456f476985de171c3cc87690f2a047c3a9c3010d4e1cfc75943398f2e171c1ae87991d661cd4380820b012602540e081bb09de046c383879c8623046c3b8414b8f82052c2e385b90622158c3d286ef0f1a1cd458f431186b6024c00e8097005e093c165414b862200bc130839f071e0e841ad8093012e02542e08573059617e411983390376052c3bd433982363b942e384ef1d661cd476187010e521eac38387ac82971d4c3db833902950c461ad8093012e0b24161857306211ece17483008f0b1ff464287850f651e9e08d81c28f0b1e142e387a704720ba43e282fe87e30fc42ed414b812602540a587b6991f3a2c3944c858ffa1e3c64282390f6132163e085c71d661ec457bc7351d861ca23e2c6a70e7e1e023e1c5c70f4b16e43d24753812e1d4c3e181a1034633a23e1c7530126025c638819f19311ea60658099070200223d2cb010f0315542e847718b721d2c30c870515ed1d9e2dc87a90f561eb42b78edc8e0f128c25a44eb896a0c0414ec6a70e0d083e00e802f0491052e3b3830b19a6347c0d28c84828f032c3e2820f09d60e040a587810126025414e8d73028e367a0a5c78102a2052c3db4767812602546b18cdd034a323a275c20f0ece13aa3b6caad05951d9e1b587c28ea7024c04b8095192235940d28cde841f13ac107836b0f81189616480c305c90de628585b686230074017824e841f1f14275812d041e1db42e382ef0ece155418886250ba1083e10787a501960e041bc46ab8ad21e8a1bcc3790bee17a43a943798f6e054414ec093012a32ea107c7c10f4a17dc2f985b90f8a13ac0968093012e0bbc2e3820f0ee20c4435586ad14761bbc3628e57070e0b3c14e82c90ed1083e06583790f8a030c049820f0f6e052c6cf80951ae51ede0498095193a32523d2c7c509d604b43d287b719d61db23dbc4eb029a05643db815319251e9617782eb0f491ede3e784eb025a1edc1778ceb86d6171c7774c9d9a0a33ac0d18c9c8eb33ac43ac4c95992a35a2671c6a719c533861d98ba0992705dc04980951ace324c0d28ce09ddf0c4475986258c4a1cfa775c73d1cb13ba624e84729dcf0bac75a4ee5805a00740954ee389ea136a3e7c099012a1f1e25484e88edf00f403e86a10e4513ae275876f0f8b024c04a814d02a606ea275c7b3013202543e785c7097e131427587c50f8e128c75987350e0212d408f87a69dbb128c57ecafd0c313b6e5a484b28ba716e42e94ce38e7e174264acce3034a3252682c19f034231da65dcd731976068c6824d9f997606846cf48a5844e098a44eceff025d0f66452889d07b2224a768c5bf1d861bbc15483048bbb17942ee8ea3845a08bc2db4e99843e098a302c06904261812748c3b307f53a3e2768ae89d1309ec6fa4e7f81ba039c5e94e7d83ce0d240c94e7381f639a60f180d49cbb0abc5e4c22105192f1625184da97872c0472c4bbd85aa39925dcc6210e752ed607e80ef18fd107e20f83f8976300f422080a097571354210470b85361c2a5d4c2190e17) (ReplayFast.packedGroup 6 0x372a4c4c01b1311307e062839b05bd30760368073061231340b58c1f19d63174074806d00e601bc60481cb02062fde7de8e9300c6123c3b28fd8892306942484bf3818a006c15a80b297e3023c10c860894cb0114248c0db0141030602680c086130344062849d09220c24039806d14ca3134625840518a12996184849102ca29925f7c07300da30746118405183d2fb6039806d17da315c62e841118bd2fb65f28c5b080a318a5f5c40518792f665ed840517b12fa66228405188d2f9e037806d180e10146064be588163cfa532c06d17da2fca248cceb14ca104c24880731c56059468a4be38b9613425eec2a3014529960398309092238940b28d0e8923103418480d1018a01cc248849d1e1d12461848409081a05946758d10861b13e435f865c861300ac00d83e90612059418643b580e201b461e80e9182d0cde79b83a0861b12440368657061a0cdc1848bf500e201bc532840f17ba33ac66c8cfd03b20ed463f846908ba11ac68c83a11a0602440318f3a876b01b432b8bf519d610ec5f18d031e6e0ed41d0cd9f07370e841cd43b58876033c031802709e213b40b5819519de0ed46734be381b200f4031801b005236b412d8cf5052e14941264bdd81a2031468d4a6580da3d0a248c30d066e0c24036840d08162fdc532806d17ca14945f1849117b92f960458091179e11745f84bdd80da01c45f2821300de2f740ec80631f123f24102825d04d20c2c5f38c1b17d5299619b840d081601b42b08bf6866f0c340398ceb14ca3454247807300da2fbc20b8d1700de335c0ec80e500e233ec031833717d23e2431685610a4a339219bc07300da2fbc20b8d1700de335c0388cfb0056006c64e8ced066e0fac292876519e609ac3a1433780e601bc66b806d17de0764072807119f6018c21d833718f611746898ad50c523414672c69b19e50cde039806f19ae01b45f781d901ca018c045803d1fb2096c33a833704023bbc6804c9d89a601cc0368bef00de335c0ec80e500c60e9406280730036022c048808d18f6344c67281af08ba02d260dc38f1b3d2fa606880730116024463d8c9d1a2529960b28308949301cc03785b10b4a1342371c0cf004e3aa41ac8194876b03841da44198dc61062184cceb00da01c40378a49061234246288d471be2103c71a8d0502be374c6d1804104d6038403d86290daa3d3c393801507f50c261868a4900da10342058be902be306c074850100da01bc60281d90056006c1f4843b1e0229940388c3500c60c243f74a49861a01cc6838e2b02be3684280806d00e631345248da08c47188c2594f3d8ba23b141804f3b81c609bc795c613173618a4001807a97772eec2098bae94f309ac53c4ef9859e09bc61c4ef39d922aca6e8c357032536b6151825a9ad709a41024d1f99c61eca5fac02b003617041f64be1818a0b8a043c0870d792f7e0c682f1069d292600d80e100e601c40378027081a105c6a28e2d1bda072c6828dd10d3618bc33a899f03fd1fb6015801b07da15c41f447919b4610346d045979b5610346d6430d8f221fb42cb8791061a01cc038802b00362f7c52483ed0b9614842a24a498f220c342cb8a4901a203140368be11896101479e4be182ca0c325efca490fde01b40b2855318a5292606880c5081a103c5248165093a38d2524c40d01a203140388a4902ca341424e878b1be209ac6e94a49881a03440628073093a05947874597861a165c039806d02ca31347798f2a8f3f0d7c3cf45978f220c342cb807300e201b40b28c4d1bda105c7168d051a3e1e2a2cbc30d01a2031424e807302ca38aa25dc30b1c7d0ede015801b07d10c363c8830d00e633ac68a807300da2fbc20b8d1717da01c467d8d05076e33ca186c0d1018a0c34206840f1a360c343c88ceb0975130e137878a897710242068d110976341467a44bb80e233f41dbc26b0f150ed60d08d6a8703233c34d430d80da0344062830d1df212745f9430d8f2201b45fa876500e22f940378bdd14922fa432b80cf00c600ac00d8ceb17e62fb40b583ed0976130c5f085210b6e072c0748f1d16e23d7c5f5830717be0d1c1c043099f123e041fd8015076e0ed47dd830d061217442cb87328f2301b424787911e763d0e6758bf29e831b6c7c08e931f1200347de4f3f880e316279ec49d18a13cee3c880d1018a127479d4c498a1614a261fcc49187d1b8e371873c9e7701b4247816518a13ce62b0855f0a1614b279bc0c50ac215cc1714e3389c613fa3c8ce3302ca1e42799c08d0e911e4624780d1018a1e44799840f1a37127468d4f33891e034406280731e651e4624780d1018a01cc3c88f33893a34523c8c48f081233ac688856100e233f42a3852519ea09ac3c8849f156538ce24780d1018a38cc24e8d089c67057c7194f2d9e5a10542048e2c9e5b38942078e289e1f38ac2048e269c67123c787807100de00ac013801b00523cac204840f19d62e647198df11a8e368c7138e35098612ec07081cb07da34142908dd30b6e1a6c3148f4f0e4e04d40838307061635dc17d83471c413cae06880c500e63ca624e8e2a9a0b14946824f218a4a0ae41264d6b811600f47c94c97992e35ac0d18c9e992f06940cf8c969e3b0c2c5b84f1b8aea02c423b4ec786ca3b1a78ac3b308413c4e0e88f5e9e23033c0138195191e3aa2787c0d1019e)) (q (ReplayFast.packedGroup 6 0x3d3c3158089081a0c24038806f05be311c6758d471be2040c5458e210c7a0c24044840d17ea18dc01f802b00360fa406780270876116c22c845d197e02840ce81a31d0a35dc1cc838a8c7b0c24044840d00de351c08180711be218a401f8e2f01220ecc302863b9a0a374a261c1cb0977040c7de43d183b23ef216fc089081210346758e268113307403982df01a203140448e2d082e3ca21c5c7c50325022616f8073011201bc6a28ceb1c56151c0388ded091e1fbc1e8838b06c20c2c19287b8871701cc70581f31c3e0e543e8838b047a2aca1e8cc1d00e60b7c6758e2b091e01c42618dec8773034452043a98546027a1b7c1d9025d0b7e0b580888407080c20984151c9d080e72184171c8d07d60eb8614824710545d74089983a0c240398071011236846c881231b3607d45f082030572361c13580c500e603443c484970f1612246d9420397c20af40398b1b00da1ae41d0846708d2080a0fac07300de34a408180711b2200fc031802b0036327c04580d903ea0b7c31c809f01420a5c21d89891b0e1a6c109862b0c120f441f48daa85bf01cc64f80d900de34a408180711b2200fc3168f6700f61a6c54582731b0e369c6da8d05150e080e6d584131b6507d60398c9f01b201bc694810300e2364401f80cf018a009c0ce8c9703260cd41018da703ae0c2c54586150cb609ac0cd8d8706de0e0c16f8297055e07d46ca4203804e033c0c98335018a01cc1c78e7d1b2a3f940fac07100e6364410c80d90116018c015801b04a61a2c347862d0c1a18f403d869b0e4609cc6c3843b07a236d41d48daa82470c24039806f011234a408180711b2230740678027037a18a43438f4f1516369c091819d03ea327c64b8e7d0326365419a8b9283eb0c2460e808900e6048c0ce806f1a52040c0388d91037a18a47a78a8b0c621a7431586791e6a09bc071803f018a006c059829705b60e24364807100e6364458c81f51b0e0ad47cb8d9483eb0a5c10982430aca176a091c07300de34a4081811b00e236440de86291e9e2a2c6d3862b0cf2193c31b80e3007e018c09281231b6607d46d583d707a602845f88c9f1b2a3adc6c3860501221d8c22b8db083eb01cc015801b07d210ec23280a1193d048e03880731b2209bc07180c50056006c01484870826105c2cb8db51a0a0fa41f68d870876145410980a10486327c14b829908d202cc6ca828d16da0d640df40898612307401f807300e201bc0708ceb03ea022409181cb1a72355469f8413082e123c0de826f1a9a355c315862f0cf219d4101806f00e601c469c802b003634141f68d310a2a084c16a824282473074184807300e201bc0918dfd1aaa385c0bec10317e5048e60e830901c200fc03980710826105c24781ff0ce618b403d8c39024606f46fb8d051bfd048e0398e111a0a3862044cc470246123c60e8417082602240fa830901c2018c25d81cb02fa0e3c0ff86731ece081c183833282fb0c2460e81f50246104c20b8089077212ec0818eef02f90ee6039806d0d7201c4015801b16aa37dc1dc8dfe897701cc03686b900de00ac00d8ae11a9a355c1dcce61066d05f601f8073039628dc320830b04d638e47208d051bad048e0fa8ceb183a0c24039807100de38ac6fe8d550206367c1c1838f097628da044c2cf03ea33ac60e830901c2046c039807100de01b4031816f119e31346fe8d551b0202240be833502460e0c1c783b91c7d048e03780731aaa00fc12a806f00e635540388dfd01c2033c062869b1bb20b7c15c8e5d052e332c704809f0d0a18ec71f40898396040c070803f0cc6022431686511ece1a6c0918a8b040e0ba452548cf983a0c246268027019e064c19a806f00e635540388dfd01c200fc00d802904aa1a6c6ec8249052e0ae41578ccb1752382212ac103119d07d66758c1d0612038406780c500e601c40378027003606740d2819f03ea37f46aa8ccb1b02072c0598193052e0cd412a854f05623764704869b04262e5a12ac027019e064c19a806f00e635540388dfd1c2e06f413786150c5238fc3438e7d171a38220fac309034a067460e80e100e601b435c80c500e201bc031801b0826105c12a8ae11a8a34e46448d4d1aae02d4059846908ba0a5c19b8d531a7e02440de826f0c5218c4309869d03ea0b6a12ac19d0612307420981a500e60314038801b0206072c12a8cad1bee02d422e807300e237ec550c091174909561848103019e06740138c1d0826105c57f8195034a01cc03686b904aa32f46628ccd15422eec19b8cb717e7233c0de4bbb8056006c27683e884ab033c013819519d63074036830902360314037801b016a02cc2ba825502de13b4039806d0d722eec5fa83a0977701cc03686b917760e8212acbf3018a006c05a80cf004e06540c98335082601cc22e84e31c8a14043b2825497e7033c01381cb03260cd4070807304aa023c0488e071c2a0d2413786151c790956062801b01660a5c0e5810301c200fc03980630c263f847b786291f3201ec0de8c3904aa2fcc1298e0295ff067c0ce80e100e601b435c80c500e201bc031801b15fe325c6b78d751a4235ec05a81cb08d211742358d7f074202446b88f57037931362478776988f0c2408d806f00da05ba0dac0cf018a009c00d81b51ba202ca622c6a1037930f6081872698733be40398c3904d6) (ReplayFast.packedGroup 6 0x2f4460580450766124431a86cb0842134c371874917f1012e036801900de01c45ff82bd01120c24607848f01d234145fe804b04261904601864d17a206d40dc8bf906be067c3bb464d891e0c240d282a30f3e3132320c5f70be217d4037806d0cbe0e82304c16b00de01c4206840f19d6165c6af8d3b1a0a34cc1358d2b01c21a6c3148f3500de01c465d8d3a875306941d4459f80de2fd456e43458c5201ea0dcc2b7018a01bc0368063003606d405b80b317f211740dc810518162fec1d981c90dd50ade037806d0052023c045808d18022f445fc82b7068a0a322cbc06f17ce10242068d4e876b06bc05a43a3894612ca12ac4a1096505f61098d6a824b18d41d986048033022418482bd02fa09541d1848702d601c40368019076a30ec048806d00e205ac60b81cb1d6100660448309057a05f40928255074605ac0818019039603a45fb445b8c3e2aca00cc10300da018c6108c2701220ecc6828c150096084c00c86df1d210e8e675816b020601b46308c230766072c1db8fbc84ab0494015801b07d2049401580d112ce2fd415e845908b60e84092845d04aa05f403683a301162f6c24787648747049422e8459087609540be82bd02d60c2408d80cf00da009c1d18c2318322f4c61380eb0b2e07640e88c251822138c37181c50329165e022806d00c6096c1518d0518290e8e092845d087605f4184810300da0e8c0a58bd48773138c0ca43a383960c2408183a284ab115412a43a3834a22bc53243818b3e1664268414b83960ee2092cceb011205f4036859717d20af40b58bef01ce072c1848103024a2f641d18381091e052a1c0c38102d62fbc07381cb0206033c03680270c122a2c185865b1ece066c3398ab103fa0cd40ce819f0326304a304c06d18b201341d78bed02d62fbc0e583810206315430483930ac2157c2858a3f00da1b0453b80cf018a009c00d819d033e02cc05a80bb18260b0427681948c13072c081806d00c61d844bb81fd0c1231045f88fe0874701b40be859701122fa415e83a3061118761838b6e874705ac5f780e703960e8c758460980da009c0ce819f1cfa304a1d1c2d70ebd0496044817d00da165c5f482bd02d62fbc07381cb0612040c031808b008a06944bb81ff091e316430983a30c9a0f5c092459782fa0af40b58089061201b46758bef17da072c79b8be11b3e3ce414b838305722f6402281a508d3036c33843b79d2a0fea1c0c07100da2fac61b425581a2031424b417d99d60224207840d08120c2401f8007057a05ac03884690c120edc070838102fa38046fc825500f60cdc6828dc282fb0384204840d08d205f430e864104aa001c34d85968c830384206803f020630bc52a461d82fa10242068469081e001c062861d1c9620ec70d82b9183d1876204840d08d2001c0818d05066e2fcc70943818812103420783810c3a331c6828cce8c3b0694070803f003600a461e86550c6e187404f4381881e103408180710702193c70086411bb90e06070840d00e232bc1c08ca68c9f0384204840d08d200fc00381030c9e295419b8dc28c9f10242068469000e190412a81bd0b2f0cdc6e643b788121034234840f020601cc03885971b2636e41db8ca11a0a19046c443b7876e34146c443b780e2364c01f800700c6084c1db846b08ba0e846db8d9d01220ecc5d081bc8c83084c13580d90d3618a479a82588c130c2404482bd081e1034204803f02d6040c039807100c600ac00d86090b2e364c6dc839d1a0a0fa46508d8908b2022c06c869b042633846db46098112103c2068309020618241ce87270056006c1f4843b01c200fc03886551d2618dc317849100f632bc667826b1a0a329a304c089081e10342048309019e009c30484f109da06546be898f033e1dfc3b98ab30946188a304c089081210340e580e10612040c068802b0c1213bc2188e490c7b02445cd4609857a0224204840d00e237e40e580e1018a018c00d80b5198e022c78e8f3b1c76306c709446997ea2eca1dcc0e717350af6044830900de01b400d8029057a30140818ceb18a2101477e8c4b08d2076431e8c43077201140258bd71e4230b21dcc64f0876190403682bd061201bc602810319d631440448405189611a40ec863d18860ee432a8637188e3bf40388c3514ce056c06280630fda341461682130c120ecc627845908ba29fc5eb80df1fca028a327c06d057a33ac6288089080a0edc6254641857a01b40448ceb18a210146258f0108760eda31ec06d00de3014015801b01d62e6c780863b88760fa2234c2bd00da02246758c51081601c4037848f0fde11a43dc832506c23bca234c7ef00da01bc6028071186a0c2c77943b9857a01b40448ceb18a2102c184806f180a040c0388c3515160f442478ef30fdd0e8e022808b0396124406d8ebe85bf0344062903c857b0b7c07080e301b2022420682bd1c1a32cc1dc8d96857b0344062849d00e602242068f0f05be036465f80e10f222e64036815b05790e76015801b08d20fa215ec0c500360b94171820b07460e7415e80b508d217e216fc089081e1034039807105be33ac7878df11c6a1a6c31d438b88aa125a16fc089081e1034184803f01a20314039807100de018c014862b0c6e0b7c7968df51a9238d40818497087611542328e3119820ecc0518bf1052e0a3c70242df8c52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b6e3918adb181d31062df8add1431303e6208c0f188b15a44784c0f883a28646078a2295b731045ff86410ad22b6c4724c4191d228ac2b48bfe987b176401c82f706111136226884898770a8c1824c39877e10da61bc5670ad22372617c5690aca23aa613c4f51f4530960fc8504984316fc58b486b848208fc4354c1f8b9a144c2db4c1d848208fc4384c1b857a0d32609c28f1d3529362dc8a4c952707e45494be182361eca526cbe10c32163c52648ad847222b23cec1f90f392d3e2df8b4e97f30d9c7324a6594ca0a3a30fc61f0ba11c961678bf885530aa43924867848208fc4334a658a1e299256dc41d15b530163538c04982317142e94c0f8b7a2b6c56e4c0d8bb2323a605c06107d9301e2518c0095f30ba43978af8980b163c17f4aff83f22bfa57ac8e515ea23a2601c5990b3a14fa586c52f0a520f945864bff8b8a2f823d6c35909da10ac0c6876309ce16c42da8ea1069e14b422e828f03822ffc01487ac97d716f42ed874b0ed21a9c3828547096a12e42ca83cf17d60c0a1bcc5cf06f130062de8eda97b32f6472c4bff814e08240e04a7394e626025fec5bd0c323ab43818bfb96360c0a5fcc1f307192fde1208bf585d20bfa3b1c4ef06b21d8a5a7cb4f0bb529ce1748a7297e70d541788371069d114604e874b0de611425f8c11f164d2fbe0fc887c97db0b3c1624b2789d62c9a5f5c2330a5d2bfe1b38afe97d3047c3a58e8b06021c142ca84b697cf11e42194be581360b32405c80b096d2f862df8ade97bb047c57e4b758bb20bc45ba4bdb878a11fc2194bd985d23c325ebc50b0b9616da573c5d915cd2d560648b5497ab0b9c5814bd3887211e423b4ad98d6a171456c47dd8b7216ec4a7401980321f725e8c1f906ce29523edc0190fb52eee79c852e975f00cc14a4ba981a62d5258ad01b16292e9608d9006974305c41a14b978aca25da5cacaef15652bc65788eb29727137408d817103852bbe27887350e7a1c0438e8aee8e1b128c278874f0e1a406c381871915dd2e362e5854496e316fc7734b6da00e3b14559422f845e08842944b55852a00dc21c4adb8b8a2b6c3a74b4983ca044c0ca4b279d6620ee39a8ec30e0220ea58dc59509692c6607e849c96073c345594aff8d461eca56ecadd14452bd6583874e95db1ecc4c04ae583f206aa570cb49096d2b7672f874e86ef0ddc194474f89461d3a560c03905f22ad625685b6828b0514256811895270e3411e85d09517008c1274a8785ba0b32535cec91d652996110852c94ab2b9472c4a5387ca091c2964a4f8d6a29367568300949716e42de893a9483077406a4a3f87ca11da4c4c233060925de2a4876892eb019c5b848cf8e6a17423ebc0190fad069e0fc81a6915f089c14a4897821a04aa448cb25179a14045e5483b896a202e2ca8300900f171456f48038aca28c2400ca9b09a11ffe2b2894c8fef03944ba47ef81b62a4a1d4c0e707511db62f6876c82f703940bd470b81ba1c2a3f6c08b19251f460ec8ac0826f039409b4609890e18223e2c04717b91ee62078be4830707540c1479f81be294a3c8c04515691e2e06f8a6a8d6700f4359424d80c209320dec1e903790ee60f483b889230114248478989e23c6a3bfc1eb17291dde0718e7e8ee70d9c75e41ef83de0dfa391c4ef15d9081e03382068e3f03643914007800e1c7a3a4c08d0bae02445818e9d011e2bd459385ab0b461d223b2c5d70bb2066401a8f1901a610e40f38008873b07a41ce40898a6602223b1c18d0ec3139c2da8e9a8ebf023404783428e9315143fb46f1891a140a371c72d0de2113a193c2f1064d1ae6785800100222a7234dc58917722aca342c0531fc5109e14c84268cf32b0c66f467183de13fa328c21904b9193e02e812a8c9b159c2b28a008c8315a447044678a96119a304c40d0405167e2e685978a1614fa28ec555112d138607b82e488d7119c4f585551129119e2ab8553116d0e861ee83db11210e7608b84e0809f03b4027424d855e1494110824c866f037c12d43098b6e0f0c16fc51300710af6113828e856f14942b041bd890238ca0dac1b5037a201c11f880a837b08e411d8818836b1ffc4018241100104962e5853e811316942ce85ab0b62018e7678262809719e433e401b8ad6147200cc06f00da006415e80890036012c0b58bfa80970344062849d081a01bc0b58d2a803701bc03680190cbe0af4044830900e2012c01f8409081a103c2cf801b0876018c0928ceb1a76357c6458337092231146a041258b3e01bc036865f0be617a42768f1119d610ec038806f0b2e34ec6af8c8b1a461164682808b092204146ac81251a65018e00d8063073a119c2cb406381a2031424e843b0812167c070840d00de01b432f80d1019e01c403185971a7611ac22e83a11ab2350404883b3037a18a436586130842073c26984ff1ab9006e06880c50056006c0da404b8032022406880c50056006c02581b5892e0fa42cb404b86120064037806d036a2f440d281f30096046c06880c50372313424e8c0c837313c40e241b580da00640378a4d149e197c15e808919d6165c606839d0816303c24783370fde300c55987350b0a1bba025c01901120344062804b079e102424e8be680970af40b5806f00da0064044830901a20314031860917f60adc603804b181a125c16f843b08aa) (ReplayFast.packedGroup 6 0xe5c52584ef0e4613cc61b831112710eae2f383aa8f5b25241cbc029013a1c8c279839715b628aa188c33903e60c440df47a786fe3aba385c481086518061748b148adf23c4178834f06c218042c782ff047222f2295c23911550e66285852a851f0cc4595409d851e254c1478029013a1e9c52583990ade2f0c47e456f8f4e292c2b7870b178623da385c3d707461c1477589028adf1e9c5e188f887330a3c014809d0f4e292c5808e5911f50a3e014828e857b171c1cc428f857a0a3c4bb8a23140a1c2c4f7439996160e8a15ec2bd0731127e24f8eb287332ffc50c42bd93ea15bc47040b79cbe2f1204ec2bd005224e404e8a4b0f4e0bc42ec874b0e0a1c3c1cc87a706b2128c0c28c07096a05c41e7811b11be3a84609852d004217cc05b4399925a24941eb8c01073224fa3d3cbeb118902764978927127a0274385c3d7180d0af601483970579188e1988622857b28644bb85bf05e20d643a5870514561c2c15e87a71826008401b83e914ca17cc51184a3016e046c25a40b7837e070c07780b68f4f0bc41a4832d82820cb2385c9770b7e1d2c38782f11d3605c40c28a228c472c7c15e845986e21eb2228c021006e0fa21ccc4a106f317041bc439780520a3a1b9c5db0d4e0bfc2c78ade851f30dc5ff418589463b8a04ec9fd0ade23a2014c85100523aac1ac88df09e215c4228809d09522d9c274849d014e26bc147852d07322d640e040a789e215c40568a3e813b15c42788851188200a41ac88df08a202744d7852d0a520f3c1f185470abe0a3c2e58399037e046c1b984a1014e31140c285bd15c1061622c893a814f13c42b883590052237c620809d135e14b41f185290abe172c1b984a10a8e0f3c0c2857106b200a446f809d135e14b442883e30a52029c2af43738b8217643d38c0e814f114404e828f07320dcc2e5857109e231041ac88df0fae2b4417c84011d360af42a2402990a215c40c6809d0052029c61e8b1f0a523b8417b89510ae221440c6809d014e00a42938c3d163e14a477082f7079e0e5c6228a17180e288a1cbc57110a2063404e80a70052149c61e8b1f0a523b841e783970b7e171475987350e020e8c4c48ade872f285417bc5cb0a8102762788571004602b41f28af4805300a404a80a7013a0f8c1e785470312157c2e58c0f09420e5c053809507c6172c0c48c0f09420f3c17b8c45180211662df88a91422277c471848f05a62d7217bc0a7012a0f8c2e58189181e12841e781850b7e1904403409d8ae20d642968bad04920bdc1a6402980520f8c1e780a70a8e062404a855f0b96303c250809d072f24e425987050e7a06f65598952813b00a41f180950abe172c0538189181e151c04e84a1079e06146228c00830b188c559409d80521144428839707320e4c1a4809d07c602542af85cb014e06246078525031a0cd43eb8bd3042215c40ce818508ca3b5c0de8459114512fe17485c7061d06f66e48dc7194a30b401e870a830b13c423981b1017212fa04ec1bd013900a601480a7831206140c680950a1e14347468a4917a500a64288371030a063404a84f10ae214b41248ee1005200dc57a80a701aa157c2008b8c91bf16cc2878c129147228c11c88de851f0d641a7835105ee0a3a623c2d1070d12fe25f816e9883024c04c80c3019a3ba261ec22f051d308617c834c981f170461e807100e61512524c4ff14912ff62a9892897f7154c4934beb8ade24c25f4c34f06a2025c17c4bd386b20be401c818918250be617b82f900712e4e2878230962b16fc75a4af597a611d256ec2d5070d2b6e62285bf140a12343aa4a73877e10ca4f2ceb90601278e2e085d905ee143c2db49898ad223924bbc8f10ade2812475c56911951eb62e783268f4f0be42db474f82362622228c5c10ae2303204ecadb013a30bc2df84510e9e23ac30c87a7047e21ba3a7c09d15b6114461785bf0e9e090430c87a78e063ab461787a7023e2fea3d3c8630ed31524608474f8b7e28c438689e88dc7047c5fe459b823e069a228cc2f0b7e284c4bb8a18889b16fc30c872d1d5a166c18182ad01361e9a21bc57d0a05027621b809d079e16fc20e874f186e1144371841d0b7e30dc5f4844c88a323a442d845113f91d3e21b809d0ae21d3c3b48569101a047c59388f08ed31d3c3b485bf0c321c0c1e784b9023e218a3b4c74f0b7e1c345f5811f108d1d3e2df864113ba2864386c5530ed1113e11c8bf4886f02741df841d086e15c43d6844f0e1a19042b488db11ca123c27a8b150e9d1c362b8845d06b216fc20e845915ba1c343b4855313c521462e085710c063032379c6c3071911664ee8a190d1a2822227c09d077e10dc2df844e886f1c8c21b444f91d215a45078359079e10742b8845908ba1eb450d84a30c321d143818709172612da0d5c1f9184206aa04ecadb13ca29cc61b8bff186e16fc20e874b0de6218c4788a05091a027422746e3986e23844fa8851091a02743714a7395b629cc62286410ad22fc44064a7395b62bd42b88bff143217042df85d910c6047c2548a330a16172c29685b704660bc453949e595b616fc20e8a0f11d2216c2b4874b0de6303c4fe809d089e122c4f24c0f91d215a42b88a2b023e2faa57acadb083a303c3208569101a047c57a4c0f981e10745ff8c40981f16fc5078a1b11d2216c251856917b9)) (q (ReplayFast.packedGroup 6 0x2fa60d081fe945f1b7c517433b812e025419d4351812e02541ab835086770d541a841839d220cec0c14b0d8ae22c32567cb5f14f611ca369c5710a4d062e01a84af159e1b4c272418786be02c42ba818b030e00e469090230f4506461ab8191051630820c8c03903222fa2690c575110610ac27288b908e502d616580f10169323e1b28c8f15c100be53e802f1795338e350871e8edb10342098d21178100be2068bc0804b16842f8802f012e00740498bd30eda0092473c0e501c62e22099c1030265230e2e38ce317e922b643b89450476230a435c86b115a239a2c9c59305fd34c60d281b49a5317042b04d23831a2fca24cc45701e611e424c4d21976e018468c46cd8daa1b3268dc0e518b134662e088cc9a2f158417b4d139bea35241858e2297db0d8c72b838705022fb2688c1110071233e59f88ce9a0b16dc2a28ecf1a09341e1458352944300845104d05863e098261fc5730a5130f661e80389863341461f8c309a0b3414137826b1b9d34166e282751bcd3026032806700d6302246ec445053e2372680c967077e002267ec5710a5d33ee06c807e945f0734074864a917716f437748b3916628bc45d4a53916e21ec1208870920308e411d894e9193294c2c448b38aaa152445948bf917e240411c88c8917f08fc11d88be945f1534517476b8ed60352670c04119c133d6020807c99e709bc340409f807a027a675c10702fd339e751828c99cb12042718c9899c309d403d4cdf8eca192266cc03d00f9335e06380d309313336177833e8da707a40c9463f8da618fa663c053049e09242b98526948b089c130470b8022005c1024313877e1c2a187c313061e019c5224a5d86aa139c2748481077e29745f448f78b7e23da4e6ccc514d62732662c51107fe150a1e5c5b109ce13a41e5870a861f0c3c18981d71f7910c62408430883310642e84cb780c22c1221bc719086d22862b388a08eb317243ac8ebc996707740c9407780ca01da657c1d9097532b61d983f4994f04140e4817e994b044c1dc4ca189222adc1034a6581f22992647cc8f0d85327e071807e993b28ec3618ae0992f0d8c8024c9381d60e32647ca3b2009322e08f87b2991305c47f74bb98812392a529cbb90ba10ea602283a8927302c449c47c58aea294a06ec0dd0f891e4606d8790982715cc60947dd8b7e1f72580c5d9160131862dd8de495530734554447180ce3d02237c4710be611ba62cc413008601f2340c6810c5e01ec0028258953b05ec2068e930e4e00540018a9c9877023478946f398760a9e1538ed10de530ee37786190d863ab461d838c98ab16ec377488385ba035234dc69b110522a64548ae0989f159c5024c4d852a0b2a543c0a5150d311e049809908e9310e04a809909d130f65358ad08d470d9435145a78b4e16a408c492d89de24b2616c52f0a5214341f44c1b9e4a0022496c92d09d213ec0f480d49827143c1228528845f08bc14a47ad8b9e1eb258dc6991636194a607c2eb16d12fde14c8386867b0a6419e4beb85020cf255ac5cb15692f4e04a80971d352f162f581c497870d946234b8d9d520702582c09916092d762eb8b5c96d30d9419f4b5d94d61f0625487c0966317e480981c096373bec784829b0d2d1e7e024879e914716cc11188a29617079c7544ad380662b4a582c3bf00712c0601b80330bae3aa478380d312cf259c00446a38d460bfa525c5bf14952be6241840295ef17245984ae186ca0e2256fc42d08d910ce27784b1031610cc38584e8886713bc49684e70866062c746498b830e139a4adc95b131525de4bb8c2d1ace36fa56dc2390e512b462e78ab494d70bcc53548fd80e223f2524c4a9125925de524897694d70bd401c4a6588fa125a4c5c98b06d625aa524c27504d230d251fcc531c1e09bc6fa49df8b9e12b417a85b6939b173c76649af81621d9a4bbcde11ace310a35cc06b0d71256e1b3836512c124fe4e384f51399044608781110b6d1e9e3d38de104e6310a49cc4f1152d24b627784e4924b0bac174895a92072bdc55948fd80de033c1be8324900f02940e047a784e209ec61a47958ace1e922a5c54b12551da62e685408c4f0d9c1c344db89462c1426d4397872e1d12155c4f30c4d00a601482ab14621d862dc8c2f100d1a562e585b705bf144416f456f8b2a136a155c2ab0adb16ec5cb444d8b8a29aa1a7c56d0ed10aae0148a31145623c415582e70ec216ec3ca895285570aac50c87610b760d642268a2309ea1bbc3a287570e1206140b88bf3069e26041b08ebc889b1d842dd8359031a2fcc1a7836112a62604120844c855723c43b085bb14321d1438485db0d4e1bbc3ab82ab06b2254c5118bf709ea06144c081710add0aae34a82ab11e11a56277818d06b216d41788b130f9e13f43d342ab8b761d842ed8695031a0d6474d828112a6274c15588bc8ec315b4478444d89de06342e482e906b211347d1828109e61d8247dc7bb092523e62d981248d971b2c31a48f78b8e2be20dcc2f118360c9a056c0ad0371238e0b881be8557090416882aa91bf186458a870316351eae24787aa91532da4180479584821e52451c52700c2092234dc55505ae1a6a43fc55510fd21462dc88068faf0f3c79c47ad895616da1cbc70909b50c461eb84891d760e8a04ec05b038500a61cb89530f5a0d6404e818d0052) (ReplayFast.packedGroup 6 0x100c09d8c670202130464081d9025e3a4c096813b18ce2a145418cf318de259408a8c3b18d1327e5d18c7f005a01e43954ba39b96033c01a8403095a04ec6338101150a2a0c0ec8fbb011a291c6348c6f022a2592102c03304092c266b28258953f01e4138827318e636845e749658a7614f42db474383ae1d0c6d58089819e2a14541807d081a105c63d8c83011213323a1c1d700ce033c000902c8d1701a4638808f0c52184c63a868798ee075c63381cd1ab114de1378c9e88e3365c635439d8bfe31da143c28703b6073c63b8c6b06db366c3de4287811e01ac0678b0880ff0b8c14b82e501120fcc5428a83090231f477686d71f322a8c238853700fe31c43988137050e0cd41b6817918ee31a41ce8d0480ff120463e8eed0dbe18cc206835b019e0abc5228227056631b4626804106e201fc63b868b18ce075c09b4471914a098c213cc7104220a120aec47107e901e635d8c7f019e057463d807918de13246338db5187631dc0f38c688793130463d40cf81ca03a406741eb880a257a0aec15d027e319a0aec6bb18fe057463580e9153a07aa0aec6bb18fe01e4637816703ba07845e78c6918ee03940ae41eb9ae22f3a0aac2af0791050e7518294825b039c07180cf9b0e31aa065c0e319c101e60aa8079179e36040964079819605540ef8c6b01c2079463481eb18ee01e4063807b0c5218c4343869d019e09845228211043e31c463684270baa2a7c63940cf9b020552065c155019e032c5428a830082010c6368c79043e098c13085cd0642050c1e141559ae205521dbcd7b18ed09de29c826282ab319c0aa8c6b03c231dc0f1834482ab2f3c0708079038e1d0c0aa800100063eea0aac0790e8603840e3815500f6003444e415580ca01e40e38f5a825b031c6744079825a319c0aa8078825b09dc096807884ef098401080c71cf601e2096c12d04ee14e463d830702ce31ac4b283b718fd25960748dc884ef097c641828318e609dc6368053049e142c6638ed71b6d04b6063896480f3071c5e780791d3222941338c6d18e20c1c13a868b011e31cc6338c751b9a0c5c53a8cf518fe31ac07281dd17463eea03cc12d19062f3c03281c7018e14e429b8c7b00f2319c0f581e503be31dc6348c6b011a03845528fe118f23e646e88261148a084463885d5052e0b4c1718c729ba3033c0658a851506097c345832102860f0c6364079825a320c29c8bcf00f22f3c0638261043e31b413a8c7305ca37365e78c7504ea31cc1cf838f19ea31aa03ccc7b038e0c1c09a865d0dbe0fe41fd8079002200547dd412d979e031c13c827b18da31d46398ee106360c5c633812d1cee31aa6e5c4c119011d0e1838a4518e2023c130821f18da00840638e7b0e862f3a67ac12d19062f3c07081c701a6031c0328dcb060e3b84522826718da31c429c8c7b144218b467a840d093a31fa6e5c12d19062f3c0708dc918f614e44528c71011e25d26e4c1c708e225d4265c01107f504b65e780e1025a31a40f484ca9b8f29140478c70899731dc1a2c5ff1901065e15782e2825b071c5e7808d025a31ec2078955032e09e410f8c6c825b07cc096817103e22a1454184cb179e065e083808d038e065a102c30704c100161028613000a0d126e2c0e500ed370e2408c80850703dc1418c7496f7087c5bd417381f605ca1dbc16718d6072c76b8c79075e0edc09a4dbd8afa31fa6dbc58718fd36d60eb80670616291c12ecf891f763f24009825c948f00340078a469b63023c10c817d040a31b41378f61179d36b6633832318ed36ae77f9014802f005400b8fbd1e0609621c5c47907151b7636d86dd1d263bdc7de801304b12dce29c8b730805368e0618e7a9b4301b407b80d497cf0cd40ce819296f307343094a21811e3e220a8c15118e91a2e1358c75063631ba1e1c3c316f113ee2c08c7286a708a4113821f05860d5c1a68a5f044e087c1ab82cb0aea17cc11483530586097c01b803300e207140ca868b18fe03fc5f384fb0ed51a2e1138357043e0b2c2b98575052e31c419a82110d1610145108c789b370e3c63a468b84a6359c345422b95062a1411582290999365e3de8d95873e31d26c8c0e500fd059e0b38c749b1310346c3c169179d360618d8c7499d333a473d4d7f810209cc13c8c6f1afb3b846364d7b862e31d26bbc30716df31c45b78c689aeb09a41378c6d179e16043738c7e9ae305b463a40eb81d609bc6b7c40d0cf135ae30a8c669acf3e041fc4d5d82b231d26acc15118d505560aa8c74965b2cb48024d578ae63ce2266c4c7097a16da265c4cb099a3b3a6aac0e103f9354e4e08841023e248a6a7ca6b1669262e277898a9a9b18e47b384c2852317041484d3f82063eea3b7c0d90edd015e02b812a9a77017c0954d3383a22562619c8a51d320b2a618c05b1a3130ae5cd8471147f00541fa47a78f4e28fa614c115032509b6618826d1a6630a4618826d1a6630aa43ac87510ce222a136cc3104ee09e41368c32985309c46144c5b881a101462d478783f23b2a2abc5571a7615543c34d3b8aa6155a3fac56b0fe934e62468506962b047c58a47df8126025c2f385eb05951e4e2ba8e628aaf1f7c2ab8792977b15a45de48a985d622a2101c547081e080a699c27304f609e46de4d219f0232b2620c57118812f4e1788bd29843025c04a82f106a5))) (q (q (ReplayFast.packedGroup 6 0x11fc6368c8118fa024465d8ef700dd01fe63a802d18fe033c639801700e601e4638808f1f2e3bdc3c780d509063204037c159190a319a025c19718e500b66398e6f002f00b400b849c805b005c63d807918fe012c63e807f18e2135c068806f18ce35c45e781370396075c016407f98fe0b9408b8c6f00fe3574633411785ca0a0463d8d71179e31fc0258c7d1dda1b5c551801700f201c43b58bbf163e02543988c69026e05e43e6404b98fe012c17240d180f2367c26b404b802e01e404c8bbf18de012c63d407f9ae22f3c067806518ea0e3c63b8687061628847e48650809735c45e7840d019e019403f826b18da31d41cf838f18d631dc0e6819718e21a2c5108f8102e9005e63d804b05ca0b8c00b8c6f01a231fc6b88bcf00fe09ac6368c75055e0e3c6388687050e04dc14140d19ae22f3c6ca8c6b01c20344066806500f222e423c8c8118fa073c0488b5280ff35c45e780cf1add005e00b8c7f00fe11c205eca451dc20b2a03fcd71179e03845528c7908c6125200bc017190635c45e7807f19020a1c63881511489012e63d804b05c635c45e78065004e01e414b80bd0bea0b9415982bb18e231b4047821504d631bc63a8e79071e31ac0e28c7701c207340c1900f04ce098434783530baa08aa05ec2e5150a2a0c08b404b98f635c45e7804b18fe2a1454180bd18fa1204640828718e232c41728117873631d205ecc7b1ae22f3c0258c7f081a033c561860704b231bc00b8c83083a01fc242404b802e03440668c831ae22f3c03c88b908f20b8c6408c7d0096010c0208c79056e31b2025c297022e31bc0258c6d02aa3e6c638404b9976012c05e4117876635c45e783fb0dae1b6c7cc8e9302760c1c1028117202a319a09dc261148a109a05ec2970426090c28a8560810310346c8402d86de31da00bcc75005a3c8c6b88bcf00e231bc139806f002e04ec63b402d8aae35c45e7802700f22a14541802d04e609e46378c6d18ea2efc770821f063a0c6c39b8315002e0f0c63c8081154a31ea040cc7709060d12016c02d072a31ba016c0bd0aae151c6b88bcf00f22efc2008c7b11f2103c1ce8c7f08f211f463e8c81076600b436f8633076e3b84636804101010ede6b88bcf0122103c1028955022e005a1cecd71179e103c2ab8027150a2a0c067839d18da3b8410f85cd078631e40f580430dbe18cc6c840bd8aae01e41ca8c6f1d3231b405e839d18f61cac0758c7e873b35c45e7840f0082107a1cac5571ae22f3c03c80bd072a31ec3958dbc872b103c33c40bd9ae22f3c05e801686df0e54635436d98e6065c636431785c60a5c14242839b8631f20b3c167032508ae0c98c68843b073c635420583b2076c6d640eb81d615f4641418398ea023c0708307063625d46334167866a2ac20a8cc75060e0c6c18b831518ce1d0c63b413b98ce075c6b5413581fe127208bc323073902f6070815118d5005e6338557025a31cc0678c7f00f21cac63d840f017a045c64088b908fa01c46378a9f002e1b741fa411798ce155c0968c73019e31fc03c872b18f6103c05e83f9081e1b6c36f8e930c6604d41e88307000635fa075c5390456098a016c40f07e9009e08b8c8106de060c634868118f604ec6338101004e00b403c80eb18e6087463f816718d6072c54e8bcf1b42120431e8c7c82cf045c64080eb18e604ec633828318de0dbc1b640eb8d0231ec1418c6f022e32041b7813b18ce009c0168d75040a072c63581670fd62f3c0758c7e8507132c3408c7b0276319c080803305062f3c20683f90db63a4c1308307174e0eda141c03304c20a0c27d44cb822e32041b7813b18ce009c016807918fe1fac23e8c6b01aa072c07c8bcf022e32040c18c690d0231ec09d8c6702022e6c35c8091081231f463c84e31ccd0dbe013802d00f2035c06780d508fa31fa149c349115d045e3408c7b020204ec633811706de197436f81d90b4e132c7dd4117852631bc183813b0d0213cc0c18c69022e00cc5f18264852704ec633864b06160a4c63b464b8276319c0ec81010b4e291c7dd4293852631cc03c830712b231d21b6cdb506da31da149c13b18ce0764080812d0c962f3c0b38c6b173600cc0478c7105260a52385cd7504090a4e0c18c690276319c0808335069231dc185836f05262ac2325c12d0276319c0ec868118f609bc102cad70e160fea0c1c68118f60814637813b18ce0404013802d00f21f4432580d7019e04b42d380d518fe31cc185847d08f231dc63a8c8118fa0e3c4c281828c971a0463d820518de04ec63381d1011a019c807864b1dee1b7c5d18c731aea2c225d1c13b18ce08146378ba318ea0c2c63b87d100f225623e8c13b18ce07440468101060e3eec2d3c68118f604ec6338101004e00b403c80d7019e035463f847d08f232043e88c7c840b00cc1028d7b04c1081609d81710b4e00cc10280cf025a31fc63982611ae229d417a8329179e0e7c0708c6a840b08145d1c13b18ce02340e881011f751a0609d8c670d0207646e546818276319c5d18cf318de31d41858c77060e01e43408c7312b30e3c1bf46818276319c6b88bcf020204b413789590d0133ce1028ba2993f09846374c3b869231c25d1c13b18ce04045d1848308fe11ec6408c7d18fe076404880cf1f752e8e00f8ba318fe30ec7368bce9877327c6398035095a) (ReplayFast.packedGroup 6 0xa4a181c2af12a50b6e2b38953057716e43868928855f13cc2e282ae856f1b7c0f542b3914a0d32157c95312920a4e35789288463097c1184287929a1ffc62a42838236238a13ec569182109e65fe895284cf15ec1c3425d8aea2b9a12bc5690c3109362e08de28487206c2ec85d70eca0c644898177128108f611e8ae0845713b42b8842d07c611d2114c2f1022a32ca113c1cf039a3bca10ec4fd1315084e02f83ec840b0bac181406380c60caa0f7c37105e22caa0edc5c70ba5066e11f85bf0e5a176c38b86a70b26147a0cbc7590eae1d747618a3b0d92401c570898f16d1060e67b8d8b195234d46ed8ddd088232820bcc5c10f8a2d720baca3b203615bc19f4167832606640f484e482a305440aa889e82b300cc01b8451161a0fb20aac3d902a20f5c44a415187420f620a3c47709da10e4237413d887a110c3aa413b821a065209bc10d03ba0652097c12f026e30641358d8c826f09d41348c16825f361460a826f1b0504b62df8e64822f2fcc58f83710226229419740eb8aaa1e0416b827c81a304f41788376819f0d7c0df40c58a220ffc29f40bf862a097c39b8d0115a20f0a05bc53916bd022604c84811cd101c6038811680f7047c6b484b880f315cc296404b9d16113a016c12716c5009e2de80b6802f15d44d7401383b6184a007c45d187100362f48bc4800b03a430940038762108a000c00d000231bc0018d7b1aba319c00b80d71ae22f3c1338ee118da09d413c8c73190603fc07d853918fe31ac54e8c7a800735746338003009600340008c6f000a004c63980170b022ed2001c00d000231bc0028d5d18ce005c06b8d71179e01947ac800300823eec63683071dc10016047808d18e20a4c6344001801e00346ae8c67002e035c6b88bcf00ca2a040138c73005a0e0c00086290c5e18c403c86750d3a31ac16d81cb1aaa15a4309808d07e10006007801701ae35c45e7807b011200040024079872231d2016c00f001a35746338079005a00140e881d918d2320404486291e6a07bc183837d104a30ea044c0171aba319c0e58c6b176a076464080d71ae22f3c0418d8907910016013800518e500b66ae8c67002e035c6b88bcf011e023405f8c7118d218743cd4027801e00346ae8c67002e035c6b88bcf01f631ac0e5879b18ea0c1c1c78013011e02345b740139aba319c00b80fb18d6072c06b8d71179e0194795400f801a3574633801701ae03240618d71179e01941378a9f04d631cc6418c6d18ea03fc07d838f18fe31ac0e580130c2618a400780031735004e6ae8c67002e03ec63581cb011e02346bb802c801f005c06b8d71179e316403e8c79081a149403088cd18f500366ae8c67002e035c6b88bcf00ca31dc0eb800f18e60034637830b0c2a09cc53c8c83019e31b2006c00f18e6003463b8d71179e3b846368041002e357463380ff18fe075c06b806504c229141148c71144218b4044400f801a35c45e7800f04ea09bc0688c6d043e31ba007c01701ae35c45e780651aba319c63b81d7001e3e247e48f67004e31bc18580eb00262e9a013c00d1ae22f3c01380411af9009e6ae8c6718ee075c6b88bcf00ca005c06b8f59001f003463b8d5d18ce023c000800f18e2009c636822101a203143148f3501d63b8463740eb8616095a068cd71179e09bc64f40c5802e035c6b8807b179d009e0068d5d18ce31dc6b88bcf04ea009c637830b0f05009e6e3800d9aba319c63b81d7002e035c0628d71179e009c18380d118de04b40478091001a31c463e8227026e31e465b8c6d01d631fc07f8c73025e3bfc6704137825a003400083071aba319c0eb801701ae35c45e7813718e603fc63f8413113a01f209bc12d011a31a400683071aba319c0eb80171ae22f3c01380790b022ed46358385025e28dc32d819d0336059a096c3071aba319c0eb801701ae35c45e780650c263e243378f6701d6357463381d7002e035c6b88bcf00ca009c03c8c7f176a03fc6358c730f920e145548c6917ce355208bc21f078503ae6b88151179d03461838d5d18ce31dc0eb801701ae35c45e780650c2a29e4139826f18da320c63980cf84ba00b600b80ff18fe357463380d71ae22f3c047800d18e204bc1268e9318f218bc62c4017802e00b42c08c7e80ff010c2098d908097072c63540059ae22f3c137812d00ca0012016c04b18f611ec0398017005a31bc096807909ae31c46d884c90982319c0ec8c80809701fc0258c67098a054c10e8c80809701fc0e5804a80ff005c0168c6f025a1c2a025cc6b02d631d2016c071002e04b46b88bcf00ca01e40168c7f101231f4048807f18f6012c1d9827518da31d439b8ee1063631dc63381d707ed01fe0168c7f00e201e423d80d50062155c641853914f5012e0168c7f00e201e40258c8108fa1e3c06a404b802e012c1d98091025a35c43418bce80df3e041fd404b80fe31d2016c017059e13ea00bcc73002e00b463f804b01d631ba025c0d100de012c638808f1ae22f3c63a802d18fe033c639801700e6019403c8f891f92194418382e501aa051c1c7833a81a331d46398f230d0d01be0258c71043235c45e78c75005a31fc0678c73002e01942418c8100de01fe0ac81d918cd01be047900f0d1e0c5a025cd71179e012c135836c809700b463f80cf18e6005c039807918ea01fc26b804b0906)) (q (ReplayFast.packedGroup 6 0x63c3da812f06be0d5c1ad816706ae0d6c1af837b1536006425485f10bc60ccc6488851120a24ac43d85511a2504be586850b182632dc29340b7895217dc272835f06ae2a6c26883c506b617c42f18c29032616dc00f80b70f6a1d04285812f02cf0ed4488412f82ce04bc19985ff1c6d04be1bd83ed066604ba0b3c5490a9504be7118e1d0a9224ac1ed893a816f02dc00c8851143102de2df85f10bc612a41ab835f185216dc2fb8a9b02e20d6c00c807b0c3240443da850b04ae237c2df811f172e20da03dc5bf05d62c5403d83651472401203dc8410742207a031c1f915c100ae2df8338804716cc031401985de02dc260835706be13cc0cb85cf09520d6c2f1807b0032008c1bc850b062a1512011c023107e11341b288348047008c4908bf11379008e2268afb06ca1cf438e8c25134d00662fb835b06ae0d7c2b38197016e008c01584f30952310c00c81790a16061c431812f1362401c08f8a16825f1a9438e8a29184a2742015c02b109627dc499811f078500ae1c2812f05822422011c19709520d7c1ab85f70be200dc0158035004614340b38b0504520c32097c4f307b101ee05b85f706ae0d7c1db84fd09e6065c2e785670952310c1ad85f10bc617d447e812f0b6630a417982f50f8e08a41e783bf1a7632dc58281790a5201542a3816f03e6099c0fa8997109601ec4fb41f583ea08f4160c99117e220b20fac1f5136908a62d980b709e60d5c1af81970ace12a42fb8c4306b617c42f185eb0bea14b411982c1048e29ac293822b0a8e08a4133c917121224cc1b28ef284530b9c5ea89ff132e212c4dc81f90d4504be1bc8062816f0bbc13384a90bee13940cb835f06ae2ba454d8b37078a01cc2e783070ace310c1ad85f5052e107c05b8325065e16cc5358c29045205e412380c719ae0b9479c816d02ca016c2bc812f13720e164da891703eb2fc441c412f884e1ddc0978385085a3432097c12f184636a469581f51b2510b61c28cc3157e352a213cd411a0632e46508d9c883f12a42fb84e506be0d5c5748a9b166e0f140398c430bc617d420f83791892091c535441f8bee1eda20ccad9181d0bbe1af82ee87ef17c42f18965065d0ed64a789451032247c180c1f904790bbe2b283b484cf0d5c2fb8ae906b60bf212bcafb1359065e1af835706b60a5c20c83f706ca0a5c1ad835706be10640cb825712e2107c508425786be0fdc1778197052e0d6c1ab841903f2208420f8852832f0bbc12b83f7052e0d6c1ab835f083212a426985f7060207e4133900502e2139c2798197089a20a2133c3f714761b0c133430185d6134c213819709e6073c5748171192e1ad475686ad06020bdc57b44279046047c593897a85df0a5c1ad835706be106412b82eb07ee12a426985f707121b0c3638ec314761c74180900502e2139c279850505de047c0cb882285df065c4b8425787ee0a5c1ad835706be106412b880f11fe07e4482823d847a2bea12bc29706b60d5c1af8419083e0fdc14b835b06ae0d7c20c82ef0bee252c40e81f904ae13cc5748171193a2da212bc2570ee50fde1ad83f712460d6c1fb88f5052e0d5c1af8419083f17241b585f7089a3acc279873515d228ec64443f7852e0d6c1ab835f08320bac20f896b1aa6256c21384f307ed109e1ad835f1aa625ac17585f715d205c45278ccc883f0d6c14b835706be10642fb84a90742207c5f889628743171c75987350e6628ec72d836b1fde0e8475e44198832260c483882b023e2c9c74144198832204448788f306ce07e452a89148833106478b8b27083e26a220cc41912ad107e20f82e90b922bfc3a98836883f255c5938960883326744178bd113310fe678b8186832f0d8c17781970ee50fde4f28ebc878724cc425899713720f0c4ff43f1833e2b821ecc36508990f264878ec712390f0e0fc88a8876f131454d8ae8876b217c0c38a3117e2284a1d0c1711645050e2d485af0b6a050a0b3c16709d1066608a8198873b154c20c4279839209e208bc2f5022d0e6e0e590148633102c62d418b885a062a019c03306310e561ae8a86872309bc74440c58b9603121c7c0f719d10dde7988b1a86e7036466c436f807a33ea1b6c5cb19890d4e0cf8ca6826f06b409b434d83ca3bc21a2c4a912590cee1ad8c4c863b16fc1b94319803e10ca18bc4ed15bd0c362eb87c086170bcc60f430388f61d4217bc30d09750b6e07783b4857711fc5af84bd12ca1d1c17b42af80ba3b0213cc0db17d1027e14d809e837b0f74467413d89461d2c603870f027a13620c3c2af1292061c49081bd0e7a1cfc38e86c90a0621e416b85ff070d06f613c81bc855f2524247892885270b3c2438588850f090c01442578eb63092121c5751819061e4a98bfd12a2254c2dc8ab30e6a061c3c288c4830f254c157824310360d7412b8ab30e6a0a4c4a084a91316292421684f109ce2d9c14387210f5e1ec42ba80b11106061c3d182cd115e08cc1238d17129a1ffc284851e852717144a484f505250a1e4a9894915661cf438e82af0486206c391894109ea140c2bc82ba84af0b6c498424392a2172c16d8931062e250425484ed06060c2c57484e512a617ec2ff8171085a16e45fe85d10e6a404412b88c51476067412187af0f620a1c2e0850b0b6e1f1417382f9067e244a18bc94909ea0c2e4a489530b8a) (ReplayFast.packedGroup 6 0x98416a80f90dd207d405c834702ba0dec6938c871a82058c1278cd50a4a069469e83b58f3e0e8656281ea870b112c0248405075e07ac36683de86f7014c73d816d02ba03e42c08d4686a73b7c17e434782ae05b46a242b7856e197219cc31f05f9057610f814104c10046615801102b90c960e581d71b510c2e6bc8e291b4a33040e88049034211a2180c44109261eec05142fd8f5a30f217dc5d70b6e0bbe25884af00710bae029824f0a16331a060cd511abe32346928cdb1ac203046ad42d5843e167c12742bf90e20b54447429d852e1a12142c64f1a7614b2133c059049d086610c8284847b2dcc29c803704c508a6046883083cf079c1a38c28840b38c46608e051c5223746ea41a9839e076469641a780da0144688419b837607142778b0a82ff3c545578cac82eb2c5c0d34167853a1c1a031c5bb12b900660bf801900c6252c4a184f502fe0d5c0318915035200644a1817706b6248c4a581f902ce05d45ce4167922a0d94491406382fe0d7c00c81a906b60a5c0318e83138e05dc6a989c1127e136a031c16702fe00640d4835700c626a44d1899d03f2066c361838d05ae22220cdc7010e0d018e803869f1d863ed43618c0f02ee018c50e416782fe0d7c00c81a906ae047c50881f902ce066c64741a986be218c0bfc1a9040a05fc5b68553035205fc102823d200e1a94335822900320d7c15f878704cd0afe0bf81a906be2c9c4214267964e401c76186c300c6213212bc48d0b1108f61ad81a902fe2c9c4df422986b626cc1028019045208f40bb89e0847b0d7c4224229835205fc10290070d3e3ed4607420583520d5c102817f164e2662102c1a902fe08a41af8357164e20bc0fc820484530d5c0d4817f06b62c9c4c14205840a0e3457886c30b1e3b72102ca4d0b0607e45268ab30e7a1c7410241a982fe00641ab835b045206a44878907121a242c0fc871b168906a600c817f047a24f449b81a90dfe1c1a0d4c5f7003205fc114823d04ce24f449b81770b721c2426e841d04ae1cd433386ef0352026c2238a97125d099e49e893709460f3c25b87050e7a095e5fd8ab2847b08a400c835b047a0c0448d423d84520d6c0bf8177047a07e427a84db123108f676586690cd61c0c363870700c62462114c35f0032205440b835710220d6c12b41f581ea3d820ccc1991e32079c595417f82fe00641af81f506b608f41338229126d08f648d823d1279099e0bf835f06b607d415f881304ce205a15fc17f03ea17dc2fa817705d6249c43b855918222acc39a870120360e8c26e83cf08860f6c20e892f128a11d415f8bba85d707d40bb817f17fa2acc39a901b0309095e1338812847b0c0440a4229926a099c48c417f86b605fc4df835b06be05fc08f883e83ef039c7ea417f83ea00641af822904ae047c08e823d0832099c0fb81fb011a05fc3ba8ac68583142c03c4257845207d400c835f04ae2134133c4f507b1095e114830103e908a60fa801906be08a412b8a0702ee213a12bc35f023e216a114c41903e908162c2850683eb0d5c1af83f882cf24540b3883683bb0b5c7f9419b82ee282c08f8942831f152423541798aca066a0b3c11f133901ee7528d3a80e70364528402b8a6239c200cc02b0b9e170c1ad835706be006414b8073149601ec2fb86ef0e8a1b0c7da81671f4613cc574817102f101ee525807b031e2fbc0b3c85112b501ee428892280e700ac2e589470056173c1ab892506be00642e58073162a2162039c02b0b962832015c07302ce17dc25484e706b60d5c1af801909e60a5c2698a4b005601ec0cb83651f4616340ee8a1112962f7442e41dd811a1bbc38c8339184a07dc0fd877d10a63f6457e866506a501ee52586191d5a01ea0b3c5f7095201cc27384f3003216e40b386ef086e30420b3c16706b60d5c1af80190bea261c48e883d0b7226ec30c8c11023e3ab43818547097208141e78519046614bc4e441678b7217dc254807309ce13cc1ad83570032059c0ee8ed5079107760b385f7095201cc27384f306ae0d7c00c81dd06ca3e820eec5b9102207e419c416780322ffa039c07300322142039c35706be01cc279817106b6006414b8166832f0d943a28fa31f6a163c5b4402b93523a0c41b891503f200aa0b3ca4b0dde18643a2874b0eae3ab47da866b02ce26a47418837122a166c4ce416780f60d947a68b6880f7354c803892280e717dc1af835715361ed403d84a909a20d6c03982fd07ed01ce254835f06ae2a6c26885f709ca2f6c03d85f10bc61ed418583c500e6310c614811514d6050c06380af02ce12a426885f709ca11fc24e418f90a220720b3c35b0bee17d423b82e5196e0b0a03dc4a90bee13941af83571536134403d8bda825f352469785191a8502de28082f680f70d5c1af84a9016e063c0ee80c70bee139454d84d1078a11fc0b880190be2178c09785470e8e0bec112816700f61f740cb80191821065e482891514723fba03dc35b06ae0d7c00c82970b7e01ea0b3c35f06b6355c1998a8d1a7605ba097c5f706be0d5c54d87b506b612a405b818f09ca13441e2807302e2006462185f5052e04bc3ee816700f717dc0cb8851095226a403d8a10832f1d142ed8fb50d9205e6428817912c2256c80241799fde3a0c3ce883682cf17d425485f7188613941af83571536134403983c5016e)))) (q (q (q (ReplayFast.packedGroup 6 0xd4620b876c83230d440c8432f86c6234a106ce291c5a101471a42078bae1f3c19740ab89de3b9410681f3015614142798206868b284c5f8885e833715ac4fa40a9833602a2101c2030f72315c2088c5c8337066c2a9855511250ce62b488da8337066c2a98187046601c45ec887e8337063c2a383991892158c1e7819a865f12a41a2431587c61b4a15cc56713e90ad602c805d038908162b488ee8233159c501407180e202a205fcc3710a102a62a9851c80e3050405f818f0a8e142c61f82470ae6149c60982970b9a17041838557015205b40b2816b00e216b432f86570cc20cbc55f8b390ca60ffc15c82b514b21e8c08c40718a8e142c61f82470ae6149c60985c10aae277c0388039062a0db2054c141017e063c2a3850b187e091c2b98527015217342ab8339040a16b42d785d70bc22cd41978b391d3a002c15c83ff08e62962197c4c10b2d08162a3818f0a1602fc61f8557048e304c2e089df018a00e205fc0bf0ac6214205fc18f0a8e31242858527017e3b6452c40bf831e151c6248ad30aae063c2a3850b0a4e312403083e3040a00e2054c18f0a16151c19785730a4e3b5c2a3850b187e091c2b9852718260f642e085570d76125409a849d08ca118c1f180fd05f200e42e680a90c0609741be80be815304e405483310bfa04440b7432f865e063a1ecc47b0b3d0cbe2a384950ae2312428586d300c2081412441438b66050a196c5b30659050e2d28142865b228c294414382860caa08cc2f900720bf425687650231050e0a1826280e3142c2e685c10aae151c4ef84cd00e2358a05fc1410b9a2cac05f832e85670bc4159832c843b12a410e43c986ba334a1bbc08706ed0c862da832109a1099e162826705910f1e2e284f5093d0e1e57d873f0d9215fc1c343c389560d1212dc25b13a90ede16788c886eb063c1ba8c10838302c427881c0874f047c79e438596920cba1bdc3c70e8d0dd62b289e8868f08cc1a3429385261e221a9cbf50f6608cc08d834796c61c940d3426586be099205bc7db016d0bee3ed82fa85df1f6c17742fd8fb60bf20acc7db02b10abe3ed82ae81131f6c04440bf8fb602fa16fc7db05bd0d163ed869486731f6c4e643298fb62022192c7db196d06463ed819086471f6c579431f8fb6220a18cc7db14b90c2e3ed834486131f6c5ae42f98fb629aa175c7db05f10b0e3ed8b0c85771f6c18442b78fb639ca154c7db0cb103563ed80d480731f6c01c41798a9a05e20cdcc010b1a1dc200dc3dd0336162c2c682a900350a7628d8517160509962ba80b10595096e24689da847b0d646b9420d86b22cea103c7db0ec62c4c14582ee840b097c3b441f584d2296a0f8c35917bd06f61b18bf71cad06d62aa82d708b5069e1af80b10aea0b320cdc56b037906660e781fe83270834403409d80be02720c1c5b70696339a0aec15d18c62ee4727415d8c120c6462f41598b8217644f18ac08287143c10f85288267110438f40c190d622b205bc095148101b60b6853d00a6056411e839901720adc12f814301ee13841718e7b07060a5c1ad801d003e01440c7815702d201b4069847b08fe120c05b83710336064c18580c0816f0d6c1d383290bce0bc419d406d82d2055c1ad8297060e01b444184c1038e03441ba871503e209940ae83a7040e00340cc84d303ea04cc5448ca3016e3232099c6390c6a3d9c388813309f21404696414382d2058c0a14147831e2e7a0a1c2b7028602e40b68159047a014c38a832300160c7c183853b028e060c7078cc11a1635246d282a3157d060e5a182bb0305051e1cc818e828705a4029823d02b214f429d816d056e097c18380b9073210040a08b35053a168417881a70e2a050c0c782c304ca06d40a38bdb040906d62f985f50aee071421d825b036a0b5666081a51b49069e0288da3034d0ade0b6805302b208f41cc838f031e1c5471a85811c1d0a76005896684cb00040458cdb19e2036c4ba425b9b1633dc69a8ca11951063e0c7846708d6153444d4207999236bc55f8d5082bb35846dd8cd1157e34720acc16d02ba081c02a83bd047a014c0368403019a05040ac415d80aa0ef411e805300da05741038403019a05660ac8264840f015411e8053077a0fb41f485711891057602a8e7b077a173c02a8d1900da030c0648a6b08060ca412f853b06a5014e0368053043e0a4473d82610186032474c85cd02ba08f429d82eb077a29ac01c8139017e0bf476f8d4e83eb333c6af8abf1b7105760b18207017205740b68cbc82bb081c0ae80531cf63a6403680c3043e098416a8533060e035c0fa82910116096c6768b1d02063eec0eb83391b4d096e15b820702ba019c029821f04c239ec74c82d516f60c1c06b81cb064a343c2258049053a096a192c1cb011634fa15bc20702ba014c73d821f04c20c1c07c81f50172332c6d981631a2a0a7455f420782da014c73d8e99043e098416a80b903ea03e45bd815d040e058c65f82b71642014c73d8e9900da030c10f826105aa0a440fa80d701f20c1c2998b7b02ba081c0b1808b056e33bc0818fbb06720c9215bc08b043e014c13083071cf603e406b81cb1f76040c684420782ba014c73d821f04c2035c37481f5017216040298163060e093c28a83470002326c65a82b7040d0d1e04583851b3233fc0e58d3e82bb014c73d8e99043e) (ReplayFast.packedGroup 6 0x15423b401d803a00c41f68c4684633b0c51d822e82d705ac0b28b62825304a40564037806e2a2a117d0070506401210ec24b01a108660bb8184841b1a3c10c41bd985e3042067c071019d060e39a873f1d8628ec364821682df00c410e41438a26050a0a7c765029d0576128818281a302a403d80cf8b8a19342e940bf80e2304205acb4316c209ac53e40a582ba05b4106407b82de034428580bf00f215cc03d80cf0b8200642288c4d00b606f405a82c5014a0b920dbc35f049905be068850b017e01e406780a90bb20bc41bc84a1079e2acc39a870109660ae460841198a720c8208bc0df0601034605481191821008e2d885ab004501ee08b80bf00f615cc5dd80cf05ba2a3405480d10662082c0b740d18236304415c8429030d01ee05f857306b608bc2858079022e0b7456682cb151a033c2e685c100f611447528295036e2fcc19880d102de065412d8a7e83df0cc40f7422f819e02fc2b9835b04da157c1658c33187e08bc2d2837106620c9a08bc0cf022e142c2e080bf0ae60d6c16282cd00f2016c0dec45107d20a541e08b7482870bcc1184117819e045c0de855f06ba050410583ab028509b62af8bbb00b630b208bc0cf022e02fc2b9835b058a157c60982948287050c29441178b9e0d543118573059a2c7c1458573022e0d545e9837105e21704131838505f6016c5dd416f828205ba12dc2f105262fca0dec331019f106406785c7015222842e940cf886606f403c850b142a02a42e385d10e6a16e40c382e9086606f403c85090e5e033c25183b713f106f606784330b8e02a42e887350dca15cc20a835f037a0ae412d89d513e6123c1a3425b84da0fdc12d41bd879e02a42e887350e020e8c3ca89f8819f061c0548415086613bc0de82ef0416171c2e887351476347c08d80cf02e23fbc3d283958ace2652177c4ef0ae60e541af824d0fbe06345dd8451013a0bbc18c4433986e1f0a217c11f085313ac41d85d0882b105420cc23d10a1105605485c7082a0ae42e944158152171c2e887351d86061c645877b0823159c42443f7891609b212bc56704ad0fc65a08734876f159c3e1426d876e0b34162809b0172291422987d704d901ce6718072878f22947ef4385870a325217bc1d905ed0afe1e382be85f70c8c17d43c785ae0f1a1eac3e3083d0f1e16988d887870b3c5f24081808202021a3c9f3078e27c205ac0b505890cbe729834686170f14268421d843a0cbc18543a788520f32101c5e10bae177c0048d0104050b7e2e582df0a890df60e481cb0c923a1c32f435389e2119435d8b8c869f2ad41e18038868f276424689e6865f10bc06a429f853e30d215ecdc500ee036465f429f9bda10346f8429d9b7e32ac14f8dde8527137c2db420388ee10d2000c03f007a00020aec20302b909f613e8293082e1044625429398a6104c714427d9c6a314420a8e26849b175c277824c847b159c4b74217981e0fc4803401b803606f4413818717e225ca0dec01b015206f413e88ca837b006c0de896f042e15c44bc897312d202a40c38ab308322c9c39f859502361b241a38b02842f006c4bc8973037a25bc4be8217069e232a10bc0a90aea2acc20c87350e7616443108292837b006c4bc89690ace123434d401b842e006c0c385c70152174439a8ec30e7e1b2439986a9147606f446b844f1119085e00d81870b8e02a42e887351d862fd4014819b0ef602ac22782a5100a322c5498a0e833720fc5f889be815720345f888e0812f025c04986248037171c054801b0ba21cfc36483f68037061c00d82e90b8e02a441f83a7137d006e2e380a90866174439a873f1d861b2400d8353030d006e21985c70152174439a873f0d9228ec1af801b0ae6118c4fa8187118608cc5f6844d132a08f44fc401b8866171c05485d10e6a3b0c197801b13ea1dec0c3856313fa1f8c50085c70152174439f86c90e7a1c7439a8a3b06be0ba4461829d04660af45f6846a8037171c05485d12022006c512856b06f9006e219877b0b8e02a42e887351d860cbc0cd81870ad61fc43f987f50ac6171c05485d10e7e1b2439e871d0e6a406c51d8ec306be230c3d9811d024208cc5f689ab0156006c25182bd11ee0f542248443042e184428384dd0cca185a237c4ef031a0f2a235c01b01562652231c5670ef510ce05489bf1396171c2e887350e7618840ce87d30faa1cf438e845b136e0d7c2ba80b115de164414989cf094610cc4e242938e42159459f82930a3d116e24685671a721bc42c481cf1e3d113625182bd11ee0f3c284852c888f025c04982ca886f02e461a4293879e0a4a219c4f10032175c301824c847b15cc2e0823c885b02e454882cc884f0f3c20fc5711e7233f2149c233052510661af80b117290fde313857b18210cbe5f0818684d3322c0c341bd97ea02a40de8269089e0cba0dec86f037a221a1eec5651169066e0cd8a12862f15c41f1831684d3171c5fa861f04d212fa1edc7bd034d08f6301823c8477219c43a823b11810a4e14981a6803702a450f801b13f10c862d48320847b176411e419386b6064a04fc0d9013d0f660708a9c85870c54161418b89da062a019c03500650c562868314836f178c2ef81b705950e662df86f286fb16ec30c436d80ca3d6218ccc430631041e0838d3282ab10ec0aa436381ce2de2002c1cf0009)) (q (ReplayFast.packedGroup 6 0xaa01ac7d9001f002c6f8800f1bea105c61a80f70b0e3782015ce751bdd003e007800b1be2035c0648b4b169a021c6f980bb1bd639c40158535099234dc03381d9006a30d40668de101e203ec6558d8f011614040738cf9022234ec0ce83fc81cf069453184c2819b002c2c08df0806b002c6f880d701da03d46558d8f01163afc01a40bb801637c42098c3501ee027e2c08de0810f1304007c00b1be2035c14f8ded01da03d403584051956363c6f5808b006a18d431b8fe1000a003a029c1571a6d01260058df1019210ec2208a731bdd00d602a8035087611045ab8dee806b12440b18cf8805b3a7c6ef400b81f230d40798cab007a035c00580490f2e01f40168df301f230d403280f31956022c07e8d8f01ae18a401a8613039235b2024c02d008f13046f9402d81fe378407c8c3500ca03cc655803d011603f46c780d7039e3f8430986370cde0db40168cf9034a1e4416881fc805b03f46c781cf01e632ac04580f9186a035c07f8de1001637ac03287ed0c5a011c3cb802d01862d2c5a6805d099234dc25e84c7029608940808039078a37bc55382971db1011e1b98c34806b18ac31b8629001637ac07f8de101f230d403280f3195600f404580fd1b1e035c1b186131bd2072c69b8113006a11146f784e3194a0d340ce809f0692377a01ac0a301420a6c0ce8e7d1bbd00b60458c35007a25dc1b6400b81fa363c00581cf001f072c6f984c51a6d002e00580f9186a01940798cab007a022c06b8fe10c6e0db407c8c3501e632ac07e8d8f01fe3784061839112ee1494030800f006a0b7c2ae400f87d6084c21d849119f1002e07f8de101f230d40798cab007a022c07e8d8f01ae03240618b4b169a0ef474b84c1099212f46f98d37039e0db40a5897702020894170400995962b242fc400783860a045d040038b56005c2b98003187e149c003854f08ca02e434c86c10b0e1912003c5e3000e2a4479740078bae16ac2d18645000e107474e84550e261b04205853f13d9001e00483770e6e056a001c5d90006001c1228294800f176400188af002e178c2d785ab0b4616b421d8573052e0fdc1f1842d19be1a24349806900160b343298087008e115400386c103aa0cda005c46505620332001c5ab0f8a178c2eb85d9002e15cc14b8003059602ec21f800f08ca2a4460d8009010e1a5c344867f02521dfc10a865f00ce3f52001c5e30bc215cc2928c470006002c1648a9708ee11e407f80d4801714942eb801708760a5c2a7802d0092186c3738e6b00121ac466f86970d7a1b6400583b117561a4c10686ec8093005c2a7804900a60332024c5d70bc214942b9846d1d3a005c02440cd83021a62016c0170ae60a5c01681310a9e175c2f0852508da3a743b28749019a039c0298180819b2e145c58b0f17022df403580cc8263153c00580e682530df433040e78bae1784292846d1d3a01262d585a30a8a053a016c54f0c361b9c0048cdf0d2e1a6433081c901ce002c7e98692800715cc2f08525188e005c3b287490bae10ec06380d3038e00b401a8af512ce10e42a78a6f03c211b437386b10d32198432f86bd0006039c03383ba805b15cc2f08525188e091400b8297064a00b42a780490252071c06980c70b5616b430d86e7079a002434b86990cc209dc53780e70262182c34941298a4a01242f0846d083a0f1409f87650e92149478280d3018e175c33881ed1ec21c4c358864718121b0433080cd945e07aa024c1e103c6077c2d685a306160022016c5250bc6178400b843b0ae60b2454b8477083a1b9c32987130d62337c03580491e66052433040178b820d7c0588017005a2d8c0e0810d019a090c3c981b705062c2c58080d304060a5416140cd802e180a016c017016213c41af8573019a1e2419083e3005a070c1ed832503122ebc3de87a2805b15cc066878907c613c4190812700590336278801701620d7c2b985c114ea1e8c2fe860e805b005c19283da802f082c05880cd002e2d8c1af81c1021a0c941158247048a00b429285230b8224e41af81c116c604343c484790abe04d43d18129093a2d541a5834e825317645d48ed2819b00b400b85c101620d7c2b9826504162d8c0e0810d02520c8c29683e300720a2c116855f019a3aa41a98ba90ecd03362788206805b00b400bc0990186033424e8016805b082c01643c383f21b24336838d07862b920d3c5bf10fa04b42ed81f3059e1a9c5b1874f034d0e1e038888106ce0e1a1eec3dd10a10ff607089c287ef170429685df0b6d0fb62b389d687ab138c21843c18d9602821d5c3ab14a50ede15a824887570eac4808c1d118d0eae45b890111d90e9e1ea807a870b176c60285d2868f08cc068433b8aaa230a10bc6c90d4e1adc10b4325848e091401c4001800201f208ac5b7044a0454192432780d602447c4423b847621d448f823911a90c86049809908e50c5621e873886033d3c36a8a3f07a10b0e53a87a282870a2c0a1402d862a00b416141458b820f8c1f2852105f200e417e876502890b0e6098039048e0b0a057c5730042091c057833a85f70ff41d342ef891e27ba0a2c2f50289086608f8b0704310b860308038852715a446b428389e215c4598426d8ad221ba12dc3e307ca0be2128c2e1031e15846e7424d90c6047c50c412986ba082c094423b8a2a08ea018c0b91cf6) (ReplayFast.packedGroup 6 0xb43178df30cea066202fc4c9053d01261b980d914d1010e36a8f4f07ea00547de402d81d200f41b9862b0c5e18dc33a80a1176209e421d80fe80572adc1634011805637ac0b18c350086057c6c780e1029a34dc08d801100fa18a43158f4f0d9e0e6c3938015021200b428a8ef507c210ec25a84950e0a37c439e8e59065d00460158deb000a00443cb8e6f1be100b62b0818f1be900ae0158ded02c630d4016815f029a363c69b83d9092a37c2016c02b1bda30d40168df10092057c6c7404988ca32ac22a8def07660fec61a80d9007a10ec02f86d70c6e02840ce81a1112e35b2016c02b1bda057c6c783d9029a34da015c05f16962d3446683bd07d210ec0158d6d005a34ec087810b1a6e01242858ab480930ef45af8af91bde37cc16384d50caa2a8c212402d80be0ef41f488cd09e23104093805f119a0ef401c832300be23341de83e9002e00ac6b68b4b169a058c0a68c351a6e041c0168223099900b631780051b7e032c1718de08057017c46683bd07d215c40028b4b169a02540868039064600ac6c784c102c637cc61a81cf0256067427881b1036632ac56785f9007a12f426384010bba0abc14e849d0fde14046f8402b821a06b414240118826058c61a400f854601ca005c43b07cd001606680111be600146c781cf001637c4280800f01ae012424986fb0cea07fc0168cf9000a363c01580c7033a068405d4049801637c422580491bd500b60058df1002237cc0028d8f0a02003c06b8045034a03f46f5804911f60282002c0111be6001406480c7055203ec6558de100ee33e4043866301460a5c14d802d1bbe35b40ea822d051a068c082897e8147021c31c80c701920aa465580f5186a00f4015800b1be2035c5448133014637ac6f7843b1931021e06380c9055232ac07a80e7186901de06380c9055232ac07a8c35007a03ec01580111be600142d485b5001e002c6f880c316962d3408781371ada075403b808704460abc1d680ed0f4e093c12485150a4a0a5c6f5844b151218fc1ef40ed818e03241548cab011603d461a803d0016003c15e4087818e03241548cab011603d461a803d01f6002c0078977057901de07d8de1018e03241548cab01ea30d4007800b1be2017402f89771b7e37ac1b782a300af1a84544402b802200142da800b1be2134c01580771ada139c2f985f709da015c65581a10346363c67c80f501f63784043805d00be25dc6df82cd1bd60a8c2258868810f0014269802b00ee35b402b8cab034633e4087899e80af001426980771ada00ac0ce80ef1b1e067c67c810f00ad01de002802b033a079c0788de88057004406b80ed195601dc6c780f5186a021c0158ded0202132469b811519d604446b6411580ca022c563411181f6378407a8c35001e00b43594101802200ac6f68df303b2132469b408780ee363c07d80f501da32ac00880871be501de0058df1002237cc06b807681fb112c47d879e81e300442ff8df281db002c6f880111be6035c0778d8f00ef14040e784f90d7e19dc0ff402d800a16cc2d485b516960a5c14d80768023002c6f880111bd600b461a8d1b0c521b540f58081898237b203bc15d1bbd0046002800b1be201dc26084c51bda34dc0088c3501e205ec6c78e93058e35b410481e6802337b400780d701ea363c0e5801080ef00142d985a90b6a003c0058df10192030c5a58b4d1bd203b465580fd1b1e03d415b8c3500ee074c0eb8d6d1a6e133c6f683730c521b541fa8cad075a37bc1ea81150876020203bcc35007a37840458005001e035c03b839112ee088c5c340fd9bd2003c06b81cd098213146f680111a6d03b60058df101da03bc61a8d8f01e313040788dec817704ec6b64035827e124a002c005005b03dc05d400581fa32ac0058df1006a37b4002800f0192031c0618c350202363c15b8de1022200b404081291bd6045c6f784ff09a605fa094cd8f001637c4279800f01ae0ebc094836f0742030c06482b71bc20b4c38f413f8df204c67c081ea825300f431586330d9e1bf41ef8c61092502066f08dbf01021a8406e4117877e149460541118876001407e8cab001637c42208def08960c4c6f54101986a002c0788df081ff35b46728dee81fb002c6f88005006a37b40768c3501de363c078c4c507b234da01ac4c1000b002c6f880c916962d346f980050a02363c07d8de1005637b401684c7097a0dea016c00b1be2161c6fa402b801637c46f9848d018e03240058df10a02363c1548cab01f63784015829705460a6c0168dbe8057031c064800b1be214046c782a9195603d461a800f0e3e359c31c40059be600ac6f68035195600146c780f501f6021e07880871bdd03c607a8c35007a03ec6f0800b1be2003c06b80f109261fdc37b89770c6e1c7c14b829b005903c60058df1019210ec22580f0800b022c035800b1be2003c06b80c9000a1bd4249843b0882112c6f780f194e637aa073c00f0c5a0dca040cc3512ee02046df402b80560336655803581e202ea015c00b1be237cc00780d7011600d469b806703b200aa01ac0c9018600d46c78173017703346f04087986a00f40328de10116002c6f8800f01ae110408b84930fee0a5c14d86f512ee377c1148013179235b41a48de8806b37cc0e7808b001637c400780d7006a00ae30983a50dea134c249843b0882))) (q (q (ReplayFast.packedGroup 6 0xba43b98b4f1d4e073c0be404b885e283a024c10f0b66179c14240478be615d41e54045941e01144c680471352154c487842f10660c742b385691326005c4684047921e011c1198045110a08e4468801700f626a2023c8331352283c054842f121d01164d2890f02f22212021ca7d007f2f042048bb6806b17045eb402d917e21cc4328241110100ae0fd8c930a0d006600b8028802b05c41b08cdc800f13c41af80b1000e0992009c5bf0095004600881bd002215542a4888b0a9215541c3401184960afc1d58250800b15a44744001802233e400c8c35002600046f780051be213042648df31a6e040c0ec8aa0800b001473780138026363c0a98ded000237bc1d9801507f600046f783b30dae2a8c2114019802605a46c740159a6e005401a8df0802b10ec0008def0026363c220843d195637ac02d82db1ada0054072803e802b07446f680011bde00547b38326802b074400884bb19f1004e00a802b1956004c03284368027004c00a8df10a0203a40008def039e02440088cf91f123f844e18f99033a067c6b68019005a011200cc015003237ac6f880e9000237bc00981cf0122004467c83bd008601167588d368087001400a802b195600646f5805b01660a5c049811316922a6c01c8191066a0d2410882531bbd00b600a8ded005a055c14f402d800234846f74019802a00ac65580131be214040008def00ee10da00ac0431bd6004c0008def002233e400c8cab088a124431c86371ece011c00a8dec8033010c00981cf000237bc0088cf9008a37b400c832700923d9c0168796808b00046f78013039e024426480151a6e3a4c03380451fb1012600981cf000237bc00c8d21064d011e0008def0026073c048806b00323f82022c0e1086d010e00980431a6e004467c8103000237bc0e780911736052c0708de1152230d2021c0011bde004c0e78ed7186a03842648ded076601bc193403588761252016c1570185004e6f984c1002600d4015802d053d00d66f980051d0100b605c8caa8027004c6f9402b802233e40d2802c8033036c07084371955004e2608ded000237bc0088cf9098a32b40278d368003000401580468003006465580011b1e004467c81a5005a004c6f5804d014610ec0298c350f2e0122015c0011b1e0064655801119f206940168479000a005432a8637012a125a00cc0011b1e00d46f981cf008a115c6f880011b1e00d46f98501008603a4230845f002637ac5a58b4d00aa06741008383005618a468d8c351fce00643074035806a020202ac0011b1e03a46f980430a0207fa01ac0011b1e011422b8df1002637ac01a8d6d011a072403580e902623e2201ac03500aa026400281e901a900d602284571be2004c6f584050002363c074843b1be6140401a4055808a115c6f880131bd610140008d8f01d210ec0088cf9090210ac6f98043039e14040ff8493033a067c37a8d6d06022d2469b4045814637c40008d8f002637ac0088cf9008a13042628ded1a6e10144af804f9d2a130a022c0011b1e028c6f880e9002637ac6f981cf0a02010c0ff819d009e30d468d802b0c51010e015866e800300140008cab008611e422b849a808737c40098deb005618a468d803f82d230d2015c0131bd61b547a781eb008637b2000c1690136004467c8005186a036401581a31ada000423f80b6800330d40098deb002237b43cb80010c521b544af402b986a03640088cf9002637ac0268005005a11e401587970cf60122015c02d002233e40098deb009a0c0c260843b1be600ac050401396b2004c655402d9be2037c0088cf9008a00b461a803f1bde11045d880490c720a7c7b38043898200546f9403f802600fa016c03f1be2004467c81691b1e055c69b802d01be0114021403f9be237ac3c58c35076a00fc6f640438882130c55b80a0807f037c0088cf9008a13046f980150caa18dc3cf80a11bd610ec02a8a34805b004c6f7402b8c723d9c00ac01119f213240434013877e004467c8013005613042648df31a6e076425d86551d2618dc3178373186a01540b48d8f0c761242009c0131be2115405140138026010c61a401381be00fc6f6801119f2011403e86290daa0fd400a805f1a6e13146f9802d0026363a016c01119f20694280802c802737b401f80df002233e4022807d0c521b541fa801500be34dc2628df31bda004467c804501be01f4314806b011602240098de88113297c04f405f82f63a4c00283d907a2363c0448df280872d64655803f077e37b402a83e90876004467c816902ae363c69b84910396010c31a403f877e121c0088cf9053e01545ac816907d232ac6c78157087612446a68d36805713040028df3007e2a34015403f88fe001402f8e7509a600fc1c58df0807f004467c8005099234dc17b8501091200fc6c78cab035e2b3202fc47f000a10ec22a845d195600fc69b8a8d00bd00fe0088cf9000a076425d8655016e18dc2488d8e805730d40088cf9007e35b405d843b08aa11746f8805f1956037c69b81a30056028205dc3bf000a290c1f483e71be2018403d832e80a7025431c8f6700a602ec6b64053858e014a05dc01119f202ec26280c3898634da05dc01119f200146f981cf097634dc0f28328814711e40028496812b004467c843b08ae12446554087995e34da03bcd1b15720c52016c0d906e6) (ReplayFast.packedGroup 6 0x2c2e0802d0042003c5308b65168e239c7cb8f350c52020c233802e801f0084016801d0012002c2e085f10bda003c1258267042200c4473802516b6096479a86290106119c2b08bca804b013c2e0856106a1008600e85c10082009452d8021006d00962e0827b04de0092020c00b0b8200745a38021005f15845c7402d8012002c2e0802d0496088475b8297155a01840178b8914c22a540208b7e805f00bc0168221155a01842e0824b052e3adc00e8009006209bc5ad8a8f16a2010622584130edd00c60048040805f00b475b800904422ab403085c104960a5c018802e8083160453b40318bda17bc23b85c10b0205445d9402f80162e245308a9516fe015c03f402d8016003c694802d171d003e00485c1001e29dc2c38036801f007400485c1001e2d6c2c380258ac22d82007c01d005e00c402080090b8232ec33e8f350c6e18a429b8467004a15845e5800f00fe30c45db40318012160459e402f805e00c452b826f165100c613a81f4805f002c5308b2f04d62d1a00fcbcb001616045c7401d801617042f885ed003a156c45988a514fa2e3c017801f16860b1413a886c803f002c2e085f10bda087c00f402f8b820a5c125800b171e2d0c14c8b76804b00242e08561005d00760188025003a002429c803f8b022f2a018c5c10b3a16642b0853e804b002c00e8b8f0a72002c530800917122e0c206804e803b002c2bf8a6100122e2420b804e801300b4004400f9686002c5c785c10be217b41668aab0756087421d80dc8013013c004800b0bde17042f6803100ca15845c78b4304ea038c0078025176e05440aa801d019611ec0058b8f0c5218ac31b80dd155603cc24c80d5178e071c56a400f80162e3c13a85c107ce119421d800f155500de2b08a7c806334a453e4009807e0022010c00b04e609c4530401f84ce092a004c04f1a5200c469485c108f600b453e8037080613042648bcd15d607640058b8f01c601942f7859d0b3217c42f285ed0a82008400f80091d2612ea01fc061001617042f885ed049600dc55683ef08ca024a012c075004a00fa018c043004b00940918a70804b101c2078a6c80430174148400b9a52008400583310b82051a010c00b004a00c47bc82891b4200c42e0824b0512002c09a804f0ac2063c010802f16860e7c2608891018100c6025800b05ba02dc2e0804f0ac2063c5cf839f00e612745e5832f012e00c453e84c106a222445a188b1030e08fc51340318bde17b40184097809e16742cc80970a8501ce05b859d0169012e0058025016e17042ce856d00e60344054856100960c7c05ac4010249025e1c7802e8097002c2e08561173e0e7c02782dd01a612740b6816b005e012c260889080e702dc2e0859d1dc2345a016c5c1031d00865cf8b99082e299a005c021005a3c9c2f685f1012e1efc6d08a751fae02f4005402d8f7e0ccc2e0824b166608ec016837f06ce2e42010c7bd060e170453a82e51fae138406b800b1a52063c5928b9f06360084575400b8b82004414b804f0ac2063c5e58aab14fa104c1a88bb7016a002c03940b7946617042b68a2c81670d5c02682b2809f27bc027833910a1013e059804f13de16e405d896d00a61cd405b86ee817702a40ed80b787da005c42380a313b902ce2b689ee803316fc00c40ad868a061a051cbf1030d012e0c3804b10ad02862b488d2813f08cc37781870e520e5204cc55f187d023e4c483a30c8101f603e8186811b061c5ec88ea809b023428582f1184217642e0804d05f901c62b48070811b09140a1404d848e1f1403d401980320132045c01907f9021600c845a80d70064187403b80321baa010c01912e9007e00c8fd8801b21545f88a088003058c000808501ea369407b80b91982342c00687910c723d9c0ab84c31a9100367078cc1052e0a8c3c68bad1ba9000605c8cc11cf63d840288dd51a16000471b808b0c7219cc0ab81690352369416a80db07521e440fe8ff51c1d000601080b9151a39ec00f8051007600045cf806b1c6a05a4532800d037613c4056828703d217d475484e308e900ee685816905a900060008021898238b2000ce7b151a38a401d801f017233041d781691b4a036c0008d7903d206541dc84d31c6211141e084208003006405c8cc11cf600845468e2900a2342c0358e3502d2369406d83af1ec2375401d810502ae29946a4843b1942028418386350c0a0984000408b9ece055c6578d4880d700645468e29075e01ac73d80511a163d846ea803b01723304225879f080a18e444c86d107be055c097823702061832003c11b000d00663fd80191d6617143fd40198ff615b43f98019030e1cd404f8667011a022c2b3808f0ef22b8c3f2408f802e1f8200cc7fb0ada1cd4348808b011e1fcc3d08569055a08cc03d87e5011a28ec333808b030e026457180190ef1027e1f887fa8133061c3af87ca812b064c0b740939eaa0b3201cc03905d6341a048ce4d1ca2104c632408985e60bd401c83ff018a046416f40879006313c00b8c4481032aec55e85f880fb1ca4022407785ae095a038c2390f31004e2b4801280df16fc09687990bb60b3c11986b717d60b12026c6ef0eae1b0c30c86ad06ce2fe41c482d90099019e0b387b280bf144417d40238b4a1674011405b85460a940d540558b720e12029c0711565013e1ba89ea809b)) (q (ReplayFast.packedGroup 6 0xe2010c007003a142c01082f1006100860008021030e26041268600802300040078187004600842df86191d5a004457640238002005c12640218002021c43181870002313c0038803001e0d6c2eb8643033a008c1c98a330a161f14010402380460072010c191095e0c5c1f1822b00be0082011c001001e1ff40038803189e142c3e2835b0bae190c51584a916ce09342e5803505de01240ac8d0904560086079849c803b0004519401183de001e000800f0ffa26c450c8007030e09340088c4f1006062c27680af095213ac0258361007e0be414740118002001c0c3824d16e226c2003c001143216f44d880870022003c0c386190e8a3ab47da800680230004515808709de28642de89b1140a123410581870c323ab4008809b003a1ea2008c00f06b62e940e2400f8002061c4788011001e26c200fc0010b7a28ac00590170279006e00981791461004e00088bc802300041aa801106e20cc40dc85cd146500460c38001130222f4000801311e1003e03888bc801b00040434009800226c42df8087177a21f402185db11e207cc7da86a706be01bc2f9822e800b0004515800b10c6061c10c8a18800713bc01987cf064900060008003000a007c11980a90b8a061c2e887351d860154461830512e608f408f8017104d0016001801f030e08cc054808d00a9000e00181ef0009000e0018001000a014c39a8009030e3b0c2dc80250dde15cc15c80af13361f9c39490070466046c198800d0b9a0b04624814104b6051412f832a801b001400780008007016c000800500a61cd40048187015210bc761800d0ae22c9c1fc872915b608cc055835b015e111c001800f81320c8c19881390045000e00180530e6a1c0428585cd058200dc1e7825b04aa00b2006c5b9001900260028331001200440078005000200a4020826308b10046000800f009a00a2007c04f0016014c39a8ec3001e08cc346807c801f014c39a800100f6107c00b83cf00410026002835d000213bc3e78d23001e142c018804f00220bcc27787cf000a0d740008571002e2d9c12d832d177600241db8b19014d0046029873d0e3a1cd4761807b046601f424785030a0e13cc0f982b50111003e00780530e6a16e410286ee801f348c02987351d8616e400b809f00f5001600d80bf000a00040c38011001e066a008c187000a006c029873f0d92000402d8fed06c2003c008885b030602cc02240118036014c39f86c900b637040008005001e3fb41b081f90166015a007c5670c0606dc00b800b13fa13d42e286af009d00164288641030e2c9c08e81210526006c029873f0d921cf438e800500561aac61b87350e02000402d804f001e08cc20f83cf04b6023c25985d709420de4102400f8b8a1c0476182ff0b2a0bb425981b507a60da401d806901d50026291820f1db200ba000c00f001200040088bf31a4605c400580a915661cd480d856d144a061450940118ec202a42b6818713562acc39a8a3b1d86240c0038346801300440c380610036014c39a8a3b1d86001c02e80610aea1764278835f00110186067801a80bb15b44d5405b914e2bec80885b900b6228430c405b81460f7402d80171009016e054826d18210166237803080af201441a81dd107d01460288399035501461538ae50cd219ac75686c7060a016c1c6404b965a401c0b8869f0556139a021c5bf0e8901062b9835705e209141458b93163e0f1a01fc98106d626c2003c729200e08cc00340098012183a01ec00904b900de00489de80630024186402f80120c22016c0090575007e000807b003e13c400b80a9084e16e40148ab30e6a009438084b9023628ec00d835d1822061c04680a1041606fc118817106d60d0c15088ca804b190437740218e0216e404786ee803f013c00083a700f615c45dd83cf07ca007c285807b030e171401087e7141e1a3424786af00160e7427983f31d1e172c25481591001008605485c50ba21ccc354873b0dc21cd4380842f104e2014174885b096612e4247833b094e1294090841b046a09ac035401f8152061c50a842f10c1000600d87610002003e2b680ac80032bec39a8701000200241f3820b01a215b4027818f092a1584007827d014a19140b284c1098e12f40488225049e01641e4800b09ea27ec3a68a0e8003067414b83830162082c5b18001031e15840b58c531982369401e822708d100060b0818f0ac20002007c0a902da0002005c01f1446002c0ce801b0152014c39d873f147a18843648021001e005c03d8233138a1fa44fc88ab05ae370403b8fed04fe0734045400f803e288c00d8053001e1cd2010c1870042288c00f801b00a61cd476187291446007c00d80530e7e1b2439a86910016271447289a115ba39541ac82f116d500860c3852b11c9007e511856d143e288c0548ab32022007c2dc89890c31007e005801713f2286c51180a915661cec31087e90e7a1c740058383033a021200ec3d7009d003e0318a1e801b1044377400b9446003440a80a31269002600581570011002e00580090b82003c6948c03003a22cc00f401d81f23a02007c4c10017002400780f90dce002405c8e7b00a205b42f6800b0be20b3400485ef0b8217945998081153205a458881c51a61003e2e08561001216742cc8381001e0ffc0368540801f002c2e088b3007e2e3a004c01d0012) (q (ReplayFast.packedGroup 4 0x94008800f0e8a3ed400a8029030e00141b28799067a399200ac039030d004601f84d3006a005c25185bd0006009414b801f005600441cb8bef002a001200fc03f09a600d40018025030e009c0b8801f06c20d9466e8004803f000c01281a7003e00b201fc0170b7a000c012801b06ce1724613403b89a600d400b8003004a0034015801303f23704363871d184900e60018025002e00ac00081f900a100de00180250d8a3fb4009401182ee000c01283650b7a00440cb88bb0e8a13dc3618fb506820cfc10d8e6503ee2b82000c001049900d6000901680670004622402f8002200a016c001140900ae0008862804b00044e940218002286200dc0011301005e0008a2a802300043fc400f800223c2002c0011361000e0008011001e26c40018004802300040c385bf009e000c0438a2b202e123c3aa400f8002000c0058a2b202e003c502804f06222862007c0010022003c00b8a310006405c515804f0f562862008c0010006002c50c801b030e019c008401b803600040c3824d0041008e0008c4e8043061c3008010803700046278001030e003c0118802802300040f789808007061c0008002800f000450c86e310c5000e00d8001000e003c3fe8011004213bc0c6846f0066009403c809500050096277818d03260d6c04e8319095e) (ReplayFast.packedGroup 3 0xe00cc00380110016000c0128023005e003430184ed000200f41b280048003008401b8ead0e06061c000880b060a0f3c11982c10039001e01085bd001200ac2ed86a7000e09a400d4007830e004c00780210b7a000c00485db0056009410b800506ae2c54173800704660004008800b002e05d41e1803102e2011a009c009030e001c11c8012801300842de8009001e006400a80048033002401440158006009437786c31786004a004c015030e000c012800506ca002200ac003004a061c00a801900350056008800b03e20d841788003004a061c0d380588023008401d85bd0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31319 : (runProg 6 (evenMask 217) (s31319,get4 s31319 0) p31319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h55 h56 h63 h64 h76 h84 h87 h90 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4905 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),(R (R Z5739 u53 53) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u107 Z1808 107),Z6752,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7625,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),(R Z5096 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1023,Z6029,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6898,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3503⟩,⟨⟨Z387,(R Z5321 u90 90),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),Z6268,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,Z7121,Z2463,Z2463⟩,Z3708⟩,⟨⟨Z623,(R (R (R Z5504 u53 53) u117 117) u124 124),Z623,Z623⟩,⟨(R (R Z1605 u87 87) u127 127),Z6504,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u56 (R u55 Z2888 55) 56),Z7378,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4956 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5828 u51 51) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u39 39),Z6787,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3335,(R Z7736 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z269,(R (R (R Z5144 u53 53) u84 84) u117 117),Z269,Z269⟩,⟨Z1083,Z6074,Z1083,Z1083⟩,⟨Z2083,Z6941,Z2083,Z2083⟩,Z3564⟩,⟨⟨Z460,(R (R (R Z5348 u53 53) u90 90) u117 117),Z460,Z460⟩,⟨Z1381,Z6332,Z1381,Z1381⟩,⟨Z2589,Z7181,Z2589,Z2589⟩,Z3776⟩,⟨⟨Z654,(R (R Z5562 u53 53) u117 117),Z654,Z654⟩,⟨Z1650,(R Z6564 u28 28),Z1650,Z1650⟩,⟨(R u121 Z2953 121),(R Z7446 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4239 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4989 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5910,Z882,Z882⟩,⟨Z1928,Z6824,Z1928,Z1928⟩,⟨Z3382,Z7780,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z5195 u90 90),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨Z1121,Z6140,Z1121,Z1121⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6999 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3614⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6392,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2661 u119 119),Z7243,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3866⟩,⟨⟨Z702,(R (R Z5615 u106 106) u124 124),Z702,Z702⟩,⟨(R u65 Z1694 65),Z6646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7494,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5986,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1960,Z6869,Z1960,Z1960⟩,Z3443⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5273 u53 53) u106 106) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6206,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2334,(R Z7058 u28 28),Z2334,Z2334⟩,Z3656⟩,⟨⟨(R u76 Z586 76),(R Z5429 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1553,Z6442,Z1553,Z1553⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z7290,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,Z3923⟩,⟨⟨(R u71 Z739 71),(R (R Z5680 u100 100) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1736,Z6733,Z1736,Z1736⟩,⟨(R u126 Z3198 126),(R Z7578 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4539 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4929,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1822,Z6757,Z1822,Z1822⟩,⟨Z3319,Z7668,Z3319,Z3319⟩⟩,⟨⟨Z194,(R (R Z5113 u84 84) u124 124),Z194,Z194⟩,⟨(R (R Z1049 u23 23) u53 53),Z6040,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z2041,Z6910,Z2041,Z2041⟩,Z3519⟩,⟨⟨(R u1 Z402 1),(R Z5329 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1355,Z6296,Z1355,Z1355⟩,⟨Z2507,(R Z7132 u28 28),Z2507,Z2507⟩,Z3733⟩,⟨⟨Z631,(R (R Z5517 u53 53) u117 117),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6514,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7406,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4964 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5845 u51 51) u112 112) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z6793,Z1898,Z1898⟩,⟨Z3351,(R Z7746 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z289,(R (R (R Z5155 u84 84) u106 106) u124 124),Z289,Z289⟩,⟨Z1095,Z6092,Z1095,Z1095⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6957,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3572⟩,⟨⟨(R u76 Z477 76),(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,Z6350,Z1390,Z1390⟩,⟨Z2608,Z7195,Z2608,Z2608⟩,Z3829⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5570 u112 112) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1656,Z6584,Z1656,Z1656⟩,⟨(R u121 Z2957 121),Z7456,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5008 u53 53) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5958,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1936,Z6837,Z1936,Z1936⟩,⟨Z3388,Z7803,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),Z5216,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z6162,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7014,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3619⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5399 u53 53) u90 90) u112 112) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,Z6408,Z1487,Z1487⟩,⟨(R u56 Z2677 56),(R Z7255 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3875⟩,⟨⟨(R u7 Z707 7),(R Z5632 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z6680,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7512 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5062 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5992 u28 28),Z971,Z971⟩,⟨Z1968,Z6885,Z1968,Z1968⟩,Z3454⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5294 u53 53) u112 112) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z6224,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,Z7070,Z2346,Z2346⟩,Z3665⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5439 u53 53) u117 117),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u63 Z1563 63),(R Z6456 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7298,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4056⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5694 u53 53) u100 100) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6738 u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u126 Z3202 126),(R Z7588 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4633 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4938 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R (R Z5772 u106 106) u112 112) u124 124),Z811,Z811⟩,⟨Z1830,Z6764,Z1830,Z1830⟩,⟨Z3323,Z7705,Z3323,Z3323⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5127 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),Z6052,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u56 Z2049 56),Z6920,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3528⟩,⟨⟨(R u65 Z422 65),(R Z5334 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z6310 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),Z7147,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩,⟨⟨Z644,(R Z5532 u106 106),Z644,Z644⟩,⟨Z1638,(R Z6534 u28 28),Z1638,Z1638⟩,⟨(R u57 Z2945 57),Z7416,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4971,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R (R (R Z5858 u53 53) u117 117) u124 124),Z859,Z859⟩,⟨Z1919,Z6804,Z1919,Z1919⟩,⟨Z3357,(R Z7757 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z293,(R (R (R Z5176 u84 84) u112 112) u124 124),Z293,Z293⟩,⟨Z1105,Z6112,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6972 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3589⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5369 u53 53) u90 90) u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u76 Z1426 76),Z6360,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2642,Z7208,Z2642,Z2642⟩,Z3854⟩,⟨⟨Z683,(R (R (R Z5582 u53 53) u117 117) u124 124),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6604,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2961 121),Z7468,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5964,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),(R Z6843 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3415,Z7846,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z329 71),(R Z5228 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,Z6180,Z1193,Z1193⟩,⟨(R u107 Z2241 107),Z7034,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3635⟩,⟨⟨(R u76 Z578 76),(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1497,Z6418,Z1497,Z1497⟩,⟨Z2682,Z7270,Z2682,Z2682⟩,Z3879⟩,⟨⟨(R u7 Z716 7),(R (R Z5645 u51 51) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1713,Z6714,Z1713,Z1713⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7524 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5071 u84 84) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z6002,Z977,Z977⟩,⟨Z1973,Z6889,Z1973,Z1973⟩,Z3470⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5308 u53 53) u117 117) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z6240,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2394 126),Z7080,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨Z599,(R (R Z5466 u106 106) u112 112),Z599,Z599⟩,⟨Z1580,Z6472,Z1580,Z1580⟩,⟨(R u126 Z2815 126),Z7346,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4072⟩,⟨⟨Z754,(R Z5709 u106 106),Z754,Z754⟩,⟨(R (R Z1764 u100 100) u106 106),Z6742,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u126 Z3206 126),(R Z7592 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4677 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4946 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5784 u53 53) u106 106) u117 117) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u44 44),Z6782,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3327,Z7716,Z3327,Z3327⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5134 u53 53) u84 84) u100 100) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z6062 u28 28),Z1077,Z1077⟩,⟨(R (R Z2079 u100 100) u120 120),Z6934,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3547⟩,⟨⟨Z436,(R (R Z5342 u90 90) u106 106),Z436,Z436⟩,⟨Z1373,Z6321,Z1373,Z1373⟩,⟨Z2576,Z7158,Z2576,Z2576⟩,Z3759⟩,⟨⟨Z650,(R (R Z5544 u106 106) u112 112),Z650,Z650⟩,⟨Z1642,(R Z6550 u28 28),Z1642,Z1642⟩,⟨(R u121 Z2949 121),Z7436,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4980,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z875,Z5886,Z875,Z875⟩,⟨(R Z1923 u117 117),Z6811,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z297,(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),Z297,Z297⟩,⟨Z1114,Z6128,Z1114,Z1114⟩,⟨(R (R Z2162 u44 44) u46 46),Z6987,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3609⟩,⟨⟨(R u76 Z522 76),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,Z6376,Z1461,Z1461⟩,⟨Z2649,Z7220,Z2649,Z2649⟩,Z3861⟩,⟨⟨Z692,(R Z5606 u124 124),Z692,Z692⟩,⟨(R u1 Z1677 1),Z6632,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7481,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5037 u51 51) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z940 u23 23) u51 51),Z5976,(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨Z1955,Z6858,Z1955,Z1955⟩,Z3427⟩,⟨⟨(R u7 Z335 7),(R Z5245 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1202 56),(R Z6196 u28 28),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5423,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 Z1536 126),Z6428,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2686,Z7278,Z2686,Z2686⟩,Z3883⟩,⟨⟨(R u7 Z723 7),(R (R Z5661 u100 100) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6723,Z1724,Z1724⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7547,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4485 u100 100) u112 112)⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),Z160,Z160⟩,⟨Z986,Z6012,Z986,Z986⟩,⟨(R u71 Z2007 71),Z6893,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3489⟩,⟨⟨(R u71 Z367 71),(R Z5316 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z6256 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2423 u39 39) u43 43),(R Z7097 u28 28),(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3691⟩,⟨⟨Z615,(R (R (R Z5490 u53 53) u112 112) u117 117),Z615,Z615⟩,⟨(R Z1600 u87 87),Z6488,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u56 (R u55 Z2881 55) 56),(R Z7360 u28 28),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z774,(R (R Z5728 u53 53) u117 117),Z774,Z774⟩,⟨(R (R (R Z1790 u39 39) u43 43) u51 51),Z6748,(R (R (R Z1790 u39 39) u43 43) u51 51),(R (R (R Z1790 u39 39) u43 43) u51 51)⟩,⟨(R u126 Z3210 126),Z7607,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R (R Z4713 u53 53) u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4915 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u12 12),(R (R (R Z5743 u51 51) u53 53) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1814 u100 100),Z6753,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),Z7636,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z166 u12 12),(R (R (R Z5098 u53 53) u84 84) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1044 u23 23),Z6030,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2021 71),Z6899,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),Z6272,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7123,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z625,(R Z5511 u106 106),Z625,Z625⟩,⟨Z1606,Z6506,Z1606,Z1606⟩,⟨(R u56 Z2891 56),Z7398,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4959 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5833 u53 53) u117 117) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u39 39) u53 53),Z6788,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨Z3337,(R Z7739 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z270,(R (R (R Z5150 u84 84) u106 106) u112 112),Z270,Z270⟩,⟨Z1088,Z6076,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6944,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3566⟩,⟨⟨(R Z461 u12 12),(R (R Z5350 u90 90) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,Z6340,Z1384,Z1384⟩,⟨Z2590,Z7183,Z2590,Z2590⟩,Z3780⟩,⟨⟨Z657,(R Z5564 u124 124),Z657,Z657⟩,⟨Z1652,Z6572,Z1652,Z1652⟩,⟨(R u121 Z2954 121),(R Z7448 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4240 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4992 u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,Z5918,Z887,Z887⟩,⟨Z1930,(R Z6829 u28 28),Z1930,Z1930⟩,⟨Z3384,Z7798,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5201 u90 90) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,Z6144,Z1123,Z1123⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7004,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3615⟩,⟨⟨Z531,(R (R Z5395 u90 90) u124 124),Z531,Z531⟩,⟨(R (R Z1472 u30 30) u61 61),Z6394,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2663,(R Z7249 u28 28),Z2663,Z2663⟩,Z3868⟩,⟨⟨Z703,(R Z5625 u112 112),Z703,Z703⟩,⟨(R u65 Z1695 65),Z6656,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3018,Z7496,Z3018,Z3018⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5052 u53 53) u117 117) u124 124),Z88,Z88⟩,⟨(R (R Z966 u84 84) u87 87),Z5988,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1961,Z6876,Z1961,Z1961⟩,Z3445⟩,⟨⟨(R u7 Z340 7),(R (R Z5275 u106 106) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6208,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2336,Z7059,Z2336,Z2336⟩,Z3658⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5433 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1554,Z6444,Z1554,Z1554⟩,⟨Z2772,Z7294,Z2772,Z2772⟩,Z3931⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6734,Z1744,Z1744⟩,⟨(R u126 Z3199 126),Z7581,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4540 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4931,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z796 76),(R (R Z5766 u106 106) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1824,Z6758,Z1824,Z1824⟩,⟨Z3320,(R Z7690 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z6044,Z1054,Z1054⟩,⟨(R u56 Z2042 56),Z6912,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R Z5330 u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6300,Z1358,Z1358⟩,⟨(R u121 Z2535 121),(R Z7135 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z632,(R Z5519 u124 124),Z632,Z632⟩,⟨(R (R Z1631 u28 28) u64 64),Z6516,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2939 57),Z7409,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4966,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5848 u53 53) u112 112) u117 117) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6795,Z1899,Z1899⟩,⟨Z3352,(R Z7749 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z290,(R (R (R Z5168 u53 53) u84 84) u117 117),Z290,Z290⟩,⟨(R Z1098 u30 30),Z6094,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3574⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5361 u90 90) u100 100) u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1391,Z6352,Z1391,Z1391⟩,⟨Z2610,Z7197,Z2610,Z2610⟩,Z3830⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5573 u53 53) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1658,Z6592,Z1658,Z1658⟩,⟨(R u121 Z2958 121),Z7461,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5010 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5960,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R Z6840 u28 28),Z1937,Z1937⟩,⟨Z3390,Z7810,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5218 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z6164,Z1127,Z1127⟩,⟨(R u107 Z2226 107),Z7017,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3620⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1490,(R Z6410 u28 28),Z1490,Z1490⟩,⟨(R u56 Z2678 56),Z7260,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3876⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5634 u53 53) u112 112) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z6682,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7515,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5066 u84 84) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5996,Z973,Z973⟩,⟨Z1969,Z6886,Z1969,Z1969⟩,Z3456⟩,⟨⟨(R u7 Z344 7),(R (R Z5299 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z6226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,Z7073,Z2347,Z2347⟩,Z3666⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5441 u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u63 Z1566 63),Z6460,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2789 62),Z7300,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R Z5696 u100 100) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),Z6739,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z3203 126),(R Z7589 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4636 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4939 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5775 u53 53) u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6774,Z1831,Z1831⟩,⟨Z3324,Z7707,Z3324,Z3324⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),Z6056,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2052 u39 39),(R Z6922 u28 28),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3531⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z6312 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),Z7152,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨Z646,(R Z5535 u112 112),Z646,Z646⟩,⟨Z1639,(R Z6536 u28 28),Z1639,Z1639⟩,⟨(R u57 Z2946 57),Z7418,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4972 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R (R (R Z5864 u51 51) u53 53) u117 117) u124 124),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6807,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3359,(R Z7760 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z294,(R (R Z5178 u51 51) u84 84),Z294,Z294⟩,⟨Z1106,Z6116,Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6982 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3591⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5371 u90 90) u124 124),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6362 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2643,Z7210,Z2643,Z2643⟩,Z3858⟩,⟨⟨Z684,(R (R Z5591 u100 100) u112 112),Z684,Z684⟩,⟨(R u1 Z1672 1),Z6610,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2962 121),Z7469,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5019 u106 106) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5968,Z917,Z917⟩,⟨(R Z1950 u46 46),(R Z6846 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3422⟩,⟨⟨(R u71 Z331 71),(R (R Z5231 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1195 56),Z6184,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2295,Z7037,Z2295,Z2295⟩,Z3641⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R (R (R Z5413 u53 53) u90 90) u117 117) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1498,Z6420,Z1498,Z1498⟩,⟨(R u56 Z2683 56),Z7272,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5648 u53 53) u117 117) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,Z6716,Z1714,Z1714⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7526 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4453 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5073 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z6004,Z980,Z980⟩,⟨Z1974,Z6890,Z1974,Z1974⟩,Z3471⟩,⟨⟨(R u71 Z364 71),(R Z5313 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z6244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z7088,Z2401,Z2401⟩,Z3677⟩,⟨⟨Z602,(R (R (R Z5469 u53 53) u106 106) u117 117),Z602,Z602⟩,⟨Z1582,Z6476,Z1582,Z1582⟩,⟨(R u126 Z2816 126),(R Z7353 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4082 u106 106)⟩,⟨⟨Z758,(R (R Z5710 u106 106) u112 112),Z758,Z758⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,⟨(R u126 Z3207 126),(R Z7594 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4679 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5819 u53 53) u112 112) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1844 u44 44),(R Z6783 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3328,Z7725,Z3328,Z3328⟩⟩,⟨⟨Z247,(R (R (R Z5136 u84 84) u100 100) u124 124),Z247,Z247⟩,⟨Z1079,(R Z6064 u28 28),Z1079,Z1079⟩,⟨(R (R Z2080 u112 112) u120 120),Z6935,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3548⟩,⟨⟨Z440,(R Z5344 u90 90),Z440,Z440⟩,⟨Z1375,Z6322,Z1375,Z1375⟩,⟨Z2579,Z7165,Z2579,Z2579⟩,Z3760⟩,⟨⟨Z651,(R (R (R Z5547 u53 53) u106 106) u117 117),Z651,Z651⟩,⟨Z1643,(R Z6552 u28 28),Z1643,Z1643⟩,⟨(R u121 Z2950 121),Z7437,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4221⟩⟩,⟨⟨⟨Z35,Z4983,Z35,Z35⟩,⟨Z877,Z5890,Z877,Z877⟩,⟨Z1924,Z6812,Z1924,Z1924⟩,⟨Z3376,Z7771,Z3376,Z3376⟩⟩,⟨⟨Z298,(R (R (R Z5185 u51 51) u84 84) u124 124),Z298,Z298⟩,⟨Z1115,(R Z6130 u28 28),Z1115,Z1115⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6992 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3610⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1464,Z6380,Z1464,Z1464⟩,⟨Z2655,Z7222,Z2655,Z2655⟩,Z3862⟩,⟨⟨Z699,(R (R Z5610 u106 106) u112 112),Z699,Z699⟩,⟨(R u1 Z1678 1),Z6634,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7486,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4353 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5038 u53 53) u112 112) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z942 u23 23) u51 51),Z5978,(R (R Z942 u23 23) u51 51),(R (R Z942 u23 23) u51 51)⟩,⟨Z1956,Z6861,Z1956,Z1956⟩,Z3428⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5254 u53 53) u100 100) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u23 23),Z6200,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7051,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u76 Z583 76),(R Z5424 u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1541 126),Z6430,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7281,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3885⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z6726,Z1726,Z1726⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7555,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z989,Z6020,Z989,Z989⟩,⟨(R u71 Z2010 71),Z6894,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3498⟩,⟨⟨(R u71 Z368 71),(R (R Z5317 u90 90) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),Z6260,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2438 107),Z7100,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3692⟩,⟨⟨Z618,(R (R Z5492 u112 112) u124 124),Z618,Z618⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6496 u28 28),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u56 (R u55 Z2882 55) 56),Z7370,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,(R (R Z4108 u53 53) u117 117)⟩,⟨⟨Z778,(R Z5732 u112 112),Z778,Z778⟩,⟨(R (R (R Z1791 u39 39) u43 43) u51 51),Z6749,(R (R (R Z1791 u39 39) u43 43) u51 51),(R (R (R Z1791 u39 39) u43 43) u51 51)⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7612,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩,(R (R (R Z4715 u53 53) u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R (R (R Z5748 u53 53) u117 117) u124 124),Z787,Z787⟩,⟨Z1819,(R Z6754 u28 28),Z1819,Z1819⟩,⟨Z3317,(R Z7650 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z5108 u84 84) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1046 u23 23) u53 53),Z6032,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R Z2024 u119 119),Z6901,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3512⟩,⟨⟨(R u1 Z392 1),(R (R Z5325 u90 90) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6276,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7128 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z628,Z5513,Z628,Z628⟩,⟨Z1614,Z6508,Z1614,Z1614⟩,⟨(R u56 Z2894 56),Z7400,(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4961 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5839 u53 53) u112 112) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1895 u39 39) u53 53),Z6790,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨Z3339,(R Z7741 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z287,(R (R Z5151 u84 84) u106 106),Z287,Z287⟩,⟨Z1089,Z6080,Z1089,Z1089⟩,⟨(R u57 Z2091 57),(R Z6949 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3569⟩,⟨⟨(R Z462 u12 12),(R (R Z5355 u90 90) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,Z6342,Z1388,Z1388⟩,⟨Z2602,Z7186,Z2602,Z2602⟩,Z3782⟩,⟨⟨Z663,(R Z5566 u112 112),Z663,Z663⟩,⟨Z1654,Z6576,Z1654,Z1654⟩,⟨(R u121 Z2955 121),(R Z7451 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4995 u100 100) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5942,Z897,Z897⟩,⟨Z1931,Z6831,Z1931,Z1931⟩,⟨Z3385,Z7800,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5204 u53 53) u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1124,Z6148,Z1124,Z1124⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7009,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3616⟩,⟨⟨(R u107 Z535 107),(R (R Z5397 u90 90) u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1481,Z6404,Z1481,Z1481⟩,⟨(R Z2665 u119 119),(R Z7250 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3873⟩,⟨⟨Z704,(R (R Z5628 u53 53) u117 117),Z704,Z704⟩,⟨(R u65 Z1698 65),Z6664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7499,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z5989 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,Z6881,Z1963,Z1963⟩,Z3446⟩,⟨⟨(R u7 Z341 7),(R (R Z5288 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6212,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2342,Z7061,Z2342,Z2342⟩,Z3661⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5435,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u63 Z1557 63),Z6450,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7295,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z3947 u112 112)⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5689 u53 53) u100 100) u112 112) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z6735,Z1757,Z1757⟩,⟨(R u126 Z3200 126),Z7583,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4933 u53 53) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,(R (R (R Z5769 u51 51) u106 106) u112 112),Z798,Z798⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,⟨Z3321,(R Z7692 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u87 87),Z6048,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u56 Z2044 56),Z6915,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R Z5332 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,Z6304,Z1361,Z1361⟩,⟨(R u121 Z2541 121),Z7140,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z635,(R (R Z5525 u100 100) u112 112),Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6524,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),Z7412,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4968,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5853 u51 51) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z6796 u28 28),Z1902,Z1902⟩,⟨Z3353,(R Z7752 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z291,(R (R Z5172 u84 84) u112 112),Z291,Z291⟩,⟨(R Z1101 u30 30),Z6104,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6964,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3575⟩,⟨⟨Z493,(R Z5365 u90 90),Z493,Z493⟩,⟨Z1392,Z6356,Z1392,Z1392⟩,⟨Z2611,Z7200,Z2611,Z2611⟩,Z3833⟩,⟨⟨Z679,(R Z5575 u124 124),Z679,Z679⟩,⟨Z1659,Z6596,Z1659,Z1659⟩,⟨(R u121 Z2959 121),Z7463,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5013 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),Z5961,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1945 u46 46),(R Z6841 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3412,Z7815,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z326 71),Z5222,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,Z6172,Z1128,Z1128⟩,⟨(R u107 Z2232 107),Z7020,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3632⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z5404 u53 53) u90 90) u117 117),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1495,(R Z6412 u28 28),Z1495,Z1495⟩,⟨(R u56 Z2679 56),Z7265,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3877⟩,⟨⟨(R u7 Z713 7),(R (R Z5636 u112 112) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z6702,Z1706,Z1706⟩,⟨(R u121 Z3059 121),Z7517,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5068 u51 51) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z5998,Z974,Z974⟩,⟨Z1971,Z6887,Z1971,Z1971⟩,Z3458⟩,⟨⟨(R u71 Z361 71),(R Z5301 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z6228,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),Z7075,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3668⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R (R Z5450 u53 53) u100 100) u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u63 Z1569 63),Z6464,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2790 62),(R Z7322 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4064⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5698 u51 51) u53 53) u100 100) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6740,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u126 Z3204 126),(R Z7590 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4654 u51 51) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4944 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R (R (R Z5779 u51 51) u53 53) u106 106) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z6779,Z1834,Z1834⟩,⟨Z3325,Z7712,Z3325,Z3325⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5132 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z6058,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6923,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),(R (R Z5338 u90 90) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z6316,Z1369,Z1369⟩,⟨Z2560,Z7153,Z2560,Z2560⟩,Z3756⟩,⟨⟨Z647,(R (R Z5538 u53 53) u117 117),Z647,Z647⟩,⟨Z1640,(R Z6544 u28 28),Z1640,Z1640⟩,⟨(R u57 Z2947 57),Z7427,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4975 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z5878,Z866,Z866⟩,⟨(R Z1921 u117 117),(R Z6808 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3372,(R Z7761 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z295,(R (R (R Z5179 u53 53) u84 84) u117 117),Z295,Z295⟩,⟨Z1108,Z6120,Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),Z6984,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3593⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5374 u90 90) u106 106),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1447,(R Z6364 u28 28),Z1447,Z1447⟩,⟨Z2647,Z7213,Z2647,Z2647⟩,Z3859⟩,⟨⟨Z686,(R Z5598 u106 106),Z686,Z686⟩,⟨(R u1 Z1674 1),Z6620,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2963 121),Z7472,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5032 u53 53) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z919,Z5972,Z919,Z919⟩,⟨Z1951,Z6851,Z1951,Z1951⟩,Z3424⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5241,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u56 Z1197 56),Z6188,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2310,Z7042,Z2310,Z2310⟩,Z3642⟩,⟨⟨(R u76 Z580 76),Z5418,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1530 126),Z6422,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u56 Z2684 56),Z7273,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R (R Z5653 u100 100) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1717,Z6720,Z1717,Z1717⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7529 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5075 u84 84) u90 90),Z141,Z141⟩,⟨Z982,Z6008,Z982,Z982⟩,⟨Z1975,(R Z6891 u28 28),Z1975,Z1975⟩,Z3472⟩,⟨⟨(R u71 Z365 71),(R Z5314 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z6248,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2404 63),Z7090,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3689⟩,⟨⟨Z606,(R Z5483 u51 51),Z606,Z606⟩,⟨Z1585,Z6484,Z1585,Z1585⟩,⟨(R u126 Z2818 126),(R Z7355 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4089⟩,⟨⟨Z761,(R (R (R Z5713 u53 53) u106 106) u117 117),Z761,Z761⟩,⟨(R (R Z1787 u39 39) u43 43),Z6745,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u126 Z3208 126),(R Z7595 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4680 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4950 u90 90) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R (R Z5821 u112 112) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z6785,Z1871,Z1871⟩,⟨Z3331,(R Z7733 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z267,(R (R Z5138 u84 84) u106 106),Z267,Z267⟩,⟨Z1080,Z6068,Z1080,Z1080⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6937,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3550⟩,⟨⟨Z450,(R (R Z5345 u90 90) u112 112),Z450,Z450⟩,⟨Z1376,Z6324,Z1376,Z1376⟩,⟨Z2581,Z7170,Z2581,Z2581⟩,Z3762⟩,⟨⟨Z652,(R (R Z5549 u106 106) u124 124),Z652,Z652⟩,⟨Z1646,(R Z6560 u28 28),Z1646,Z1646⟩,⟨(R u121 Z2951 121),Z7439,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4984 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z878,Z5894,Z878,Z878⟩,⟨Z1925,Z6813,Z1925,Z1925⟩,⟨Z3378,Z7776,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5188 u53 53) u84 84) u117 117) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z6132 u28 28),Z1118,Z1118⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6994 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3611⟩,⟨⟨(R u76 Z525 76),(R (R Z5390 u90 90) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6382,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2659,Z7240,Z2659,Z2659⟩,Z3863⟩,⟨⟨Z700,(R (R Z5612 u51 51) u106 106),Z700,Z700⟩,⟨(R u65 Z1689 65),Z6636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7490,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4354 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5040 u112 112) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z943 u23 23) u51 51),Z5980,(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1957,Z6864,Z1957,Z1957⟩,Z3430⟩,⟨⟨(R u7 Z337 7),(R (R Z5264 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z6202,Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z7055,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R u76 Z584 76),(R Z5426 u51 51),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1542 126),Z6432,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7284,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3886⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z6731,Z1729,Z1729⟩,⟨(R u126 Z3195 126),Z7559,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5088 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z992 u28 28),Z6022,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2012 71),Z6895,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3500⟩,⟨⟨(R u71 Z369 71),(R Z5319 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,Z6264,Z1296,Z1296⟩,⟨(R u107 Z2440 107),Z7102,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3696⟩,⟨⟨Z620,(R (R Z5495 u53 53) u117 117),Z620,Z620⟩,⟨(R (R Z1603 u87 87) u127 127),Z6500,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z7372,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,(R Z4113 u124 124)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5734 u53 53) u112 112) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1803,Z6750,Z1803,Z1803⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7613,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩,(R (R (R Z4716 u53 53) u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4921 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R (R Z5761 u106 106) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1821,Z6756,Z1821,Z1821⟩,⟨Z3318,Z7667,Z3318,Z3318⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5111 u53 53) u84 84) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1047 u23 23) u53 53),Z6036,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z2030,Z6906,Z2030,Z2030⟩,Z3517⟩,⟨⟨(R u1 Z398 1),(R Z5327 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z6284,Z1341,Z1341⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7130 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3715⟩,⟨⟨Z629,(R Z5514 u112 112),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6512,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2897 56),Z7404,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4962 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z5841 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1897 u39 39) u53 53),Z6791,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨Z3341,(R Z7743 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z288,(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),Z288,Z288⟩,⟨Z1092,Z6084,Z1092,Z1092⟩,⟨(R u57 Z2093 57),Z6954,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3570⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1389,Z6344,Z1389,Z1389⟩,⟨Z2607,Z7191,Z2607,Z2607⟩,Z3823⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5568 u53 53) u112 112) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1655,Z6580,Z1655,Z1655⟩,⟨(R u121 Z2956 121),Z7454,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5956,Z909,Z909⟩,⟨Z1934,Z6834,Z1934,Z1934⟩,⟨Z3386,Z7801,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5206 u90 90) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1125,Z6160,Z1125,Z1125⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7011,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3618⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5398 u51 51) u90 90) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1485,Z6406,Z1485,Z1485⟩,⟨Z2666,(R Z7252 u28 28),Z2666,Z2666⟩,Z3874⟩,⟨⟨Z705,(R Z5630 u124 124),Z705,Z705⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3022 57),(R Z7502 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5990 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1965,Z6884,Z1965,Z1965⟩,Z3452⟩,⟨⟨(R u7 Z342 7),(R Z5292 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6216,Z1235,Z1235⟩,⟨Z2344,Z7063,Z2344,Z2344⟩,Z3663⟩,⟨⟨(R u76 Z589 76),(R Z5436 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 Z1560 63),Z6452,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7297 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6737,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u126 Z3201 126),Z7586,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R (R Z4576 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4937 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u112 112),(R (R (R (R Z5770 u53 53) u106 106) u112 112) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1828,Z6762,Z1828,Z1828⟩,⟨Z3322,(R Z7695 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5125 u84 84) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z6050,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u56 Z2047 56),Z6919,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R Z5333 u90 90) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6308,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),Z7145,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z638,(R (R (R Z5528 u53 53) u100 100) u117 117),Z638,Z638⟩,⟨Z1637,Z6526,Z1637,Z1637⟩,⟨(R u57 Z2941 57),(R Z7413 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4969 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z5855 u51 51) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6801,Z1908,Z1908⟩,⟨Z3355,(R Z7754 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z292,(R (R (R (R Z5174 u53 53) u84 84) u112 112) u117 117),Z292,Z292⟩,⟨Z1103,Z6108,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3579⟩,⟨⟨(R Z514 u12 12),(R (R Z5366 u90 90) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z6358,Z1393,Z1393⟩,⟨Z2612,(R Z7205 u28 28),Z2612,Z2612⟩,Z3835⟩,⟨⟨Z680,(R (R (R Z5577 u51 51) u53 53) u117 117),Z680,Z680⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2960 121),Z7466,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5014 u106 106) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5962,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1948 u46 46),(R Z6842 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3413,Z7825,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z327 71),Z5227,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z6176,Z1182,Z1182⟩,⟨(R u107 Z2233 107),Z7029,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3633⟩,⟨⟨(R u76 Z577 76),(R (R Z5406 u90 90) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1496,Z6416,Z1496,Z1496⟩,⟨Z2681,Z7267,Z2681,Z2681⟩,Z3878⟩,⟨⟨(R u7 Z714 7),(R (R Z5639 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7520,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5069 u53 53) u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z6000,Z976,Z976⟩,⟨Z1972,Z6888,Z1972,Z1972⟩,Z3469⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5303 u51 51) u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z6236,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),Z7077,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3672⟩,⟨⟨(R u76 Z593 76),(R (R Z5460 u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1574 u23 23),Z6468,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u62 Z2792 62),Z7325,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4068⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5703 u53 53) u100 100) u117 117) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u106 106),Z6741,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z3205 126),(R Z7591 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4666 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4945 u90 90) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),(R (R (R Z5781 u51 51) u106 106) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1837,Z6780,Z1837,Z1837⟩,⟨Z3326,Z7713,Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5133 u51 51) u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z6060,Z1076,Z1076⟩,⟨(R (R Z2078 u100 100) u112 112),Z6925,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3545⟩,⟨⟨(R u65 Z431 65),(R Z5341 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z6320,Z1372,Z1372⟩,⟨Z2572,Z7156,Z2572,Z2572⟩,Z3757⟩,⟨⟨Z649,(R Z5540 u124 124),Z649,Z649⟩,⟨Z1641,(R Z6548 u28 28),Z1641,Z1641⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7434 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4977 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z5882,Z868,Z868⟩,⟨(R Z1922 u117 117),Z6810,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3373,(R Z7766 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z296,(R (R Z5181 u84 84) u124 124),Z296,Z296⟩,⟨Z1110,Z6124,Z1110,Z1110⟩,⟨(R Z2161 u46 46),Z6985,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3596⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1458,Z6368,Z1458,Z1458⟩,⟨Z2648,(R Z7217 u28 28),Z2648,Z2648⟩,Z3860⟩,⟨⟨Z689,(R (R Z5604 u53 53) u117 117),Z689,Z689⟩,⟨(R u1 Z1675 1),Z6622,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2964 121),Z7474,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5036 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u23 23),Z5974,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,Z3425⟩,⟨⟨Z334,(R (R Z5243 u53 53) u117 117),Z334,Z334⟩,⟨(R u56 Z1200 56),Z6192,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2313,Z7046,Z2313,Z2313⟩,Z3644⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5421 u106 106),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1535 126),Z6424,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u56 Z2685 56),Z7276,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3882⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5659 u53 53) u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R Z6721 u28 28),Z1723,Z1723⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7532,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨Z157,(R (R (R Z5081 u84 84) u90 90) u112 112),Z157,Z157⟩,⟨Z983,Z6010,Z983,Z983⟩,⟨Z1976,Z6892,Z1976,Z1976⟩,Z3475⟩,⟨⟨(R u71 Z366 71),(R (R Z5315 u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z6252,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2417 63),Z7093,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3690⟩,⟨⟨Z609,(R (R Z5484 u53 53) u117 117),Z609,Z609⟩,⟨Z1591,Z6486,Z1591,Z1591⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7357 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4094 u112 112)⟩,⟨⟨Z768,(R (R Z5715 u106 106) u124 124),Z768,Z768⟩,⟨(R (R Z1788 u39 39) u51 51),Z6746,(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨(R u126 Z3209 126),Z7605,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R (R Z4695 u51 51) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4953,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z5824 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z6786,Z1876,Z1876⟩,⟨Z3333,(R Z7734 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z268,(R Z5142 u84 84),Z268,Z268⟩,⟨Z1082,Z6072,Z1082,Z1082⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6939,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3563⟩,⟨⟨Z459,(R Z5346 u90 90),Z459,Z459⟩,⟨Z1378,Z6328,Z1378,Z1378⟩,⟨Z2582,Z7173,Z2582,Z2582⟩,Z3763⟩,⟨⟨Z653,(R Z5561 u51 51),Z653,Z653⟩,⟨Z1649,(R Z6562 u28 28),Z1649,Z1649⟩,⟨(R u121 Z2952 121),(R Z7444 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4987 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,Z5898,Z879,Z879⟩,⟨Z1927,Z6816,Z1927,Z1927⟩,⟨Z3380,Z7777,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z308 7),(R Z5193 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1119,Z6136,Z1119,Z1119⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3613⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5392 u51 51) u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6384,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2660 u119 119),Z7241,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3864⟩,⟨⟨Z701,(R (R (R Z5613 u53 53) u106 106) u117 117),Z701,Z701⟩,⟨(R u65 Z1692 65),Z6644,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5043 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5984,Z958,Z958⟩,⟨Z1959,Z6867,Z1959,Z1959⟩,Z3441⟩,⟨⟨(R u7 Z338 7),(R (R Z5270 u106 106) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6204,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2328,Z7056,Z2328,Z2328⟩,Z3651⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5427 u53 53) u117 117),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 Z1546 126),Z6440,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z7285,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,Z6732,Z1735,Z1735⟩,⟨(R u126 Z3197 126),(R Z7568 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5090 u84 84) u100 100),Z164,Z164⟩,⟨(R Z996 u28 28),Z6024,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2016 71),Z6896,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501⟩,⟨⟨(R u71 Z370 71),(R (R Z5320 u90 90) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6266,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7120,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3707⟩,⟨⟨Z621,(R (R (R Z5499 u51 51) u53 53) u117 117),Z621,Z621⟩,⟨(R (R Z1604 u87 87) u127 127),Z6502,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u56 (R u55 Z2885 55) 56),Z7377,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,(R Z4114 u124 124)⟩,⟨⟨(R Z780 u12 12),(R (R Z5736 u112 112) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u107 Z1805 107),Z6751,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7616,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩,(R Z4904 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31319 ok31319)
