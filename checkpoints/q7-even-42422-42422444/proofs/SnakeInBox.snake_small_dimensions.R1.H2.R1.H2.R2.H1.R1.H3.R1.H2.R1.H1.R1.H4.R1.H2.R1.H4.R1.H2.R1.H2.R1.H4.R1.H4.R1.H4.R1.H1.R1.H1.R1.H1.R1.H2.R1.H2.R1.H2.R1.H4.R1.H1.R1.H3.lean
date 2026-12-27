import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s41274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560226107782356140102) (lf 90117)) (node (lf 123708011454609) (lf 102266124582952) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1117021365884354662) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 7231844334202947633172) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 79790579942186610048679940) (lf 9328721960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 105564659580992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058123378647646346) (lf 1103509466953613406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 7305658333195195957270) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 128655075401782) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 136353133035572) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 6494001586253917896712) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681))) (node (node (lf 10671579283) (lf 1117015861950873696) (lf 10671579283) (lf 10671579283)) (node (lf 12953559227) (lf 954875284074168384) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 7231799293808627335180) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 936849888703545382) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1008906378532012072) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1103509461450686476) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274569) (lf 8560036929110215540756) (lf 7047274569) (lf 7047274569))) (node (node (lf 1400971) (lf 102266124582923) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 119860459044954) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 6124985639985762959368) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 7305766419586253045782) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1204243) (lf 125357210992651) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 1026922981836144694) (lf 169328347742228) (lf 169328347742228)) (node (lf 1827015) (lf 8560081958509419560968) (lf 1827015) (lf 1827015)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925))) (node (node (lf 12684845197) (lf 13690535960) (lf 12684845197) (lf 12684845197)) (node (lf 106115691405471) (lf 119860458373192) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556703776) (lf 7305631306099873546252) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408193) (lf 1044936280029069354) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 11543863320) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 1103478676735262756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 8191237155624174780436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 15704883339) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 136354744074360) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 828744803935240200) (lf 13893198023) (lf 13893198023)) (node (lf 17248936127) (lf 6272613645666841002010) (lf 17248936127) (lf 17248936127))) (node (node (lf 7748434236364146507923) (lf 15704612936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 8486457137089800208438) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 7453376393276635529224) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 7674755349754201849888) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 15301247000) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 126459138850888) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 882806691430170636) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 891817192172601406) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 15301926936) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 15704883252) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1103492971191943216) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7674539171474529533974) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 136347495333899) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 981890277923356724) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 6125039683181291503624) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 8560081968405024210970) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 128657088217099) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 954875283671515194) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 6272559594774731063308) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 999900283352629284) (lf 3424553) (lf 3424553))) (node (node (lf 14966579355) (lf 119860458373144) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 15705342156) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474179749) (lf 7231799298206673846292) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 1071971072872398928) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 8560226109981379395658) (lf 548871)) (node (lf 2885984291) (lf 119858310889512) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1103469878763061256) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 8560009907512451268628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 79174032212100) (lf 123154362794024) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 125357211877440) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 5682227753418909384712) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 828759098526138390) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 112162668757003) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 1035947767908483124) (lf 3959840803) (lf 3959840803)) (node (lf 1531270608053633044) (lf 7305658325498614562824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 15705342091) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 1117004870659801152) (lf 1581245) (lf 1581245)) (node (lf 15101321423) (lf 8191029985643268849676) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 7305766428382346068006) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 954868679756480552) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 1103489670777962516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273269289) (lf 7453277320681902964756) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1206973497100812292) (lf 13691617415) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 981901278542774356) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (node (lf 17249018089) (lf 7453367393773962166294) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812127763) (lf 13691314248) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8043645207327418089526) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 909828288926007304) (lf 14967005335) (lf 14967005335)) (node (lf 3227927) (lf 999900283084193824) (lf 3227927) (lf 3227927))) (node (node (lf 14832378005) (lf 100067101294616) (lf 14832378005) (lf 14832378005)) (node (lf 12953575583) (lf 15705145416) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 7305649320498383061004) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 936849889374634032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 102263641554968) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 136354743648296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 1103512761596231716) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 8191246162823429537812) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385035) (lf 100064886702132) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 112162400288820) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 7674521149379438624776) (lf 16040714439) (lf 16040714439)) (node (lf 17181819070) (lf 828753601236353050) (lf 17181819070) (lf 17181819070))) (node (node (lf 46732801122309) (lf 116561923891284) (lf 46732801122309) (lf 46732801122309)) (node (lf 855785096552530070) (lf 1053962171786674230) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510733373595) (lf 8781541966586139164680) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277089) (lf 828753601907441700) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 128655074705432) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 1008922878454530132) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 1071957875780075532) (lf 15772459235) (lf 15772459235)) (node (lf 3195211) (lf 909834889216999492) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 136348502523928) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 954863188104085558) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500754599946) (lf 134703329247300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449944145) (lf 6493974572352735019030) (lf 7449944145) (lf 7449944145))) (node (node (lf 1433735) (lf 112162400288779) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 13690798132) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734800) (lf 7231844327605877866504) (lf 123159329734800) (lf 123159329734800)) (node (lf 3285391) (lf 936849887898239002) (lf 3285391) (lf 3285391))) (node (node (lf 819742003734659206) (lf 1035947770123173978) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 128656552181818) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843421) (lf 7231790286609372577804) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 7674737337554715590692) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104918) (lf 15705145368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545760) (lf 1026940576035717204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099004218327990436) (lf 8559964871516177481748) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162463) (lf 7674737351848366751806) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 15704883240) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 134702523547656) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 7305649324896429572116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9664798854) (lf 15704612904) (lf 9664798854) (lf 9664798854)) (node (lf 129205167022243) (lf 116559775957064) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301381) (lf 6493884492663606050824) (lf 121510062301381) (lf 121510062301381)) (node (lf 134155586912434) (lf 8191147084731138834454) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14026940557) (lf 981886979388424203) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 126459138850868) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 828755799051681800) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 128658296627302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 9150539929242110165056) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 6272586616372495335436) (lf 14967070879) (lf 14967070879)) (node (lf 3522875) (lf 8191237165519779430438) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 100064618266635) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 15301410856) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276964839556) (lf 1103512760522489876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500509225) (lf 891813891221798932) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13758505101) (lf 116559776407636) (lf 13758505101) (lf 13758505101)) (node (lf 792728653582860428) (lf 1117009267364134996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 7453376400973216923670) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 119855827861576) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 125356539969590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843413) (lf 1071957875511640072) (lf 1843413) (lf 1843413)) (node (lf 3408153) (lf 8560145022098342395936) (lf 3408153) (lf 3408153))) (node (node (lf 14832279693) (lf 13691617304) (lf 14832279693) (lf 14832279693)) (node (lf 12819325103) (lf 1035944469373550664) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 828753600296828940) (lf 15101305041) (lf 15101305041)) (node (lf 3293509) (lf 8560145030894435418160) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 9060286488) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427555) (lf 105564659515444) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453641) (lf 1103490771497566246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 8560199058696801173524) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 128655074705460) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 828747002958528520) (lf 6510223439) (lf 6510223439)) (node (lf 2105593) (lf 828755800259641370) (lf 2105593) (lf 2105593))) (node (node (lf 116558232961156) (lf 15302492171) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 9150620988537844842550) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 8560226073697495678984) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 7453250307880231714852) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 128655343173656) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 1008926176989413466) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 8560181039900245147660) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 909835988728627270) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 9328558120) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 102266124697658) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206375243971) (lf 1103490773510832196) (lf 129206375243971) (lf 129206375243971)) (node (lf 860209) (lf 7674566193072293806102) (lf 860209) (lf 860209))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 15704064052) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 8191075019440519381000) (lf 1745107) (lf 1745107)) (node (lf 3449251) (lf 7674728324857902694426) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 128657490919435) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 1026943872825819194) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7010555472807673069606) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884619280) (lf 128657490919448) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 1026943874973302874) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 7674539170375017906196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 8560181070686570725444) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 15301247016) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1103509461182251016) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166769830) (lf 828753600833699860) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 352267) (lf 11543863348) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 126455380754504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990906280989769924) (lf 7674476113383164837896) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1116994970222805003) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1117019159478976564) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 7010555456314998652936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 7231916398394055458848) (lf 3260687) (lf 3260687))) (node (node (lf 14832378011) (lf 136355146457208) (lf 14832378011) (lf 14832378011)) (node (lf 11732417495893667069982) (lf 1053962172457762880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 7674539165976971395084) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 8560181054193896308774) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 872488965) (lf 872488965)) (node (lf 25841275035683) (lf 123158993305640) (lf 25841275035683) (lf 25841275035683)) (node (lf 12027628456416746422278) (lf 1103509462121775126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638249700) (lf 7305766418486741418004) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552835717) (lf 123156845821963) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 128657491591258) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 5903633718300100444168) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 7674755344256643710998) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 15301926984) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1008918478931623990) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644833492) (lf 7453367386077380771848) (lf 16644833492) (lf 16644833492)) (node (lf 3195163) (lf 8560172043696106668064) (lf 3195163) (lf 3195163))) (node (node (lf 990895282853200012) (lf 15302230040) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7084410014100092207262) (lf 128657490919496) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101206689) (lf 828755799320117260) (lf 15101206689) (lf 15101206689)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 116557292929048) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 119858310889524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 134702523875376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943847) (lf 8560289130689348747284) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187975) (lf 126452897726516) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 128655343173684) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 7674539163777948139528) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018049) (lf 7674611231267590848538) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 981901273039798283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513974) (lf 112162668871738) (lf 16644513974) (lf 16644513974)) (node (lf 990912328639266970) (lf 5682263784414951669772) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 13690798104) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 1117012568046501978) (lf 106115557171377) (lf 106115557171377)) (node (lf 8634112179769926238370) (lf 5903633724897170210836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 936859785516154954) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541666230281) (lf 105562176487464) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940892388331913224) (lf 1008908582655885370) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 129207314768067) (lf 1103509465343000646) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 7674584207470803320854) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1035927976698888203) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 123158993305652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 6493992579054663139336) (lf 1794259) (lf 1794259)) (node (lf 3383707) (lf 8560181047596826542106) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 125359358738443) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 954868679756546112) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913153249393756454942) (lf 5903633720499123699724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 855785095410728998) (lf 3391797) (lf 3391797))) (node (node (lf 15100813471) (lf 1117019159478976536) (lf 15100813471) (lf 15100813471)) (node (lf 6644359235) (lf 1117018066544164954) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 6125039689778361270292) (lf 65427854647335) (lf 65427854647335)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8781587036667273412678) (lf 155653)) (node (lf 1008911880453079184) (lf 11543314472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 7305631310497920057364) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 79791760533807327459983364) (lf 13691314216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 954868685662224448) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 1103512766159634536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 7674593214670058078230) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 1116992771199516683) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 125358553333812) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 12550660251) (lf 126459138850827) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 981896881838440512) (lf 12685107373) (lf 12685107373)) (node (lf 15101321435) (lf 7305586270103599759372) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 29139809902597) (lf 128655074705448) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907840311429) (lf 1103473178103300116) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274537) (lf 7453250299084138692628) (lf 7047274537) (lf 7047274537))) (node (node (lf 1663115) (lf 102266125246522) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 15302492332) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 6493920521460625080328) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 7674701301061115166742) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1053944579600367670) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 855785093397463048) (lf 1826967) (lf 1826967)) (node (lf 3293461) (lf 882806692772347936) (lf 3293461) (lf 3293461))) (node (node (lf 14832328845) (lf 15301148696) (lf 14832328845) (lf 14832328845)) (node (lf 12953575611) (lf 123158993305672) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 7453205258689818394636) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 8560226092389193351210) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 9060122648) (lf 2483134469) (lf 2483134469)) (node (lf 56628003266595) (lf 125358956036136) (lf 56628003266595) (lf 56628003266595)) (node (lf 15503777987) (lf 1103490771363348516) (lf 15503777987) (lf 15503777987)) (node (lf 131407411962027) (lf 8560172037099036901396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385041) (lf 136350985551883) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1117019162968784998) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 17248805055) (lf 7453205266386399789082) (lf 17248805055) (lf 17248805055))) (node (node (lf 1220629) (lf 136348502523976) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1053958873251741750) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 7674737322161552801800) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178785) (lf 8560226086891635212320) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 15703900184) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 15705342024) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 891813890684928012) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 936853188446388286) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 15301017611) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 136350985551924) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 1103496269726875696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 8191048005539336503318) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 837769590141796363) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 125357210992692) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 6493974564656153624584) (lf 114912791199888) (lf 114912791199888)) (node (lf 3219847) (lf 882806692369694746) (lf 3219847) (lf 3219847))) (node (node (lf 100615985488019) (lf 1117009264881107028) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814629418) (lf 981896881435787322) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810651) (lf 6493920523659648335884) (lf 1810651) (lf 1810651)) (node (lf 3457321) (lf 1044936279626416164) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 123158993305624) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 136354744336504) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867797004484) (lf 7305586274501646270484) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440987) (lf 1071984267011932264) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 8560289163674697580624) (lf 155659)) (node (lf 2886000675) (lf 123156845821992) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 6125057704176870785044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79174032212100) (lf 15301959720) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167038635) (lf 1035933478955040832) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849541) (lf 5903588682303826657288) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 7231916392896497319958) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 112162669420602) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 128657490919476) (lf 3959840787) (lf 3959840787)) (node (lf 186922681532436) (lf 7674593206973476683784) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 136354743648267) (lf 14698373275) (lf 14698373275)) (node (lf 1548461) (lf 1026937276158607424) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 8559964867118130970636) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 8560145025396877279270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 9059893259) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 981890277923356712) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026932878448541828) (lf 1103490770289606676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032777) (lf 7674638249566820237332) (lf 8121032777) (lf 8121032777))) (node (node (lf 1206973497100812292) (lf 13691617291) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511117) (lf 1008922876307046484) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 7305577260705321746440) (lf 7449747535) (lf 7449747535)) (node (lf 17249018041) (lf 7674728322658879438870) (lf 17249018041) (lf 17249018041))) (node (node (lf 3422740499) (lf 13691347016) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161703) (lf 1053947878135300150) (lf 65425170161703) (lf 65425170161703)) (node (lf 14161600663) (lf 936849886690279432) (lf 14161600663) (lf 14161600663)) (node (lf 3277079) (lf 1044936279357980704) (lf 3277079) (lf 3277079))) (node (node (lf 12684894349) (lf 102266124582936) (lf 12684894349) (lf 12684894349)) (node (lf 105015911309487) (lf 136353133035592) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321377) (lf 7674584201973245181964) (lf 15101321377) (lf 15101321377)) (node (lf 3178821) (lf 999900284157935664) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 102258473893899) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1103475378334548006) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 8560181044298291658772) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647179) (lf 105557411659787) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 981884780365135924) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 17181687998) (lf 7453232287984164061210) (lf 17181687998) (lf 17181687998))) (node (node (lf 10182981044251920580612) (lf 119860458373131) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 828762948696850582) (lf 1035953270835429430) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066955) (lf 7674755336560062316552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326241) (lf 7305658340891777351716) (lf 3326241) (lf 3326241))) (node (node (lf 4228112411) (lf 112162668757016) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 125358554316884) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 8560145011103226118156) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 936856486981271620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 136347495104523) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 981884785868357686) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 134703463465030) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449944113) (lf 828750302432985110) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695879) (lf 954863182198259723) (lf 1695879) (lf 1695879)) (node (lf 4362477609) (lf 119852807815220) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 7305631303900850290696) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 1044936278955327514) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1035947767908483083) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 1117004870257147962) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 7305577262904345001996) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 8560226089090658467876) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 136353133035544) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 1026943874570649684) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867796758692) (lf 6272586620770541846548) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211615) (lf 8560181067388035842110) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 105557411659816) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 1103489669972656136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166999238) (lf 7674584206371291693076) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1138699) (lf 136348502523944) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 119858310889544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 828739306377019400) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 855785094336987158) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 125356808290315) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 15705342004) (lf 12550824099) (lf 12550824099)) (node (lf 14832804037) (lf 7305676339897124077576) (lf 14832804037) (lf 14832804037)) (node (lf 3162383) (lf 8560036935707285307424) (lf 3162383) (lf 3162383))) (node (node (lf 10805797013) (lf 1117019159478976523) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148527) (lf 8265123235300205346880) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (node (lf 3162431) (lf 7453376409769309945894) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597603) (lf 9060286475) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 126450682888232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 909828289731313684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 119858310889483) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 1008926174841929818) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 8559955857719852957704) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 7674737329858134196246) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 119856096297032) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 1035927976699035702) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040021) (lf 7305766411889671651336) (lf 2040021) (lf 2040021)) (node (lf 3490073) (lf 7305793446681575456800) (lf 3490073) (lf 3490073))) (node (node (lf 846764701211852940) (lf 116559775957016) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325087) (lf 1008926169741606984) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 7305658327697637818380) (lf 15101304993) (lf 15101304993)) (node (lf 3342661) (lf 7305793455477668479024) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 13691314200) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 11543314484) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 1103496269055787046) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8191291198819703324692) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 119852807651339) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 102259413696564) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 7231817306008113594376) (lf 6510223433) (lf 6510223433)) (node (lf 2105569) (lf 7231889373497756303386) (lf 2105569) (lf 2105569))) (node (node (lf 1237015) (lf 126457528238091) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 1117021362663129142) (lf 12886417590) (lf 12886417590)) (node (lf 999920078253867210) (lf 8560289124092278980616) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309861) (lf 828759099465662500) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 981890277923356696) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 125358956970074) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 8560226075896518934540) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 936857586492899398) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 100064618266664) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 112162669690938) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314784459) (lf 1103496271069052996) (lf 129207314784459) (lf 129207314784459)) (node (lf 663601) (lf 8191075027137100775446) (lf 663601) (lf 663601))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 136347495497780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 8560009900915381501960) (lf 14698586323) (lf 14698586323)) (node (lf 3482023) (lf 8560172040397571784730) (lf 3482023) (lf 3482023))) (node (node (lf 10330320810210796666888) (lf 128657491320922) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 105015911211163) (lf 1117018064396681274) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 8559955859918876213260) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 7305703377987562766374) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225552) (lf 128657893621784) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 8486511200076538052698) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 8191048004439824875540) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 7674755369545411149892) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 126450682724392) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1103512759717183496) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 7305658332095684329492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 614411) (lf 100067101294603) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 15704883272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936861435992506508) (lf 8559919828922833928200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 999900282413105174) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 105562176553024) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856932) (lf 136355146301492) (lf 169328347856932) (lf 169328347856932)) (node (lf 1827027) (lf 7231916385199915925512) (lf 1827027) (lf 1827027)) (node (lf 3293455) (lf 7305703374689027883040) (lf 3293455) (lf 3293455))) (node (node (lf 10403094669) (lf 11543052312) (lf 10403094669) (lf 10403094669)) (node (lf 11732412989545260630046) (lf 128658162843712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 8559982881516640485388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 8560226090190170095654) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 9060024344) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 15302492200) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 1103490771094913056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 8560145015501272629268) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13758734477) (lf 15302230027) (lf 13758734477) (lf 13758734477)) (node (lf 3288719403) (lf 1117012565899018330) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 6051207670890045292552) (lf 14027448519) (lf 14027448519)) (node (lf 1810621) (lf 8191291199919214952470) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 15301410827) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 125358017265718) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7453376406470775062560) (lf 3244315) (lf 3244315))) (node (node (lf 990895282450497676) (lf 15704883224) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1581121) (lf 1117012562409111624) (lf 1581121) (lf 1581121)) (node (lf 17248821409) (lf 7453250294686092181516) (lf 17248821409) (lf 17248821409)) (node (lf 3260743) (lf 8191246178216592326704) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 119855827861528) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 123156845822004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 1103486374122078256) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994831) (lf 6272586621870053474326) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302673) (lf 126450682724363) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 105557948629044) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 8191047997842755108872) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 8191120065332397817882) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256524826167014998022) (lf 125358553333771) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261814) (lf 981886979388538938) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 5903624713299868942348) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 882806693040783396) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 119852807815192) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 125359359623264) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425541) (lf 6124994653782087483412) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424597) (lf 1044946176573243466) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 105557411561483) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 125356809224250) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1103509465611436106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 8191093041535610290198) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1035927979182309430) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 15302492212) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728707) (lf 828752500516749320) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 7674755346455666966554) (lf 3178761) (lf 3178761))) (node (node (lf 10404224882845061103626) (lf 125359359090784) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844155546) (lf 981890277923422272) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1576312652513787934) (lf 6124994649384040972300) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3424565) (lf 882806693175001126) (lf 3424565) (lf 3424565))) (node (node (lf 12953329809) (lf 136355146301464) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 1053968771272458330) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 6493974571253223391252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 8560289157077627813956) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 8560289158177139441734) (lf 286725)) (node (lf 1335331) (lf 13691617320) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1103463281693196296) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 7674566191972782178324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 79791760605864921497911300) (lf 116557292929064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 981890283426496576) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 5460866824533992112136) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 8191102048734865047574) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 128657088217140) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647172) (lf 7010510420318724866056) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326217) (lf 7305649331493499338784) (lf 3326217) (lf 3326217))) (node (node (lf 14698143899) (lf 126459139154022) (lf 14698143899) (lf 14698143899)) (node (lf 1548475) (lf 1008918479602712640) (lf 1548475) (lf 1548475)) (node (lf 123710025195679) (lf 7453160222693544607756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 1044936279760633894) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1315073083908046852) (lf 112162668757032) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 125908377182341) (lf 1103478675661520916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 828759098391920660) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 105564659515403) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 15705145516) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 828743704423596040) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 8191210135125922136086) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 128655745875979) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 864791188845625398) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 882806691161735176) (lf 1630359) (lf 1630359)) (node (lf 3162391) (lf 891813892027105312) (lf 3162391) (lf 3162391))) (node (node (lf 10805747853) (lf 15703801880) (lf 10805747853) (lf 10805747853)) (node (lf 12953575607) (lf 15302492232) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212113) (lf 7674566187574735667212) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 882806693846089776) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 100064618266648) (lf 4630618117) (lf 4630618117)) (node (lf 56628540137507) (lf 125359358738472) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503843527) (lf 1103496268921569316) (lf 15503843527) (lf 15503843527)) (node (lf 131407411765419) (lf 7453376399873705295892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 136350985707640) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 136355146727544) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 16040845503) (lf 7453223280784909303834) (lf 16040845503) (lf 16040845503))) (node (node (lf 46732801122323) (lf 136348770959432) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 1026940574022451254) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 8191246156226359771144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 8560289137286418513952) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 112162400288792) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 136354743648328) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024035) (lf 936849886958714892) (lf 6913024035) (lf 6913024035)) (node (lf 3490121) (lf 1044939579503476798) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 126452897726488) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 100067101442102) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486230763019452426) (lf 1103509463866605616) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040911023) (lf 6051252714582900473878) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 837769595577647158) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 1035933474257109044) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229322190992) (lf 828750301493461000) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 891813891624452122) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1117009263874179083) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 1008918479200059450) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 828743704692031500) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 7305766427282834440228) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 15302492184) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 1117019165116268646) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004452) (lf 7674521155976508391444) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490139) (lf 7305793463174249873470) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 8781695128555888640080) (lf 286731)) (node (lf 11208532131) (lf 15302230056) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1103473177297993736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174032212100) (lf 126452897726504) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361715875) (lf 128655746760768) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 6124949611188743929864) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7305703369191469744150) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 954865381221548043) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 125359358738484) (lf 12550856883) (lf 12550856883)) (node (lf 14295916741) (lf 8560036922513145774088) (lf 14295916741) (lf 14295916741)) (node (lf 3260685) (lf 7231871362397781671968) (lf 3260685) (lf 3260685))) (node (node (lf 120409073901723) (lf 136354743804024) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8486457142587358347328) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 5903651734897633214476) (lf 14967070927) (lf 14967070927)) (node (lf 3440955) (lf 7305793449980110340134) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 9060024331) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 13690798120) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026937276495052932) (lf 1103496267847827476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 8560081965106489327636) (lf 8121032745) (lf 8121032745))) (node (node (lf 147335631970314) (lf 13691617419) (lf 147335631970314) (lf 147335631970314)) (node (lf 103915460010125) (lf 125358554054740) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 7453151213295266594824) (lf 5302214727) (lf 5302214727)) (node (lf 16712016057) (lf 8191237156723686408214) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570224147) (lf 116557292929096) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 112162400436278) (lf 65424633159703) (lf 65424633159703)) (node (lf 14966907031) (lf 999900281473581064) (lf 14966907031) (lf 14966907031)) (node (lf 3293463) (lf 1071957877122252832) (lf 3293463) (lf 3293463))) (node (node (lf 14832377997) (lf 105564659515416) (lf 14832377997) (lf 14832377997)) (node (lf 105015911309471) (lf 981901273039798344) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490641) (lf 6272640659568023879692) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 1044936280431722544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 102263909990424) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 136355146301480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 1103478676869480486) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 7674755343157132083220) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385031) (lf 9060286516) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 125356539822132) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8559964864919107715080) (lf 1712209) (lf 1712209)) (node (lf 140753462083774) (lf 8560036932408750424090) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14295408787) (lf 119860458774618) (lf 14295408787) (lf 14295408787)) (node (lf 855785096552431766) (lf 128658162761782) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245066907) (lf 8560199052099731406856) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 7674593222366639472676) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 125356808290328) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 128657089200212) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 7674728317161321299980) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 999906881764573252) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 11543863336) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 125356540788790) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 134705745166440) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449747505) (lf 7231844335302459260950) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433759) (lf 954863185889493046) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 15301410868) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107603027) (lf 7453205256490795139080) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 7453340374375221149722) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 1035947770391609434) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 1026937275755954234) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810645) (lf 7453151215494289850380) (lf 1810645) (lf 1810645)) (node (lf 3309867) (lf 828755801064947750) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 128657088217112) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 128658163007572) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 828747003763834900) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 8560226103384309628990) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 13690634280) (lf 11476983971) (lf 11476983971)) (node (lf 1459205866317692932) (lf 1103490769484300296) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071984270166999206) (lf 8191093040436098662420) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 106507) (lf 136348770959400) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 123156845822024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 7231754255613330292744) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 882806692101259286) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 1035930175722176523) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 136354743648308) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 8560054936911655288840) (lf 14832803989) (lf 14832803989)) (node (lf 3211535) (lf 7305676353091263610912) (lf 3211535) (lf 3211535))) (node (node (lf 10805797005) (lf 1117019160754192486) (lf 10805797005) (lf 10805797005)) (node (lf 96111964126363120197550110) (lf 1026940574693539904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827023) (lf 7305604284502109274124) (lf 1827023) (lf 1827023)) (node (lf 3211583) (lf 7674737338654227218470) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 13691314187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 15704064040) (lf 125355869642884) (lf 125355869642884)) (node (lf 56629748359235) (lf 1103489670912180246) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093924) (lf 936849887495585812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11610988677) (lf 119858311290970) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 125358956707930) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 8781316786604770230280) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 8191246163922941165590) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 123154362794056) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 128655074852918) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 8560145008904202862600) (lf 2040033) (lf 2040033)) (node (lf 3522841) (lf 7674728328156437577760) (lf 3522841) (lf 3522841))) (node (node (lf 990879889287708812) (lf 119858310889496) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819292335) (lf 125358956036168) (lf 12819292335) (lf 12819292335)) (node (lf 123709890896033) (lf 7674593209172499939340) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 13690404875) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 13691617332) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1103509463195516966) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927759) (lf 8560226080294565445652) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 15301246987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 112162668757044) (lf 16040468655) (lf 16040468655)) (node (lf 53331750363153) (lf 7305604282303086018568) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105537) (lf 7305676349792728727578) (lf 2105537) (lf 2105537))) (node (node (lf 30238247673875) (lf 15705145355) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328261814) (lf 7822284280641524072506) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 8781695088973470040072) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 7305703376888051138596) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 125357210992664) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 1035947774753685594) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442819) (lf 8560289126291302236172) (lf 15772442819) (lf 15772442819)) (node (lf 3244369) (lf 999907981276201030) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666164741) (lf 100059182333963) (lf 22541666164741) (lf 22541666164741)) (node (lf 10920940892388331929636) (lf 954865387127341114) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129206509461699) (lf 1103509465208782916) (lf 129206509461699) (lf 129206509461699)) (node (lf 7047094321) (lf 8560009908611962896406) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187857) (lf 125356539822091) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 116561923440692) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 8781370829800298774536) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 7453376403172240179226) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527685140) (lf 1117012562409111563) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102816351084699) (lf 9150620990736868098106) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 8781316788803793485836) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309873) (lf 7674638259462424887334) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919787536) (lf 15705341976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1053965472737525850) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 8559982885914686996500) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 8560199085085080240196) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 15703900200) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1103463281961631756) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 7674593213570546450452) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 100067101990966) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 136350985551944) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769868) (lf 5534689829625983565832) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798647) (lf 1044936278686892054) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1008911878707740736) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856916) (lf 918836590779252790) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728711) (lf 7305703361494888349704) (lf 1728711) (lf 1728711)) (node (lf 3326223) (lf 7674638256163890004000) (lf 3326223) (lf 3326223))) (node (node (lf 12684845205) (lf 102258474024984) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405495) (lf 9150620994035402981440) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556818512) (lf 8781343810401557757964) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 8781587019075087368230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 11543830552) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 15705145384) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 1103509462792863776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16644907238) (lf 7305793440084505690132) (lf 16644907238) (lf 16644907238))) (node (node (lf 7527046280383705464964) (lf 126455380754443) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 125359359361120) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 6124994647185017716744) (lf 14966989007) (lf 14966989007)) (node (lf 140753864720572) (lf 8560226081394077073430) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 12013756563) (lf 126452897726536) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 128656552149046) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 8191237149027105013768) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 7674737335355692335136) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853150860) (lf 136350985551896) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356162593) (lf 125359358738504) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 7305703363693911605260) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293511) (lf 8560181059691454447664) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 119852807421963) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 15302230068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101532530700077023300) (lf 1103489672657010736) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407411994799) (lf 7231817313704694988822) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433745) (lf 126453166161972) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 112163071459380) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 8559982879317617229832) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 8560054946807259938842) (lf 3162371) (lf 3162371))) (node (node (lf 10256632912558071889926) (lf 1035944471588290644) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16644571321) (lf 125356808405050) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 6051198665889813790732) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 891813892295540772) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 15301410840) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 1035951073288568928) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425509) (lf 6493929535256949604372) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490133) (lf 999913478834339920) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 9060286504) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520702000933650442) (lf 128655344107578) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634004080183119200394) (lf 1103509466014089296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 828753600967917590) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 128655075369014) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 126457528238132) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 7674584199774221926408) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 8560199061995336056858) (lf 3211529) (lf 3211529))) (node (node (lf 10404368998033136959498) (lf 1035951068658057312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 846779546229620890) (lf 125357211058240) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576312102422429726) (lf 6272568601973985820684) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3473717) (lf 891813892429758502) (lf 3473717) (lf 3473717))) (node (node (lf 15100813457) (lf 11543150632) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 1117019166726881382) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 828750302298767380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457383) (lf 8560199086184591867974) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 8191291228506517274698) (lf 548869)) (node (lf 2617548835) (lf 116559775957032) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1103464381204840456) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 8191075026037589147668) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 79791760605869320014209030) (lf 116557561364520) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102815948431523) (lf 1008911881190768704) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301387) (lf 5534653800828964536328) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007251) (lf 8560036930209727168534) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 102263641669690) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 125358956036148) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647124) (lf 7231871349203642138632) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178765) (lf 7674584212968361459744) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 15705341963) (lf 12550627475) (lf 12550627475)) (node (lf 12953559213) (lf 128656552230976) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 7674521151578461880332) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1035930175722176552) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 134702523645972) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500754985) (lf 7305703368091958116372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1206973497100812292) (lf 11543863368) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511141) (lf 136353133461624) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 7010429355525432049672) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 7305793441184017317910) (lf 25233924200) (lf 25233924200))) (node (node (lf 3422724115) (lf 1116998268757737483) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 7822284278442500816950) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967005383) (lf 891813890416492552) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 936849888300892192) (lf 3211543) (lf 3211543))) (node (node (lf 12684894357) (lf 11543150616) (lf 12684894357) (lf 12684894357)) (node (lf 12953575599) (lf 126457528238152) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 6272631652368769122316) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 891813893100847152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 100064886702104) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 126459138850856) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 1103509463061299236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 7674737328758622568468) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253963) (lf 100059182432267) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 864791188308672564) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 7453160220494521352200) (lf 14966972615) (lf 14966972615)) (node (lf 17181819102) (lf 6272640667264605274138) (lf 17181819102) (lf 17181819102))) (node (node (lf 46732801155093) (lf 116561923440651) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 8486484158687564480566) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610379350219) (lf 8560181037701221892104) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244321) (lf 6494001601647080685604) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 125356539822104) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 981901280690258004) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 1044936278015803404) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 891820490707484740) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 15704612888) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 112162401255478) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486237360290619402) (lf 1103512762401538096) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1076488969238724782) (lf 6125039690877872898070) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302663) (lf 100064618414134) (lf 1302663) (lf 1302663)) (node (lf 3288719401) (lf 128655745876020) (lf 3288719401) (lf 3288719401)) (node (lf 123159329751184) (lf 7010483398720960593928) (lf 123159329751184) (lf 123159329751184)) (node (lf 3252619) (lf 909828290133966874) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 125358956036107) (lf 12282224791) (lf 12282224791)) (node (lf 1414162721943142426) (lf 125358017298490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7674728330355460833316) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 126457528238104) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 136355146989688) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003056068993060733092) (lf 8191029990041315360788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539291) (lf 8191237178713918963774) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 126455380754472) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1103478674856214536) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 828752501322055700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9195012228) (lf 126453166161960) (lf 9195012228) (lf 9195012228)) (node (lf 129205167055019) (lf 13691617352) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 6272523563778688778248) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 7674638250666331865110) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 954865384912748602) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 128657893621812) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 8781397851398063046664) (lf 14295916693) (lf 14295916693)) (node (lf 3293453) (lf 7305658338692754096160) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 128658296324107) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 1053958873922830400) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827035) (lf 6125012663782550487052) (lf 1827035) (lf 1827035)) (node (lf 3506491) (lf 7674728331454972461094) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 11543830539) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 116553870278696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1103509461987557396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 882806691967041556) (lf 7047028777) (lf 7047028777))) (node (node (lf 11611021453) (lf 116559775957003) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580123812) (lf 128657088938068) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 7674512142180183867400) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410180968632) (lf 8560172038198548529174) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10134659219) (lf 116557561364552) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 981884780365283382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 1044936277747367944) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326231) (lf 7305766425083811184672) (lf 3326231) (lf 3326231))) (node (node (lf 12684796045) (lf 11543314456) (lf 12684796045) (lf 12684796045)) (node (lf 12819325111) (lf 125358553333832) (lf 12819325111) (lf 12819325111)) (node (lf 123710025113761) (lf 6494001588452941152268) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 7305766433879904206896) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 105562176487448) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 102266124582964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 134702523793446) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207784521898) (lf 8191264177221939052564) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385055) (lf 13690634251) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 1035927976698888244) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 6272586614173472079880) (lf 5436465225) (lf 5436465225)) (node (lf 15973728446) (lf 6494019610548032061466) (lf 15973728446) (lf 15973728446))) (node (node (lf 14295408773) (lf 123158993625184) (lf 14295408773) (lf 14295408773)) (node (lf 855784546461073558) (lf 1117018064128245814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 8191291192222633558024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 8560036937906308562980) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1035930175722176536) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 1117009269511618644) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 7674737324360576057356) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 1044942878038360132) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 9060122664) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 128655075672118) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 1103509464806129726) (lf 120410282221763) (lf 120410282221763)) (node (lf 860241) (lf 7305631311597431685142) (lf 860241) (lf 860241))) (node (node (lf 1695903) (lf 981884780365135883) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 126450682888244) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 7674566185375712411656) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 7305793443383040573466) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 128657491288154) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 1026940574290886714) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 7674512144379207122956) (lf 1810637) (lf 1810637)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808763408) (lf 125358956036120) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 1117018066141511764) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 7305604288900155785236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 1459212463588810756) (lf 1103496267042521096) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1044962122311188646) (lf 6494001592850987663380) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 221195) (lf 11543150603) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 15302230088) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793800333) (lf 7305541231908302716936) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 891813891356016662) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 128655343837242) (lf 14026940553) (lf 14026940553)) (node (lf 837769598262853778) (lf 128658296324148) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295802005) (lf 828759097586614280) (lf 14295802005) (lf 14295802005)) (node (lf 3244303) (lf 828759099197227040) (lf 3244303) (lf 3244303))) (node (node (lf 12684894363) (lf 136355146301451) (lf 12684894363) (lf 12684894363)) (node (lf 11732417495893935570990) (lf 8486484164185122619456) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1826975) (lf 7453178237092054122508) (lf 1826975) (lf 1826975)) (node (lf 3244351) (lf 8191246172719034187814) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 123154362793995) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 119860458373160) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1103490770423824406) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 999900282278887444) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13758472325) (lf 123156846141536) (lf 13758472325) (lf 13758472325)) (node (lf 846773498580074636) (lf 1035947772606201946) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 5682272789415183171592) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 8560181045397803286550) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 15301410823) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 981896881167351862) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 7305793433487435923464) (lf 16711950549) (lf 16711950549)) (node (lf 3162395) (lf 8191237162221244547104) (lf 3162395) (lf 3162395))) (node (node (lf 990895282853200020) (lf 123156845821976) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819292319) (lf 1035947767908483144) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 8560036924712169029644) (lf 17248821457) (lf 17248821457)) (node (lf 3211591) (lf 8191237171017337569328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 13691346968) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 116559775957044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 1103478677137915946) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493358686254) (lf 8781587009179482718228) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187979) (lf 15301959732) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 125356808290356) (lf 11745452199) (lf 11745452199)) (node (lf 5436416017) (lf 7453178234893030866952) (lf 5436416017) (lf 5436416017)) (node (lf 17249018081) (lf 7453250302382673575962) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238650343447) (lf 136353133035531) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 8043645209526441345082) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 5534689831825006821388) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 7674638258362913259556) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 128655745875992) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 128657491853402) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442787) (lf 5682272796012252938260) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 1044943977549987910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852209157) (lf 102263909990440) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920940892388331929608) (lf 981886984891613242) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 129207314800843) (lf 1103496271203270726) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657385142991847472) (lf 7305649325995941199894) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1140957193) (lf 125356540518454) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 119860458373172) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 6125057697579801018376) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 7674737332057157451802) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 125359359058016) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 112163071524928) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756454942) (lf 5682272791614206427148) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 8560081975002093977638) (lf 3375413) (lf 3375413))) (node (node (lf 12953329823) (lf 136354743648280) (lf 12953329823) (lf 12953329823)) (node (lf 5570617411) (lf 128658163056730) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 6051252713483388846100) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 8191291225207982391364) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 981884780365135912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1103478675124649996) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032807) (lf 8191102047635353419796) (lf 8121032807) (lf 8121032807))) (node (node (lf 1269899) (lf 102266124582919) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 116561924161620) (lf 103915728511147) (lf 103915728511147)) (node (lf 990904631520952460) (lf 5903624711100845686792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 1071957876451164182) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 125357211574336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387137825643986964) (lf 8043618185729653817398) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728663) (lf 7674638242969750470664) (lf 1728663) (lf 1728663)) (node (lf 3195157) (lf 8560081971703559094304) (lf 3195157) (lf 3195157))) (node (node (lf 14832328853) (lf 4832165912) (lf 14832328853) (lf 14832328853)) (node (lf 106115691405487) (lf 116561923440712) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818464) (lf 6272613637970259607564) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375425) (lf 936849888971980842) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 11542921227) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 136353133035560) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106405347334) (lf 1103473179177041956) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644907236) (lf 7674728321559367811092) (lf 16644907236) (lf 16644907236))) (node (node (lf 139275) (lf 15704883211) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 15705342124) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 6493929528659879837704) (lf 16040730831) (lf 16040730831)) (node (lf 17248936159) (lf 8560289131788860375062) (lf 17248936159) (lf 17248936159))) (node (node (lf 14161240211) (lf 15704580168) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1026937275487518774) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 8560172030501967134728) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 8560181050895361425440) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 13690634264) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 1035951066443415624) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 8560081960708442816524) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342663) (lf 8560226095687728234544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 123154362794008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 126455380754484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077006856) (lf 1103490772168654896) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943823) (lf 7305604289999667413014) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 136348502523956) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 954868679756480564) (lf 16040452263) (lf 16040452263)) (node (lf 123159329751244) (lf 6051252706886319079432) (lf 123159329751244) (lf 123159329751244)) (node (lf 3187075) (lf 7453277323980437848090) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 1035944469373550603) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 1035930175722291258) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 6124985642184786214924) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 936849888569327652) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 126450682888216) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 1117015866581385312) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 828744804740546580) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 1044949475108126800) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 4832165899) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342097980609806346) (lf 1116994973712973882) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8634058124478226456714) (lf 1103512764549021776) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811059) (lf 7231871356900223533078) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 128655074705419) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 15705145396) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8560027915313891016712) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 8560226083593100328986) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 1035951066443415563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 1035933474257174592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 6493929530858903093260) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 909828290939273254) (lf 3506485) (lf 3506485))) (node (node (lf 15101075617) (lf 100067101294632) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 136355147186296) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 7010483405318030360596) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211631) (lf 8191291226307494019142) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p41274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbea8bfc6ff0ed145b608084ad22d945ee252806307ea45ea8bec06322f7114421d5179820212cc2f9916ca2eb45d406a517780c6114421f51758e2e1bfc042471d8e3a03528b9c5170a71056e031816f02b545c606d80ed05ed45be1918256a2db09cc22986e780c61b9a8b5c6eb087d44ce0b79132a2d31c4c06a50b9a172092a413c6ad06ad203e413880f0d05459e2dc84e6a2cb018c131803d0101458e37f8772a2c305bc07f8267057a1d728afc063007e1164041515d837e036c076839921870eec17d475d80c643b43f7875d0492004400290c2a1db018c381872d21d9438e871824ca2b7018c0b7815e8f3320043cc515981b603b417d5157a1ce1cea231c01701aa118c370476d8fde1db2868c0a121a1455607884e68f5f204c3d75153841e0aca8a8c12f2235453e1f5835c8f7f1e743df514d879a0bea8a5c79b0fde1cfa377c6ef01a9452602a82a5228f083c11547158e2a0352371c36101aa1b8c0bd5145a24e0f128a1c10f05e5450688981eea27f0f341a750d7841a435a89ec06301ee029c041913b8dfe1c2a13ec36104f942be03790aea273026413e513784ea1d8c40e5135826206f23c5c8270f1544ce03180ff038607bc0ac90e70e8d44960879124a2631ab41ae512f82320bea387c76d0fde1c3a896c10f05520bca895c11922530b4417d512790321e8a892c2a905ed431e16882568efb1df43b1c8090ec5429627690a48deb1bd43ee50af85a242ba3f0d0c70ed11e7e41387e08f131e24414879f22470bac1df48199036206238dc71b01a91f6641387d8a0d30c0c18e47658eca41a41765121877e1be637c8788a23f0c0c18d511d897e03ca88dc06d03c60cec0b4510b8606442a3b3c0d508c61d9a88cc8230ec9445e027808ea22b082c2fb824e8eb3204c3ac51138e8e1bfe40986fea207019c1339102a2230c8c86f510f80ca056a886c16f03dd437e03290dea2170c6c8488364a21320a43c45107823616e410146a3a13e1a8a882c04d2095440e01d80808e13209438450f38132019c10590f304fe1d5c880c8250ecd438e8718758a1ff07fc1f650fd80ce43ca86ec1c10eab035405486ef8e26208c38346eb8f7e0354377871c8dbf1d543ae86df0dd61bec3de90dca1f71c5c06a46e781aa1c4c38b86df0dce1bec3dc90dda1ba021287cc0d508761c5c87bc8130f7143d63ae87ef0f7943ce105824aa1e317dc877c3f5088143b6040800302b143ae02790428ee3029c1768709104a1dc2044c04d011143a605184b901e5439687280d4a1c3438406a50e790261ca2872c72921c7204c38b50e18e32417c0ac50df81aa1c5c373872902c11dd63758774a1bb001c21d472590461c92111c22314b9432e03290caa1b7019401e80ff02de436604090b381aa42cc37d50d785ba01bc19c82568e7b200439e50bfa17e1d5286ac1c902b1434e41187548e73209439c50d1841e0a6a3dac8230f691f3606a87170dce1ee421c46e981aa1b8e39c8463904a1c52004c17d0e721cf437186e90e2a1f3406a800908c5433e39e88010f9943363a181f0a19704a4864c0d50e2e431e373872902b5431609781688e571cac400875aa187056404090c18e4a42fe41186fa8e3f209438f4235814208d282ac0a320a942f6375875ca1770b4c08782f6a1731d7406a86eb0e3508d616c8296845b08b400f82348323027c0c850b7841609220c8c137032142d617680d50ede42ce4118712a16301bc16e90af841a095a403c51702a11bce3798806a15b0084019822aa157014481b50a9822a0bda83dc09f03211e1e269862b20f51bde37b8786a12342443c450a7842e08643485085871215bc84250a58a0e428e3ee86a50deb1bd440f50a181621282846d08d0f11427e40b8779904e1de2378c8190de21e8c1df509da0ae00d237cc6f90f3d426e107909980aa08ba84bc1ed078142561e0833121271e7c3c1c8290f051dee3bd83c10de21e8a848c8290eed1f6e40d87daa11f04f434847338dea1cca846c8291029422e40d877aa11315bc05881fd0371421e10e82db052942160fd80b1037140b6342902ca1070e2435e508185b20a4a83fc2d7052941f62b5841f093141ee35090798b3a13a640c881b0fe9137e26f80df09d141de36886aea0eb00740188428a0e70844107837ca0e30de41be80a1041e0b6414a506f841e0a8c149506d8a5a149c0a0408f80d6023a2dac4030b6941ae05184c10806120a834c8230edd419e1c1837c8f27208c3c950658daa418e1c386bc8117044c04550618f76417e400872aa0bb111c82dc6010d21416607280eb0069415e10882130d2141562618482a0a71ab429c505180d6046c045504f899603ca826c5670939412e08990428fd3208c3f450498b5e411e25e84e6a08b01ac08a808ca08701ac0465041823240fe1ef82fa8b7b13643da88230fa116d605184c108f516b62de85b50d7916962d685a50d7940d605183fd206940f625d903b80e20fec223503980d612ec223503780d6045c0455035890a12e423d50338d0e40c62b7902f87161af2816c389205715bc35e502985b60a5a813c2150525409634390238ace1af2810c6112025407e09a813f036d407631886a6a0371a6c352501989ea13dc01a50178d4a19ec18d5015860e0e3c1b15013842a0b5c12f5011848209d2807c4d317bd) (ReplayFast.packedGroup 6 0x3ca936c2d50d9149ae2d78202a4d3178431f526787b21af2932c6d30b0e1b2a931c03908ae495a849d093077d498608a91b0a4bf007482150cd8e4a433292ec5c90bc5496e16a82f2a4b30b5417b476780da1d9a92bd199010549561e9925385a644ba928c2c721f5493e38380a8a49b14ec0bf524b8daa1b22924c56b0d79491e1b081cb02f549161e682d305f50e861d080f2a487193c10985c90461490616981e72349413e0f3904ea47f173c327523d87e210e291dc05d085147160f1806d238948e60f8923781521c243a2523586821a42827c2e1209d48ce2e4864ea463444c0f8522f807203dc387522d86060d8a915c3bb23e548a619183b8a44f00cc11847e182521f82912d0570461488e25d84e0a4431ab431f42ad855a1af21e8c3d106b9487e2f6863ca43b0f4435e51dba3b61bea90dc32306a948661fd8428a42f00cc21552158f8e1c7437d87bf010a484e0038438a4231a4c35e520f8ebe1efc21e520d8f8e4332905c5a709cd41ce839822aa4131b0c35e5157a21e455c0be5207804a08aa902c35f0771480e8d592018fda15ea8ffd057046547f637f8084a3f7132481d517f82020aec8bf51f98da61af43498356a3ef16ec35e51f587720b8436351f386460d4a8f8c3f1087547be1e78352a3db0724094910ea3d7132407951e98fa213628f3d05f221d47962f0842ca3c7166429c51e18e4a43528efc1350d2147761af83bb0771476e392815aa3b30fec21651d78eda09fa8bfc209007a09fc8bf80808e1f02a4387827e8fc31f8413f4765813208243b251d5839204a4054870b23a7439c887476984121da413f440188020ffc34851d18102430486a51cf8da6161c36351cd8df6472e392910ea3630134821477181f6010c3b851a7823613828cfc2070449466637e918d8e1202a28c2c75b20be05828bec16f21a945e6356863ca2db43d421d51698252058238bc06f0e2d002604d80088ecb0aec3b24771812a1dc28b0c0950ea942e603390b8a1c7019c87150dd81f2437282ec07120b944f604d916ca22b0af48bc50f3895a467a36fc0690dbd436e0e190da84fb026413e50ef82064632414c09b2331209625b857c90470b248c2481b80d24452409c4af21dd204604a913c901b070c8d8408d80e20232404c071234d056e0e1815a9007070c8b04801894e45f2055c09501551ff616190f28ff30164115408580c60212040c0630101020e0318082810f018c043417b812e05ea124c067049109fe04c827e82fb025c0be417f812e05fa21ec069087910ee034843a88cb026c232443980d210e2220c069088110fe034843e849f019c127424b80ce092a126c06704990586032816082bb01940ae415f80ca057a0acc06502b1119e04d84668153025405440ad812a02b2234c09b08d1022603680888ec3206c3b046e590261b923a8c8130ea11c8640987208f8f208c8b446dd90461b723d4c8230f8d1e9e3d487a68f231ea43c847818f521e0239ac7a90e691fde3fc87f68fcb1fe43f247dd8ff21f723e2c7f90f891fee40487fc8f8720243e146ed90521bb23f8c8290ff51e763ce87f08faf1e743eb47b38f3a1eca3f7c7ef10051d4e3f787528fdb20043f6474990021d22370c8250dc11eb641287ac8e9f20943a7468390221a0a376c80d0d05005e37680168dcb1b9400b46e18dc2005a36ec6dd002d450607f8063228142de03390b6a1ab04a403290d4a38707048e150c780de431a843c0a1210d41fe050907ea103028484050778d2641da837c0a120dd412608d904888f7028c23d40bd813a02f22f2c6950bc94086037902084af01bc12b447d814611f2240c0a30901097e037825e84b701bc12d425980de096212ec06f04b90a6e050829a85270284149429581420a5214bc0a1052d409e05090268533028414c444780e2111a0b4c06d02d1024603580908bc71a542f145eb8d2a17aa2f3c6950bcd17a634a85e88a331a5c28c46af8d261aba8e4c11721d5412e028904aa02701bc80951c78da61af28e2c2e122391d963b2827e809701b40255141a2820202862c06d2189470e04b812502f547062ea8034a367124c27151038202440a0dac06d03ae05a20d9c1b50d7606ca3b4d1b30ed1022e15f8105077a0bb2025c04b01151f8603287e0a37f012c0859042a37b0e0c1bd51bba1da1e6e3f7879aa3731acc35d83e68f9f1e743e751b7809e41128dac7070e6f208c39b40a7812a03ec02180a6a367204c3a88224a363048c0b58158a35f043c17d51ad813e07848d2476783ae03ca38cc20d0461035606a871910021fb42bb42818ece0a02814c0a1205146ae38c80d4a353013c82551a7823a12ec07951a5823a45be25e80f28e530b5417d471780c60354031871710261ca48b78158a347026486f47b981aa1c5c40987b922ed46863da86faa33f018c04d86eb22f5467639c87b6a33704a40e490dea3330fd423450e3a1c6035285bc2c3216d465e08e9192a32b1edc3e4c8250f91464e05082cf01e511fe051847e8e27018c06a871310461bec0428005217145ae2fb916aa323035438987171046204c37d87b90106001c21c44838146120a8c7c06f05a203ca8c6c45709b146160e580972309462e06f918981e20bda8c3c3290eb9461609491838652437a878c0d50e2e204c3dc90f0815700e4055518181be)) (q (ReplayFast.packedGroup 6 0x1a4c948928103d60274014801b0142027c0a881bb0ade158c15988b5060205cc426890f10af051c18e8733a76e4ef20b9c1730e6521060a393bc8e6741a44588147108105ce0b98857028e25220b9c0d70036410c42b877f0fba1ccc0b993bd110e01fc4974847813a00a400d809f11ca211c4648303277e0c743bf87dd2782054447681bb0ac6141c27688f0a7831a4c94853bf813a027c0a18147037615b447653b58146027c2af93b49bff37e464f8dd90652099c6ff83cd1bf505ce0b98ca7065232829dec4ed0a0d4eee28393b9863a4ede3c087dea5030274014801b013e4a040d953b589e615629d9c01b005608aa9d8d23313314ebe04e93ad81420ad29d5c03901014ea636a86caa74f0bec15853a58bfe1a429d1c387013a006c050802b20ca4e8695f82b4a73f148c365539d85664e6e07180d705f54b2e25692caa733171c3485397803600ac11853958d360cc435286f78dee20829c9c4e709394e46051809f09f215629c7c6f50a0d4e3607180d705ed4e2e35d83eca7130b5c10a8258a70f457c9c2d0c102b14e0e168937ca703015c05e537f84360874348537d841a09629bdc38b2605465625683f5088246542345379823a13929bbc067040e1b729bac4b107ea17dc22053738bee10fa9b8c47d0906158497a536f813612bc3e3536d84e63e129b5c2c903a643ea9b4c0fb020a322a9b3c11926cb0764079536382324d860ed80f2a6bf0b3c17b535d8976138a9adc2cf053a4d661078292a6af3c947d38fc126ab076416983d307714d4e1ef83cf1f5d4d4699b80f3013e0df29a7c35b03b24d3a959d2b308714d3e29a8202a69b1324363534b823604346b75349894e1144963d2c7087d4d1e29084070d8e182c2235345879e47ca9a1c53f08d136b615d82bd1b594d0602c8150a67f184412f533d85a60ee299dd19922054ce608184a521914cde05082d901e54cd681a8d6ca6670b7412b5331827a0dc4997c58f20f54cb609181291ab14cae09e907aa6531b8437e50c980ca4322993c05d264b1784118532380ba00d2990c6d30d8d4c7e2e88690a63b0aec104827ea63703c406f82592633007c8214431898210c2872c1c321ca057a98bc1df06e60b641dc531586e64202989c53108510bf608780bc85eb0bf406e82f4a623422c3d1530f87d206a435e530d855e0acc0d682aca6170e741868376a61315bc05d81bca60f0b6c837530582221392218c403088d109e213802108614c0e08880bca603015c24692ff87fa10a297ec4f30a314be60c581baa5cf107c28c52e58d1617942f1805d07fe10a24c7c41f0bd11e363c6908b20d1260e145906692ff1724324496b8ac211cc2a949538ac6254a4afc7f30b39254e0c5855491f3173401a48db812e026c96d84ed0fc61f6c28348bd902e1a923fac7f30fea1f6440c85070cf21a9241cc95313064b9c35988390126025c04d8095117a263c05d88db12d611cc919849f1b2e0a2420d8423031200d246dc98325ce23e43c787e50f1a422c3598097013625fc2a292db0d02257c20f851902860c7446d4993829e146248ac5cd0b9600d247cc8f9122a163c4b54915a5ce23e435f86b1012e02644bf88bd1306263c2e486910c960bfc14592e491f3025c04d92f912d624544af92db0fc6206447c4915a5f225ac48a881711f124564bf92e70d661ac441c8093012e026c04c879f0a8a1a044a988bd1306263c05d8367083e172448a85e9093e1a4418a8313045211c401a48f9a5f225ac4bf92e70da2264c35a86b1203623e497e869125fe24541d786cf06ee190c4c752ff812e02641b3867b0d494bf604b809905fe0c34972497fa5ce1b4c4bf86b50d66025c04d84eb0a8a1f8c3cf87db0fe6254c45e80bb25f613c44af52fb8a0e14140a1840f037a12840f584cd0b414be64c784f925ce1acc2a9847312a54bde0c592f589f21552979c6950d794bc61c186bc83fb449c1e041f983fa07e407952ef85c2199a976c2e10d954bae34a902ea5cf4b9c2b78952a5d30a2c32552e793061a5435e838b11794b961b38914a5c70a2c1bb52e186060d9a96fc20f05294b7636d86bca5b713b42a252d980ce1ef487b90bd21f6003412552d7813612c43e352d5813a043407952d3803a08aa842c56f210a0e24079809d03714b462b0855887370d841cd52cf80b208c2966c7090f6d4b2e1fa8453259310ec963d1a101094b160ed811b22dd4b0e032881320c20582960c2bf077a0e5295fc69504614af601f810104e6116404252bb8b9e192295cc0fb008a458295bc56903794ad601f844d08764ace8d08082a56312fc33352af826e06d22c6c58d09f2154a956c1152557014482152a9839e0ca40ac52a789f215742bf8552a54b03f4951c04501514a8617b80f109c54a7e0d586bca53b075c1e98202a53716cc8fb5299823a0bda94bc03d010947062eb91c0a52b182c3485293835a06ac8fb52918ada1af236bc6d70d794a3e20384050d214a363df84388dc7026416286e285030264162836105014a2e16983cd24e94a262008428a50b06b4942928787ca0f7435e5285835616b417d82fd01e202ec27252838976111a940c1510ada06e293fc4ed0a8149f628b842ca4f71d641245279a31a1c9a85fc20722ca42fc1245277822a024293ac11d05f549ce37d927189521f1a937c06d03c6) (q (ReplayFast.packedGroup 6 0x3a62a27c0e701b251361c48202a88f05b40b78e06a86301b40358ccb19e205ac658542f8776510a984c2611a413f0e1c593089247158c0c581b6923f24d442881ed123521e60b781711bc921167e186ad108a21f4a0f88790a6621bc41d8071004600644428151028e391c2298e5490f321f4038806f00d6009c00c8d431aa2342c22585f31a7614cc4469429085921ce0a38cb2909f0d44439883b0d5a008c00c816f02da0ca429981511c120f3c71d48459f861ab4427835101d6036442284e700e201bc0358019004a50bc118942910f2350c6a88d0b0be618bc49e487980de01b403f88e7127a09047cd8e8304e605bc7ba83df286121160378019004a2144422941f285e511c118944928523e6c1208864909f1b4434980eb01b221e4491884f123e139c42880e901b201c40378027003250bca2394491f364004133844d1f7e3fe417982a70d7a512e2b6856f08515126038806f08a609ac7ca544780e201bc0358d431aa2342c2f988652852218248fc07100de01ac0f6893500fe507c6a18d51288e342a427c0eb01b2246c427807f09ce01c4037806b1a86354448f8d0a9247039c06c820301d6139ca18491f8be6248ca14891ea88f17cc4be942912ed21e607380d9040601c4035883b111221f443c81ed283e33bc79e84531e855116670826919c5510e07480d905f53c2613582731e1151061d1838107d550fe421911f109150f62b186bca87701bc0358e091bf209ac64f54399c5a328c1358e16a86f4edc834543180de01ac6778f1104d63d0aa17c06f00d650bca188f4d04d633f2a18c06f00d609941388d0aa85f01bc0358d511f36098c7b5541b80e201b40358e971a4e05bc7924fc381d60364037806d09ce3f0ca0d942ea82733ec1308d16a65f01bc0358d031ede09b47a44f5384ce098c7a94fe191ce090449e4fc381d60364037806d00d6139c7ee8e991f0234aca178fe11f860ca4422887300fe239a7f0c06b1a5601bc7c080711fa601b474c80e700461b147f082cb0bee12d49978ee9012e0724a1883d31f5204041339413286b42e4a19c015088150c60368e990392025c0358d2b28563c9c07f90caa85f01ac695806f1f0203a407380d904060beca158fa9285b099c41d542b80da01ac74c8d2b02de3c9aa14c07100de509e2e38616a84b01c40358d2704c63d72a11c07100d6349c1338fa6a84300640128230a83f03ac06c84e6a83b01bc036941b874a0d329d0c6b92741506638087bb08a210e40038082a82f19143238612a58307149605415a182057aa09c2bd25b1504615e90b88dbf1b7c12550958392072c84a540f85360a54186940d87060de28dac0fd039a14fc05491b527e9502e2b181bca813081ca03c2cb049547f626c91fd0fa95016028808ea8071ebc3e55059a0b2111aa00c4c9088d4ffe2e78650a7fb18249be53fb9e3e099c78953f9891a4fde1fe847aa7eb04940be53f3858203ec87d454d8a9a41ea997c3a3265d4fc68538256a7df0e1481553ed8a7e05fa8b4c1c922d14fae03281d10e354fa627d840b0d214f9e161824ea7cb073c0b05157839204a40b59156a7c7109402c85e8a7c307f435353dfa7ae1a429eec20109ba16fa9edc0f303f204449ecc38b03724adc098907aa7af1314320840b08f94f560fc92fea6170e0498553c180de096401580f2a77713c434853b18db6418a983c04d011d19ee33c867b27754bfe2b485bea4870e949d4523f89f2154c218852e9333076499b49918b9248cc9838648930b11cc24f49418bca178c02e92fe91ef1724142864a91db0e2c05d82b29193028c050923e90e322741c388710146027400d80a1056a490c448487190e223dc05180a1278121c605180a110e22324919899090e305cc44e887101c600ac12b838701ca035c051809d005a028412088c924660ad446285e121d6111c4a088dd9a063dec2268f7c919305cc438888b8c722312438d3b1115a22741c380a3013a0284445863724660acc15a82e30442266447686a1102e20743bc8763223e232446e901110e1222e05180a111164f544c880a3014248cc4c253d5a762038c015825702e6039405180a127a64f54333923311ed4f56071802b04ae4f4c7f180a30142194c3268900a7a709047c253b1814602849d8862d1117222c9198890a76305cc30e88c511f7028c05093b11319231636c86ae915b2314051801b014200ac4568230918b23ec44e48ada466245a451c143063d227645188ad0a6a227446248ada79622b29e8c389279f1b6490853cd85861f1a9e5c56f27254f260158256a727039406b80a3013a4e4a460c3170d211a0e34187dd0a0922d604e80290036027c0a881ba916315bc24e489d913a4f2445883070d3622d2443c55d110d22d605180a10d4a205c45688b5101e170432788c0916b028c04f84eb09da4b4445a53c9913a15b404e809f071206ec0a1901b11324f1e40b93c58ef241a20b9c17306b14f0e18e878110421a929e0d23312014efe32986c89293027400d80a1005608c415a492f870e243e04e80a1056523ee1c393ae91e30c0418e48478712027404f884691db1a6c34c88fa91cb205c3bc911e910f028c04f85830aad213631686a0908f15a40ff81b882e7038c01586930db2095c1c49281108e05cc44c83df07120284986417387124a041e783df0db2) (ReplayFast.packedGroup 6 0x73c0e18ca72826327a193c06b194a25dc0378ca100da32746028061064e0cb465a82ff274925de035806f194203a406c82c9057a329c8a68ca2865b43ec87b844100260fe41fb90df065a25da193c5f7059643ec87b844100260fe41fb90df065a0c9c4bbc6a10dda2052437c5db12ed17d6035859909a621bc2fa9495a83e32ba83cc7bb21ee417c87d800b221d17d62cc886f09a603ac06c807100d617d42738d428beb17d443784d320f2118c07580d900d6008c01284e7182e33f49a085150ff241941ae5487889634ea984d4990d7941e607580d900d621bc26984e71a55407641d901d10d117d643780eb01b2139c2fa4f678b8e17926e6d3091a191f16353845f0f8a207a2fac06b09a6088423191731a76112c6a8812d8c7e18f42e385e882570af403087150e36504437090bd0bf217d4095812d04921bb40aa88150d4221a2437c4d308c601bc036948720f245cc4379495089a3734a0f8f8f1ece3aaa6e6c46322e603ac07480d900de139c79a8f8f208252340d282631f6a0eeca4d8dcca92b03ac07480d900e201bca4a84e71f2a3cf41319041291a06947dc83bb1b9e526e15e8770a9330e241ae549581d60364038806f00da139c7ca8eb31ecf098c0b7883a90df41e423194870a72145434b84d301d60364038806f00da0094437844d1ece1fe41ac835d06460e1c35e83e107c6139c7ca8eb31e7a200c7dc4f6781d6036403884e71ed121be83c846322e6134c07580d91ece41e423194870a721a5ca4a84d3004a4b3c2ee859d06b21fcc9dd877905fe0c3418f943f00fe21ba7b3c4e71ecd525e1649186a92b41e42699495292e116423180eb01b201c48b984e71fdd525e07580d900e2139c800549589a603ac06c844d08a652542738ff8a92b41e4a47c46322e541e626980eb01b241e4a4784532927139c72a54918ef20c82a47c4d301d60364038948ea0f3134c07580d900e241e4a47c4e71c8d41e6269844d283e38fc83c84630c7d523607380d9040541e60378e1d0c3a118c2f08e1304c6224c83c86a69853009c00c86970d2a10b4614548789a603ac06c948709ce38d2a45d41f2905522674a816f1e45521e269846301d6036403885390a2e139ca415485a90a11642268fd6a90b3f1c2298fcea9073f4ca40c44d1f954796013801923c94cbe7a9932ea8ff1784a10547d8bc20aa4117547b8e4a0562777cfe510463bbaa3cc07100da39bc0b68e02a8ef20b43e3547586e20c5a973c4f10ad64b9aa39c263107550ee239864885570aac179542386520b24872541b81761282375c6eb0881504e1e78202a197072486553c781ce008c9f7907aa2d7205c3bc831a909f4f1c353484581ce03641018dfc8ef701ac04a809b106a324c2468d2888c72114231884f0d5a1dec8b5853301d20364038806f28263df4a3082fb2845504e07480d900de01ac013801908a211246818d25085a51842f082fb282545ae356806b01ce036401180190406217c6fe941b08a211244038d24920f516c693483389a623ca3bdc851109e1ab423180e701b201bc03682031bfa050c419834d06960e3418689071236247c466877b20d120ce073846301b2080c42786ad108a01c4037806d00d60184419891f11ce3c947858ce51cd63ca425383290206055c79086c51e5a0b2c8b5484f88c621144278533287551c6038806b1a4e113c697546b80e201aca38543b81ce0364101807100d6008c00c8151287651aca34946d02d651c6659844f195550ee011801902a2039c06c8203123e24b4466943b10f951be00a8005259150ee0a3943aa8db01c4036806b199a113c662546b80e201b422d84511d6e05bc79f546980e201ac679844f19d5248e1c28922a8cf115c753446388c6213e422946310a1118e42786ad283a118a7f0c06b1a4937fe0388dff08a2115c71e4dff80e201ac6558449195137f6036806b1bf9118e299884f1bfe118c42286ad1fc2009c00c842d00e201ac6928d27089224e2231c845109e37fc7f086ad004e00642169467127105560ab815508c5519e038945b88a2115c7e34fe19fc251844444dff909e1ab46ff806f00da008c00c8e7d02da054470c52cd8df61ed421c4dff80de01ac6814885a59a02a2427c84f10e70d44462484f8db221140358023003237fc357884f08a2113ca2d886f0a6605444398884a8b701b4427845100d6113c66684491a7e01bc686802700320094a2d9429046210b467f851704c232cc690816b07be33caa2dc06b109e113c037845128b63432427c07100d6213c6a3862f00d601c4011801910de14cc0a88885028e32aa427c07100de01b422d807f1f32213c75b546588a2113c6a94dff91ce37fc037806d00460064299892d119a05440a394651bb537fe037806d00d6008c00c8533118a24b443e88cd02a2051ca328e21194209cc0b78e1707be37faa32c87d048224f4a148938a8c7134c42f546189a621f2a2fd1650df6091c3e3545d85d60f127f0c6331fc2516e269945aa56b0fc495a4f7580e201bc0358d091e9609b47b94f4d80de01ac6858f4d04da3dd27f0c6331fc1516e479824112f951664378147110937f66ef8dfd194a01b4035945782d633026fec06d1bbe01ac6724ddf9bfa05bc0b88dde9bfb37f40b68e6aa30b46141275455999205ac6575453804600640a8545182da)))) (q (q (ReplayFast.packedGroup 6 0x32b66538e3e9087507c71f44d7864e0354226845108a6135c42184b301d6036427784e71c7e0c9c64ec571109113be0e885990a6a14c443488590d4e205c3ec850909de13b48878c298aee1e74397484980e201b4297850f28a5210e07580d900da3a5461a8eab1d5e1ab443484e70d4e159c2db88170ef2210c8348849100f0e1435e44d788a2113406a84d701d603642718e3e89af0c9c2b8880708a2113406a807100da135c7e586ad194e20de29c850f0a5d135e07580d909ad201e2298451089a035407580d91c863fe426bcca709c10be698984e081ab006401380d508521434193857100e20916036852e81ab008c00c880701a904ae036806b038e074465c40d5864e035425988371c9203a406c806f00c2135c1228567185207440958c9d08a6395471084850b723944704809b02de51cc71692031f860be264ec1d10b3212cc037806b00c232bc6508cb3090a17cc656881312ef48043dd412b864e035441b84d7048a1664259806b025632bc6f384930b72321464f80f912ed04ae41b86ad064e035426b8245185207442b384b31c9201bc9338c9d1bb2124c2468e1d1c56393404d83f50255376603780611ade357c6b184850b7235b46ad809b02de51ca64ece490966159c61481d10d5a499c64e84850b7203dc01c809503a212cc03780610c7e18f42f085ed1bb2376c03f816f1bf2394c6fb4ddb80de0184a398e0b04da20ea6ecc06f00c2385c6fd8e291c1a05bc40991a122c932767228e2a9853159c2598e4901d201b46f284930b7216dc6ab8dd90d7a071c61483d91bb930a6036806b193a03dc01c806f1c22376a122c4d7064e035425988371c9201bc0368c2908a637bc356941f1bca38740e891611ade125c2468e4d07ea499c715809b02570af4133810108a60184a3990fb00ee43dc09584410022091486f51619c92507c7228e2b22c2499ea21920387c2499a8b0c51320a5391607b803900de3874708c061057a45826f7c0eb01b2524a614c06b2929135e19380d5096620dc0358451089e32cc614841f09ae166482944d780d6379c26b89769bcf025404d8c85091a32b24bbc06b12ee01b464e81d100c2480a614c0d508a220dc227806b244232ca06ac837064e01c4a4d8de71c8e134c038806b1956116c72594a70d5a01b46f181d10952040c0378e1b00c20354a5290fb0eb218fc2f08e1104c6081c86d82491c060c8c1948357079e38e206ac07100d632ac22d8e4b00da378c06a8e0302de30a4038806d1bc601ac655816f294e0744081806f1c3615c403085611bde35ac2468e450aa64dbc27986fb23ca45947084def80e201b46f1806b1956529c0e884a90206018401c916081ab14ec038806b1956529c0368de303a212a408180611bde0352a54c207049137be0388095012e35ac0ca8deea94f01bc0388e1b057a0b247138e39079a510aa52c0eb00e2025404d8d6b27f23912a51c07100da1a2c297549b864e507c6f3807100d616e40368cab1bc6380c0b7949b10a552760738023070a41eaa4dc06b00e232ac0368de302de03fc0e88599092635ac01c9238906f20dca4e9452906f526c0138019293a10a4242832701d6036471984e70b7237f4953883710b637b629f8deca93b5274a4d54a18b72507aa4ec0eb01b214c4273549b80e201aca4d8517194a38c42288e34a937526c6f38e34a937527403584512935527e3ce857aa93b01c46f38e30a937514c652548f8d1e14ba37ac6f50a09427e350909f063951ce0808267057a51ae3e390c90df6000c040544798ee115c638521f841642e287ec2c321f9461e13190be9e9745cc080807100de3d2c6d9803d015644ec040517385c6099c7ba4fe7839e461a7dbc5670851394e15e820722c202a421b870b0eb2092a1ecc3d924e9393e13094109c93009c00c86970d2a10b270fc0230032387a720c0e901b20bda70fc69702a117d60c5830d06f10c9e1938ca70be9385679984511e69381e7fb85b91e6d379e28b9452994f14c4a29494f9fce4a2c7db45f588c60c9c8b985f5064e379c6538463129e14e2653cca708c6260407580d900d645cc3158d3f0892139c6a84df384c63d7a6f3cde708c614e26f3cde71be522de1c588b69be70c9c6f985f508c601c403589810c56351c4a7c51501d60364273894f00320094096941b045537cea4783269be3205c3bc88f0996b0ca47f44327996a0c9c038806b1956379e2fa8ca6996b0c9c03885871c9130a6038806b1956116c7258dff00de386c013801908561784a398e10865b169ca0f432781d60364193845108a60cb472a920b1cb10cb619385f5065a507c6144cb184ce2222614c44d08a230a471f4ca790be01fc4444c29985251fc7094c2980de38741318888865b0c9c2268451065920de07580e701b2008c83d838523664ada196cc2900de01b40308027003214c41968e531c3e379c72085b90b6e4c4c8f28e07288e121470a80ff22ca20ac9538e4f007a081c37e93c707ea37cc09486e0865b14c4614806f00da009c00c857f0b4e379470e8e3f23ca10a42d585a91c264f1c7028df101fe21e409491db22c90c9e193853508c50c9e0358cb10bea146c2c3806b194a2604a0f8caf28d6129c227832d194e487c41b832712f9329e07380d900d6041c0848c9f19460f7c101432d80da01ac64e80e701b2) (q (ReplayFast.packedGroup 6 0x70c4218569256e509496e912c986f32d42698c9708ae03540b880ff00c230dc0e18c51079a07c43a390e723e62032628c0d5192e32d422b845b18a230dc091942f1c4d3146038806f004e00646288e2d1f1930de038806d004e006461b8ea71c5b512c9334e2782e203fc01d8071038644cc0f7914106521d1c1318fe51fd61c847b28dcf8296140c8f24cb5865a325c06a807100de01b47e98f951d66048ca2183bb079a32d48994dbd8246476a6d9d1db220536a62898428916f440c15e90b28557325c06a817105560cb435d86b50b7e166407f803b00e201b445b8da901021c043a481f10386070472f4da987120e2c07480d91c4d22de2bf949c9113160c83d42ab865a38a445b80d5028606cc45b86bb0d721ad464b80d51a3636a426988891a26480c1554da982e203fc01d80e901ce01c4037806d1f2a3acc77b8f690386098c8a091d107760e14191832907723fa245bcc9700e201bc0d088b71b9e36cc2698da9196236f26d4c06f00e236cc35d86b901d20364901888905e6098c1538da89c530cb464b80d502e201c4a318fd2916f035445b8c9702e200ec71484d300de01c47ca80e901b20e2c1c48e2d05e63ee2716c17101fe00ec99d4e29838603fc91c4e2785e6384468948b780e201b4759874589a622da196c745038601b403881c7065a3ad23a2c0eb01b21d142734e1ba1ce048c406823b0dc9347689d9102855703a406c82aa9a2745cc0388f7504c63d523a2cc9701aa05c407f803b0286006468987470dfe02043a28d1d26f603a406c8071003200947e182f70456386a68ec6ff02e201c4037806d1a3a3a0470fc12323a534760b880ff22ca34746fcc5b11bf134760388019004a4afc621474581aa050c95b8c9701aa05c407f803b0e8e1bfc3a287090152347270dd1731eea45947aa4e118032481a6edd20305e5347635d86b900e203a40378dc31b66440c2778dbc9a27166464b80d502e203fc0f84c9780e201ac06a80e901b230546938d1319d6384470d8d430b62376c07c8105192e34746fc92030555376e2d8859900d601c40368cc502d630546ed8df89c371664035807100da33140e1812302d6443c8738747020e07c2708c06b00e201b466280d51a4e344c67581c3024605ac88790e70e8e507c6a1810709a607c2706c09904161b82699c0f90151344e038806b00da33140918d131a66507c6a14d33a91a01ac038806d198a0f3c69981cf00de34241ef8d1d057a0ca408484cf21be208c04a8cd5032a325a689c07100d616e40368cc50b5635140e88d129c17009c00c85651f6d344e03580711a8616ac6a284a90b7616cc0378d09182a03a403080250d7a06ac1c2838b192e0a4c04a804101fa02a46898e03a79a1c1a6f1c0492369376e035807100da33140e1812300de342407480e700c207c43a3874521ce1ce440692a9064634cc1e383b906be0dac8e18cd49a37006401282ad0455327e2f188498d16146206ac0eb01b2212427380d4906f14e426bc56b064f13c428c40d589ae0354038806b064e349c69284491a550c9e06a84d7193e378c42483270ae201c403686ad106d32a6038806b19d233bc2248cea993f01c40358c9d1a6e350c22a8d46993b329c69f84491aa132662248d0a992b32642248c94980b346c2248d1e9093135c06a832700e201ac4248c050ad232746758ddb195532762b48c0500d632746548ddb19d132760358e030b72327464f4e03889215a4602806b1bc6376c6774e01a93e025415e80fb0e3921262cc84d701aa0c9c038806b038e21246088ca51a4e34942248d2b0b6237fc7008c93035e37e2700c71101f24a8a6ffc06b00e2349c259949e9093135c193807100d6212464e8caa9bf316dc35e48498ad221226fbc07100de185a6f7c06d00d6330c2248cc8994f113ca43484981aa135c60288490d7a16dc6538de380d637fc6574c0580d6008c00c869702a23012424c84900d6112c6fc8ca8909301ac6f188490d761ae400c80250d5a08ac9d8835c9bcf0c8c0af4de39bc61ab40964de380d621266538cb289df480c93a44d7864e15c4038806f09ae13bc4248e1a89df13bc01f845909ae0c9c2b880711bce37bc2cc85b10b7216dc6fb81c71bc631ac35e806d00e23a5c07f8019004a0e2c421822b2849378e2db85b100e2378c63c8e4b0d7a37e6a2985372931378e07f85b70b621664074807100da37e46158de30d7a380493a8e2704ce210a700cc2b24060f1c7138de51c7137e63568e1f261137de03888491c0537bea0f8de789de115c26b83270ae201c44248e469bcb0ca44014ddb834e47da421c16f24620202277c4d701aa0c9c0388fc71c7a31c44218fef08b6376c2778f331bc3069c94d44ef80e23fbc254806d1d4e05bc2774ddb80e23fbc254810300da3a9c6ed8e150b3605bc42f4ddb80e201bc7c6806d1d4e039c06c8203079e064c777484381d60364273807101aa135c0378f8d00da3a9c2dc8f3302de210c135883a995b171c2f1484381aa135c038806d1d4e16e4799816f099a3f1c7f8845d0d5a1f0c434881d0d4d135e4218451089a0354656884309ae113406a806d0b72376c6f0816f1c01376e65388429bb30af486e484389ae114422680d500da37644218ddb02de507c7554ddb9c3e039c06c941f1e6a069c0d4820307c61af26ecc0712915) (ReplayFast.packedGroup 6 0x134c8e9806b00da33040e187538e8e07c2391c06b00da08e466087230e5e528467281c3283e16642d38dff1a591c8ea50806b047203540368cc1024633940e1910e899f03ac06c91b2847308e403e883a878730ec391875304490be60138019092e36a211cc12708a61144038806f078608e4a418f811fbe4594a3f8f5e847303541e18127089a03ac07480d900de08e46348f7b22063e9417b927509ce16c49d8423981aa00ec1e1808104720be4a3f932e85f3392407580e901b249d427184e705ee12449d84239824e114c07580d9004e006411c8fdb090a0be211cc12708a60f0c06a806f1f0a440c7d691651ec601b474e812300760204030809b095a0fd411c872729423cac40681c31c3608f487d423980da3a740378f8501d2036403086e11c1a08ec11c8fa121c20a740e181cf05e63cac1e98fc48787049c229845101d6036403886fb0f520f0ca428fdf099e16e427084851fb612b4421c3f508c90f0e37e83c3130231ac06a812708a201b474c81230e3e1c2401d80270032210c24680a91b8931ae06a812708a201b474c812300de3e0437e871f0df600ec7ec809b07ea4ddc6e78f5e93035284267c4cf01aa01b437d8725024e11447938e99123b070c418c123221d133e07580d909ce1c043a4806d0b32169c2678e6b1d36071c0f844cf81aa1bec3928123099e3ca4403c1d1221d133e6de80d487871bec392812708a2113406a806d1f963a5409183c30b72056c79143c3824e1134228941f1f95049e07580d900e2325c09384cf0786516c40343c3992e01c4267812701d603641e18fd708b6201e8b38fd2878703540368071099e3a5c64b816d00de3df40938019004a52847e9810307861bec8b293251eb90f0e2678c9701aa01b40388e9702da048c09394a11fa6040c1e185ab1faa07442548831071a16ec2d98c6b03d61c940ac8323123a201c9ab491d80e201bc7be806104ce0af4a3b43c3899e325c06a806d00e23a5c0b6812307863f540e8910f192e133c03880d50076049c0368e9702da52847e98103024601bc7be872720be1c7c380814b22ca140c8f28f5c906301b40388e9700de3df4030834d1f820b24194883121c10f0e2678071024e01b474b94a11fa618740378f7d0ae2118c269898118e20f0c1c68329069a23ca1e1c0711f4e07ac7e083d3123a0f0c89386a698e3325c03884cf024e52847e984d300de32c47be4c3b804e0064421c8430851133e61d80d5192e049c390803b00e201b4a508c710d5a51fc6898da102da01ec7468e771b663a847138d83099e06540928e5e9c4f01b4038806f02da3a0401d8771840e0af43b880a907761c2c3ac921b0491133e036807100de3a0415e8e4929423acc03081951c4e397c39e80970396133c8d54e2780da01c40378e81057a03ac03081951cbe025c0e5817d0a764fe475884a5216a0eec1964db380da01c40378e8128fe39dc10382bd0d5a39241e78db3064609243ab870901520cb46c14da1992e0354093872100e230eca508c7128fe344c356803b00da368408180810df61c94713942d1d1a048c95493531f5e52346d985ab06463eec0e881589c4f01c4a508c7128fe1ab4390803b00de01b47408f73024601b4038806f1d02040c41580611a26020437d87251c4e3e2415f81cf0f8e12944298f4b091a3e4a713c06d00e201bc74083cf1b66523419185ab02b207447cb4db3879e0d5a6d0cc97024e01c4a50872100de3e54a168fb898e31c84038806f18e205b4091882b1b420f3ca4685ab1b66116c7ca8fb91ffe440c0e891cc9b6705b4038806f00c23e648008fbd200a0af4081910303a249ca6d0cc7100e201bc6d08f9920023ef47f582bd0206099c7f34da180e201bc22d94491f2a3ee47f482bd02023f9a638c07100da3acc22d8eb69877049c64b8071187652844414c3b81aa050c61d905318a315b41934c3b992e01c406a8127294230ec0b694470b6620f62dd86bd071620f261dc07100da519c75948839106115c22c900091073fbc22d8ff0906b0a9c708472187be510a196d29329190aae22c8c70824f325c06a807100de049c7928f0f05563c6c3908e41065a0aa4782826311050cb60388c3b24ce125424b832c8e4301c401d8da101ee1c8438580a88e4301c46d080f700da39bc091806f1e1e050ca3c803b0dfe1c84873808122ca052c954826b1e0a140c7978f3f23ca4a2c196cf3308ae3cf2155c0d5024e325c038806d1cde048c0a1947900de3c3c88186fb0dfa1d3c38f8709020200ec030814b0a060aac79e832d1e6610440548e0d1b423c548a48f0526ee026c41a84891e750cb60388027003210a424980a91b410aae03780711e1e099c266845708b6385479f91e5233e3c12093c0d5192e00ec038806f00da05c419682ab18a2033c0e181c51d2e3a047598e8d08ae116c88182671d4e3adc37d86fd0d5a434c38f874f1b66140c0a58011024e09249ca88689b6701b4038806f1d0247948cf8e7698a3325c06a817100e201bc0368c511f2a3acc7dc8cb5824636ca628cc9701aa05c407f803b00e201bc036845708b6134c0f887470dfe1c840408d13196a440c7408f8d18a23e6265ac07100da3ecc7de8e8d18a3479461bc1231087140c0a542ab8556325c07f80d5007601c40a180e900de01b465a84d3186e31ac7be8e971c52))) (q (ReplayFast.packedGroup 6 0x407440f87f70b3214e4286801700e201b4676c59d0ae214ba406cc8f0b3203540b581eb1c92103c11c807100da009c00c86ab08c615c429994a30a5e10b421488590bca13ac27c8505278e1f7c3c08ce70d7a0be44064ce784420e14a1f4c8f81aa05ac42f853501aa05ac42f8027003221a4298842d191e337e34c942910c9323e06a816b10d214c442c840f11531a9440b87d900e201b42c3852f0ea313ac282401781aa005c0b584d3020e070c3a6c123219a443a0aac2071c9d005e09384511c92035411c814300d622a400b815528d2322c35682f924ce14e467181090e9a4b9c3a8482fa842337a3a8c12708a208e491094688e9b01ac0378ce1057a009c00c842b0bc2337c023820704c208943a6875121a61dcc12482ed06460eec1ab41559c92009c00c944f19ea055421486e18a261af20aace492055005e4548127089e1144724823901aa01ac70580170b761b840aa8c9a8dc3392435684a700de01ac35e8cdb07b60cb41c58197191a32441ab8c8902120af4191882f233505560ff832c802f009c00c931308a201aca348017008e323a00bc06b08a2322c2468ced07ea026c0378ce11c9251a470586ad24ce338c15e8109094e133409180610c7e41f42f08cdf040e098400b86e102aa1d5c1244c9799ea1af2454c0d5024e08e464b851308a2392467388a9083e341ca2794690d5a33c2683c6bd0d5633d4678c4510c7e51a2454cce7004e03540938239192e144c02084511c92048c00c842b0a6633c435e88a919eb0f8ca4648a98032009c21580a51c9251a42f09267056e22a2678c09508a23924037806b289e3384a3485e119b6337c6718207057a0984112874d21a64ddc21a824a99cf035409382390a62325a66dd20306b932c610382bd04c202a4729870b02ae49ea64bc0fd0082029422884cd1c92048c037806b00c2009c00c8429192e122c6588ce70d5a479466d8ce119be33d42d4926719e2338c0e882611ca533d624581430b7e15fc9e381b299b701ac2dd85ab20460f6c0cb80a906ae1c2c19190e722d205840e88cda99cf39242288027014a325c00c8429091632c407e8095089e129c074806f00d6018401294691a1a16ec2d5902328ca07441c5838501520a4c38393cd1a2932c629c86ad0d5651a4a2786bc992f009c00c8429099a15bc64b4c998e0e0fd49bb4c97804e006424e8428802f129c724812300d601846768c8b28d2026c1fa82f923ca499c66f8ce3008e081c08482bd002e43243df81d1039e4dd46788ce70d8a33d2647d47f19bd31ce343852e98e30da48374c6b8f9211923d2c1c30f490db604b8095013203a4035802518d63224647836d07160a4a635c097013601ac00c81a126f6122466b4c6986464c5a61bc06f00d632646834c1181d603a406c86ad24ea139c31f82f70b62260634a93b092fb03ac07480d900d6302493a84e70b62480a4a7c1c30246433440392a9129d0f0e2268451108a114c01d812300e201bc70a8f111e860f0c6d2947f12fa3c1a1e1c3c328fe3c1a1e1c06f1e2200ec0308263040e0f0c24692671e823c7404d83f52652440a4bec20704c6025407b91650df61c948699377221e10d4067824a8487049c229845101aa048c121851305f2056c07f803b00de1c9c82f87090e0234cc0408db51ba6098c8f28daa848715bc12148f38d4e13b437a4243824e1134228806f1f1e070c07f80d50076048c0758061004e158c23d8ff3013612b41fa815b21921c9c39786e10f7e090c220486f84c63d5a422ce4918e520ce171806f04ce3e6c7a691e51f1d20360a181b28f4b0414864477b878a16843fb87a48e471a3c1a7423981aa050c11c8dfd00d6049c036872319821144a5094508e47035411c816d0e4601ac06a8143047237f40938fe1089252846954723901a01ac11c80d502da30440a18dfd024e528469584a70e46211470585bb0b5634b40e8877b0d7a01bc0358d0301d2018401281ab07160e14649829301fa02a47018d108e4701ac11c80d502da050c6fe94a11a56009c00c886f106610a4289872290df08e406a814303fe37f2419c56f0e4701bc035823901aa05b46818c11028637f4036944f0e461af2406c06f00d608e406a816d1a0630440a18dfd01ce036403680410092324c69282f90356133c35e8d2b0b76080c391c3d7069a348c19488328473049c06a806d00d6006401282391982048c3918d2b0892129ca388d25101a07444378d1711e601040238c9328fa33ea479c97d11e601ac11c80d500da330409187231a56049c2248d2513021c9c38f870928e201bc6818061186e479467d82070dc20fd4694848d192630ee07e80a8986f01ac0368c37198125f6035823901aa01b466081230e4634ac09384491a4a2604393871f28e2009c00c84290856140c2f08cfb008e052a479c23900d6049c3918d2b08921dec692486f80d601b4660806f1a060af4084877b21912036406823900d6049c3918d2b08923494a38806f1a0601c40368d2d0b56134c43788f3069a1b14698834b0bee1a3430d897c90df01ac696806d198201bc6818071065221bc6914981901a08e403581270e4634ac2248d2528e203540368cc1024601bc68180712552348c4038d2d0b56134c437c6c51a6217dc4be886f0c35203611c806b0e4634ac06a806d1982048c67281c3020e) (q (ReplayFast.packedGroup 6 0x330c3a28cc909c2133c2428c87198e010425683f51a660d5e38387a908c90cb6a2786bb0d7201b40a1806f00761144229941f04863af4741947f1cf2098c738887901fe459437d86fd0e120cb49338e8e865b434c036806f1d06081c15e824b086a02a46c381a11cc2025c09293768257005c11c812701aa0cb4095844d06ae37e41b5c06d1c9230d21abc453089a00ec2d385b901d2039c037806d06ae033c060836d02e207040e281c71d7e3ab47318ea51d0a3044a3f836b078e0ee47488e7b0646099c85f436d818201b40378e6d1cce39d426786ad182251fc6bc8e691cca099c3b8435788a6113401d85a70b7201b4037806106da39b47338e751ce6133c60884b31af239a404a80f706ad0db6229844d0b4e01bc036806101fe05c41b684690b623ab473f8eaf1b0212cc60881a11d16397415e9103012e42ca2d8c06d00de018426784851b1635ec6c48d85182212cc04d88b71afd11a6036802700324dec9898d8086db05c407f803b0b3248e2095c32d0b4e16e4036806b002e049c06a8c07199604ac6fc846906da16c46434469896601b40358019099e4dec0d08cc3091232dc1f88cc7024a14fc23490cf02f916c6036806b002e0cb46038127047237e42dc85a7199604ac2598cb90b62035402080f90b7633341c5806b002e01b40378cbd024e17cc2598c07047203a406c8e11197605546ed8cbe8b7701ac036806f197a01846088cbf06af0af43aa432d802e0cb4036806b199251b4093824306ae51fc65d435780da005c035832d199208e409382431c92382ca3686ad01aa336c65f806f197a098441d853128b10cb609380170486382c036823901aa050c01d845108a63af4356832d1ce221e41ab45a39cf2098c103916507871bf4112c74f04490d5e00b812700da11441218e4904720d5c66d8e8e86af005c036812708a201bca168e82865b1ab40368e0b1c9251fc2dd8e790e423a3c080806d00de3a0c13186bd07b60cb43b88d86848701b46f7844d08a23aaa00bc12700e2005c1ab844d08a20f0c12185a31c2a16ac70381d10bf1168e1218239024e0d5c226845108a6005c1e18ff90d5a21140378f8f01aa05b40e18cb50bf23ed47fb85a319b5090e11c812706ae11342288453002e0f0c7fc86ad01aa05b40a18539203a13c440f85190fee090c65843c3a94203ac06c83c309cd20362b58518878703541ab816d1056049c229844d002e08e403785990b4e0f0c0e180ff0bf23e4465a894e8bf3166406a835702da049c229844d024612cc40385310e5e14d442c879d10d223cc2bb43c380de018479b8f0d1e7207442598c1128e63c621abc01701aa08e4093814300d60f0c0b5880d0bf20d5c26685b90b6e169c2d88c0919d225f4a51844b19c6337c417863f1a3617a2417c06b0b7220ba1abc0d5024e08e400b83c302d617e4038806d195216ac639806b024e005c06a8239078605ac2fc8ca90b560d5c69e84491a9d0d5e06a81270472005c1e1816b0bf232a42d985bb0246203425981d1186e01ac35e8cdb07b6301419682bd192a0d5c04a80fb222120be4548c8a901b01ac3568c9d099a528466f844b19d117e60a185f918a214e22fcc06b0d5a14cc2318c9d0ae21334a518df712b90f0e00b8239024e03541e1880d0bf214e2406c14318a11f162b685188bf301ac356941f19390f0e1e1853510d10f0e31586a7102e1de442988610d2a159c00b86d30b0e1af4a518ce70bd1005e11c80d5081e005c406861d0d5a0f0c0b588690f8a08e440686ad01aa0f0c0b5801700e201b42fc885f0a724074286881f0fee33b22fcc599078603fc06a8239101a1ab40b581c30246443c873874703ea0eec1ae43c384722034356861d002e103c09380d500e201bc0138019078617e44178869106610b48f285c70c3620ec3538653103a1f0c379845f0cee099c1368f00906714c406a81270472005c40685f9105e1ab464745f984722034356801701aa5284a3f85f902da33c430e840f01d220ec820883310de3d322fcc239101a51fca5086ad0c3a005c20780e900de01ac22f8d0b19fa1f0c40e90410d4e347c1308892878708e440686ad1c920f0c41e85f90a7233d4a2786e08bf314c400b840f101a187406a816d08be1f0c40e806f047252840358d0b0d5a049c46c85f90d42258c0a388de907b08e472483c3101a1ab430e801710d2219434c86a1103e1fdc6588e0b10790f0e11c880d0d5a187400b840f024e03540138019105e21a443286990d42205c40e881f0fb21f0c3fb845f1962382c29893130786216424292a710b6338627685049963168442f482f8d5a050c07580d900de01ac030816d19c233bc2678c111916338c0209369115214e4270841f196220ba454c06b00de338403085990b4e50c40e884b31c01203600b8239024e035440688a902da344407580d900d6341c67a8d129a2339240b68d110a261af407580d900d614c4a278d1389ce33ba688c027003210b4a14895c9a0f16dc2dd8cee92bb01bc0358cdf11b217cc68594a119c123664ae814711b1337e0358d51294233ca454c8a90a6622a44068017081e01c403688590a6a217c23185710a5e13ac28287d90fe61682454c40f004e00644348d07085a14e442c8cdf1151341e406801719e314c4647c85f203a207c3fb85a0901b323c06a816b101a) (ReplayFast.packedGroup 6 0x1a9a7a0c46906ed3cee2b580a3132600d41fe84a10336146279bc37d06f20b6414a4f359f02099c6954f2f8d1a0dda794c30d19cd3c762af84f31e37017402c85189e331a4c18686908de31bc43504f15861a0dfa75dc2e31d753c3e2b790a09e1b051c2834f0980ba10b245ec301101e22f2783c1470cf53c169dc850a9e030d441a347f18fe220526c5c221081e362a777c699159d23e62f585e5084623e275fc5510d213aa6754901a9d7707ac1e24eb986020c6a639c563070a31ca75ac6870d7936061c0830d073a0de233dc67b1b013ace20585d89d63088418d4eaf897211f26bfc3af0d9514266bf85089d5b0c3498f4eab8806130423e4ea9860245aa753c4b909cd3a96834831d06022c8271cc2eb1c713a8e24184b909413a860188482932715ac21089929d370e1c9e74e97871e373a74ac6d10d95250e00b89429237005c48d493f802e24fa748c12d0bd53a3e167829a9d1b00bc018829b01e2120a72fc0ed01de397a4afc79f12bd3a2e0bb92e09d0b00c401081509cd739ac3534e8382860c72740c301063d39fe0a3831c9ce7009c73946d78d261b5a73dc68b0c2539e68a286a49cef051c8524e7381d6120a737c40b090539b61d786ce9cd715bc40b881f0fb21fdc97d4e678daa1b1a732c5c70c35398e26282db1cbd398610e820f0bc9397e14d80330905397631586a09b031a9440b87790fb23602729c2211c9f103c2f44e4d8236139a725d16b0d4d39261d193a89c8b20643534e43898a39069f48482905f18cc4174cad8c6632b271ec6ad19c938e67d48f170b363eaa716c40900621a4c29793e9061a05a2714c1690a5d389ea4888169c3700d418a8e1589fa1a42708c1370a5d383627e81650a5d382e27e81409c0f01741184d13a6220f1258bce251c3209847074a1d943a2c5c5688d131635380e01082309c0307541f54dff804a03a414d4dfd85e20ada6fbc0ed040537c62d084e989d21a9a6f7d2e12122447a6edc05d094137666f8901a9b9f07f480d4dbd884636d611485e89b6707540794dab884612826d4c06521c9369600b88cc9b430b3c17d48e591ca1a926c5c50b276e0c826c4c0171259361e10a82d70535360e10782309b03141c6bfc681063935ee08191fc9af315a49ec470f81f61c3a371c1cb0dc50a060e58280891713142454d1f820a02a268ec1032831346e78493fa9a2b02549f94d138c4e4f4a688c06726d5342e08193489a0f0744961439b858a0e6a67ec10321e520ce266883299eb046494e4cf1808602a2653c453194d33b60e693ec930b15844c24ce78d2e4eea66fc4b526e5332e08e935c99930b4c9b34cc781fa498a661c2c504f932ee2568828904b074c412481b858e206a409c0691025321e2b18c86980f157c60348d9842e23622fcc05d0bf132e60208d32996f15bca0d4cb585aa4102658c2df267d32a62b192f6811b04540464c9d81ee02aa64cc5f71071258e36a89628a9b07842a642398c0608e2638c2d918e1325e3219086992b1b443644c8f85ae409a645c5f70dbd321e0c5855698e7062c61bc5550d1e0df261ac09701324b82608c4cb05b603ca604c1ff25fd301e0c585ba980b18cc29086129467083412b497d861a0d1a4b1c3a50d912576168825c929f00bc00e823091e74644000800f2565237e1c2837691b30cd412d48b7841a096a454c7c71127003c21c486f8b921792434c16f292d219608086de90c31a3c1a5485fa182020a42dc3cf269d21661f8843c90a7131416d86450ccd1b7ea3786de908b082c9f3483d8b1e4bd241dc6d30d9520ce2288882905f171c309482b8c3e18b45194771822a0bea3a7c37d053a41c23a2c721178a18b451847218c5e18ac524454d827e1532370c207059209222fcc29d0bc208be107822e8b7713cc2aa45b18d2210042d1c5d3006912563029400891719149b84469842a41fa151c5e100ba08bc31f82a30d5237e435e849109bd0db609f855120f50dae0898090865b04dc88d42f98baa11c4324424385160aba11cc6850d16429c095c2d104b1049e1f884a7254a1c2c06ad0f7087101862fb9406802f01b403580170472049c095832d00c203546038cb9294233d41218cc928da1b8482940d580da03ac06c802700321134228836b01aa13841218e71085233d437040d581d60364273844d08a215bc1b5806d192e39c2030c32d025601b400b8239024e0354037836d00761134228845302e20dac23482f900c2507c7418d8724ce34cc68e8e8e80c30dac036806f00c21acc2b093c7091612442438e7f1d5e360472e8ea9182202542568dd91d15122e2b5806f00da090c7418ebd1b0e398424591e5012a34cc0928eb9193239e217cc4690b460be424a82428b4703ac06c84e7089a0dac0b880ff08a201b4037806104863a0c24692670d7a3ae4747809b095a0af488186fb0f8e07140e38ea30d863aea234c17101fe114c228803b00da03ac06c806f004e006427082431d063af421585e10b450db60f5832d0256005c09380d5028603ac06c802700320db423484e1048610a4267c513037911a606a836d03d60cb40a184358ade06f21b6c06b002e01b4603812b0472049ca0f824319920be49338673197d0cb60958017024e03ac06c832d081e11342738dee865b08e4095944f00da01ac00b812701aa03ac06c832d1972))))) (q (q (q (ReplayFast.packedGroup 6 0x179299dcce115654cbe187932ea673147c34852f789f247ca94dd2f725354cbe1888034a65312f427053259f6234d41338f8aa623005c43e530985be096297dc06728e548c69188fb4a5ef09b41308d02a5c3051c34c90a4a5bb34bc7d682671f094b0e27e83110d214a8e05d88b0a53b1a3c1a3529b9ede3d4c68b5293862e1002479c06911e549ee02d8150a4e715a436b51df8266477a931c3530d5d48e606f80ef04051d863b08f6f04d6345a918c1db036d47f62b7849ea3e7158c2a951eb89f610328f2c203036540460b381e89e97082c1404c3783f203cc0578d78959714042aa480b82ce14ba3b0c26904e6340a013c38b0b920a2c32580270316158c61b86c506f5009e91086950b920a2c325864f098a479423d840907fa178c900861d0bd208840188027006647cc2da80a308c2194c1c586610cb247ac348825701b602bc17f82b305c64de408c92390d6615b43b0880b05fe0884230865307163d2c5658677100a1e7c8fe837b0d8a38b2565c4d320462cb45168acb174d3d2e17f8af9167228e45ee8acba0221df418d480b8c3a102434a8bd10d5a2b2c8ff8677100a202c3bc87f70b3a15c47a588a3036547fe2698ba095972b2c50b8b09204648c23b0c61d04422f643b0908ba68206ca3b0c2ff23fa1f8c845876123fd48e635e86d10c7948c61208f80a4431a5490dc38b240d47968f285c90516193c051864b071602ec2b78dbd11da11c415a82d5044e0bec06c8119006a061c0dc51f3a40247ca903c569238d4806145838b1ec947ce2e4828b0c9e192c262847b07fa17a42f1861d04421024013838b0d2a47cc05782b305c619643538817103a1de43b1869105fe47fe18d8ac9142a404457e51fd82ee0dc47398542a3e71724145864b0c9e1314051838b23d7198407983b323d5479634a91fd07420a2c2e4864f0c9613148f2838b014611ec01391f287431a542b79064873f0e7c1d051fd8ac641928f9c661074603cc8f5c18306f547961c580af05e20aca8edc4ff08f942260c58558a0df14c41224581875e4992235c3a324c90eae1d583ad070a41bc122818b1e6e422401280f308d616046434faf870a0ecc0c1837889bb0ec47d7837689b7137426d80f2a3a71a442d1c5d10b45473602e91fea3871a3430951b58f521c1a8d9c5950d8d22f634d88bca33f3e4407951918cc618e273fc3011cfd1dee0f6877aa2e7044c0de516b85b632528b0c6d1192a451626586caa25b007c0178150a24f01c48f54245848a2afa888c1ed1371440e0298150a1e70b7c9f850e58602215a86ec5e300ba08aa867c0ef09c130162e38c04a19b0b6c92550bf85d62a024afc95f0a8142ce261847ea14713ec34850a189a62e7a843c2eb141102f605e907d80ae06ea80ec6531e75091612286d11f1a2a9280bc35320ed3ac617f8eb09e9b0ce41bb4a87950e0bac50547ab89f21a4236ec6dd0f5610522f3c5c70bcd39ce2b886ca9ccb0c041984ca983da0f12517c69b2146338205ec1b70376043405e4a1d873a25f249fc01f006610a2122c245154918c634a93988c4b18c43128627145d102e2c78ca8848b2b14205856f048a20f484883851e9a2874839893f0bc928767a690730bd11bd620d85e8848b15bc9c98f8d03164244732841b0dea0e14345868d0b9a171c122901d0d860dda37acac503160e147c686d50ade4e4c8488e65083639cc2058355081e1a5437a85e5044208ac843820d20ae1b042758615143a3d5628287df0fba1e0440f90168deb15bc31e861d2726062c8488e650836061c34a86f4927f187420786a7102e1f646708ab88deb103c49f8f550d4e13ac37a440b88162aba318cbb10c622902739c35d20f939960c5856f1ce639925a0c69b0d322d02732c18b212239942f185eb0b9a08aa732c18b2122060c1c2856f1f1a18f4096822b210e00cc189820d07621b047518e65016211149a84dab8ade02dc6d550918ade008405b84231d45421e8a3822b06260dda7e3c3010d360cba7a6c68d0b9a3cda122c187013e3d3482c82451f8d41fe00b8850a0fb0ebc4be806f08d241c67e08376a03b40747e3506f813e00ac79b505382363c3a739c0d901d639cc27384988817102c20f8aa4a04f1a547f3502389a62ba27d9c47f1cdb130c2628f3a88173ecc5528e6d070a409c2059022a04f4b9c0a684f10ada41f424f80b109ce03bc2ca84bb1c51408e4c784f11e9a264c115501d81d20a527ffc3851f6a0de47f5c1d9036d3fa63158af09fcf1b5435e4fe586f20dec0508fc09fc3027c050837a9fb7035c070820325013f1e1c28fc1006a061c79b4fc186260c5401a4fbd81364ce27ddc20303713ede1d183e89f6b06dc0dd810d04053a8e751849e9e83127c08884e69cdb0e1418683af06ee39b414a85cd1e5139b61d7830d06ee3d0416d85231cd93ece2c78c069f5f0b6c3644fab881a00d27a0c30d075e3d041a74f9786ee325c3484f9387fa11f27a6c6951e993e460fd83ea9d0713ac3408e829f1f17342e390589f1b1a549f74f8982864b9a741ce830a313dd682b822a88171a2c2054f7382ee15127b4c30d075e0de27b2c30d075e0dda7abc4ed1cd53d5601a83130b613d3618985cd0d213d2e36886cb1e760dc49ef4f3b8da21b1a205c56b083e1464739868d0b9a102c79b8483026212e479d4e279c4e) (q (ReplayFast.packedGroup 6 0x2272ab2c1030202318a0aec12302b91a8e34d86a31d71489e02e92270859558e34a86930c7d55868df91b70565467e976919ea3434684a5b555f8912044425c84e2aabb0a2c985555b98ea0174aa15559840e555e15e824aaaab005412555538df60202aa8c48d085d553e07e954d910a52daaa5c1cf1061552608c82b6aa8f040ca385545841e530aaa1c6950d2e4762aa0d4010a5d54fe2e7864aaa7b490ca328962aa77173ca9cc6590c9554de34b838b252154ce348861b214e54caa9ac28720cd485e00f9216aa670b7419f8256aa6319644b14c05980a3ceaa1fd43f006951962659464990f11cc643552f8b2e1b2aa4dc4cb09864aea7acc6590c293d3e27c84089b9b0904a4d4cff8d2a4a7a355c6ab1b9a33fa355c6ab04ce098c7ac46ab9e9e09b47bb43d18d560f42a96c59b03e554ae0318101057646aaa94c51f27e1549e10692ceaa4b53ac1369162aa473cec9208c94aa431aec159540387e61194a0184149d7f3afc1be551f8d362132a8ec7570e12029aa8dc131026a1552a8cc5831c91545e05082db28d15456164824c991712d4645551387be1ca2a88c0f7010945168a28666aa1f0b6c14d550d8d3a0904a435121a02a0e3c890550b8daa518c36555098042410aa82d5072a0a2922a83c62d0c3e291aa82c62317f94f269e480f2aa07099c6db54eb807a53aaa80c273010d53fe01e8082a9fb099ca3354fba14e0962a7cc389037153de9bf8292a9eb130c9fb54f3838605bc88954f1842a181c12c54efa6fe42028b1d16305d953b63018690a9d709b404054e98072020a7c9c0db01de138a6eec4b91f2532fe18383649947377465f8ca2a9cf026404b8d908467177c11947659ac635743b28d60a52700cc0189292a9cb05ac6b254e38f661c42a70c1170121537e2e386330bc9537610a82d704ad536e08a9128a9b33ed40eb81b6a9af01340a854d5a5b210eca69c00f002a42e2a68c239270617a2968c47325a1533e2ae85830aa9533616f825ca997157c41e423380ba08caa64c5d10886185aa63c6c70b1e1fae261847a8aef15dc0be87390fd5531623c8552a98701749b5530589124c1297bc58f25ed53062fb85f11fad219615e8864a97f0a3c1418244a53f06b494f517580c645d2436c0a1013a0ac443654bd8c1240eaa5dc03b024a03fc0be9429010552e60e88830a2df045c03581e722dd52de25683f5087152d609281c102f90a5e14b8293043a1922a59c3d707961af2a58c1d102c137760b8816f1bb952be2e4864aa93f527c3d045bb8abe16eaa56c3a506b139ce1c68e72a957040404254a78b9e4ba21bcc38506f1529625a820722d95286322847ca93f1e2ca4ec30306c9526e183832ea22703fc0f79113010552662268ff8a92b15b4841549382da05ac679549180de01b4a45c68d06954e3e9c786a0a90f0c1c1c7832ea90b01c4037806d0c2e1a341a752e387064b8aa41c8490bd151fe974828b1e5d24d600b8934a8fb0b6c9bf940ea8f318449844d1f8082347a68ec4a71a3924760b5891c9f6f1b547db5477817647f2844c5632111302636d8c089cc7191473142438706090a480c6d112014f9e2ae93e69597158c56553db8ad24f6aa2fc06728bd466e04b919aa2bb0b348ae54738626237aa11c0672845438603290e0a12b070484a530f87124c3a942c111250941e60329078a1eb17dc9ba90f5049945b62fb916d00c151c622b803f0105519e3ad87010102001412552b382de3474228905f02b6004c00192b2a8b3025c8654d139a2641a2976c2f105de03ca47ec8fd0ace2cf247ed46711fa2d4e36985870b7d2cd6369855d28b1240697686c691fb2cf459a85671392240447e9265239e14c417085351686136c5a981df0c564f9c3538b49102e13b43ec8507028e2b42a37c6650d9151b602d8428a8d3046c88e5467a8ce14d45a954678b0e20ec0ff838d165607ac1e087a310321a9c3158b3483fb07f4350546585aa4d8aa31c3a9074e03caa2cc5830b7d3ede1c08fb6a8af0adc15a82ef053537f60578dfca8a3192c647861a9f77027c04e8fbaa89f0274051849ea89710c49418498a89305941a55447895e20a629f8828a87f4cbc70a51e5813e027406b80e123c950c63478348a85f172c20e85e28b1b158c2c6542d8bd617942e58428997f05c40b58cbea8531ce437e5425871207fc95b458da3e615642c681e101e5508625c84e09fff3f047ff44f789e613dc83d541b83be06e27ffc56d1ffe00d2a0cc5cd044e17926fbc0dd1bed501e0ea907aa7f706f40dc813126814fce188907aa7db07640d94fe5806a061c7f253e78afe4bd26efcddf19ca515c65253df89e216c29ecd11f14e14f4e20e84f50a314f3604f80a106f94f1e35a81bc9f77035c0708fbaa6d7028c9b553b986ba0d1a9d4d32f0f552b2e0c48acaa7330b3c16a864aa6f7037414950cf81b6433a99fc5c90bca4cfc9bcc05d0bc54376346821121b94dde0ee813702d14dce0ef907aa5a700bc969536b87fa00d29b4c00b0f8d491e16c829a8813102423d453d8f16203c29e8364a2970b7412c439b824a491c8a5839aa6cf131c2234181830206dc0eb8140a6af06142aa4fff829a061c7ff487d802e3d4c43e5353a65e1a4294dc03b01053d4e94d8cfb1ea63d229a7c44f08b6349a9a4c51b20ad4cfe2e4864f228e) (ReplayFast.packedGroup 6 0xb2c2f890b90f8e0014aa9562d820645d26d7c1d903ce356c6d78d70ab170b1c6ba82bb1ac6342cac555c9ab9217b4a6655c9818658b46b190af2b923572b16c2bb2c4958ae44a96291ace58acad6d5ad1ac158a615f82cd2c5158ae15d82c72c53358c6ba811d097e463ab13c5ed22ed5896a6e8d60ac47130c6b856218f76417c0af561f85a24e0c12e95df1ab9587625283f308c9586e0058158ac3353846b75039aa1240e2b0bc6691add58563358d6290b31d7c3df8858ac2719d46b7561188b2583e22383fb1ad158360e780650652461487d90df0eb200441275185801600348c2560b8132082c0aa94111aba099c8758c84ac130ae416882d31abe359c1058329049e1cac8b456079aea037425584b5096e12c46b78d6b1ae235b4a9f906b0afe411ab02c2b104da280ab01c3bd0f8e1d0c19e910d1aad58060e181c52bff355c1a28d669a17181c6b980df01b6037406b8d0b190a045caf39599ab6e35ba685c6111ad6181c6b980f5007a114c13880850df64464685931d1ac5342e08e8d6f1a16129c2558d6b0c2235d2685c11d1ade00f42f695991a1635aaaccc1191ab603d403180990c2235d416390db0f8e355c0e39598abfb08241618263049557ee08e8d6f094e12a4acc8d6aab17045464281191ab604746b780f501ba562c6af95fb2bf209628add0c122b557ee07a8115190a04746b781191ab6562c6af80dd2bfa35acafd8258abfb04646ad8115190a04746b780f5256557ee07a8115190a04746b781191ab6562cae08d5eabf3307425384a91ad6540c6b8558b813205bc0e182c304c6436ca4b84a90956359cac58d70abef05bcafac1691aad477615d952523ba44e2957c1d1039a071c6ab8d59255e356aaf9cc1d027a1a4401782dd0c1a56ac12f55f18f6a56ac81090131ad617b4303843f08a635caaf7c60f0d2157b66b290d71ab957ae008824aabd3182498d8446abcf01ac08a80f2abcb11442d38d6eabc7071415f87c6abc3026416290faa32f0af41618d63232e3582aefc2631aca0cf46af532388024c8aaeec06f183a53ac0408d5d006e083401f8035080235a2aedcd65067a355aaecc6751ae5575eae8810700d2129404d92771ac653c4abe90fb038a071c6b395d59ae2574e336958aa187430c0fa54f185720aec15e82c11ac2357ca788d74aba31124ae7d4051ad157363368d62ab97044c9a58c852b6609b401e95b4ab9309c401e92caab87085410695c32b8f0e1c15a55c5879a3592ae1c215041a536c15855c1983a086410b9542a2df12cc8b78d70ab7f19b46b755bd84c2561c2fb87bd217a5022addd12f2b730f7c6b255b78cea358aadac103010956ce2288449190a412c6b455b1867a3592ad7ca331ab956b6a6e95ab8672359290fc099243d56a619195a79ac24c5c6ac55a58a46355aad1c66b1ae5568613082671aba3214acfc66d239235ba084c1090596099cacec451191537766b484851bb945be25684a71ada35bc051916eab37355caccc52d1ae1565e0df81eb038607046ab8d59026e153c83d838508695656ac48d64ab2709b46ae558da1ee10faac4d58d1ab606d409b95891ab2358c0e681cb1ae2359c42d95918d8a4d2cac7c66d1ae956360e093771ab1562e3628d74ab134ddc6ac81c10396356c6b3811910b5561e2fb83f1096a1102a4ec78d293955461c580af037955062789540aa87147434855038a4e429a886c0ff22194d5e2b19356893315bc24c5489a912349238cc6950e3151160108446a873017421752dd80ae1a5434b83fd2aa1309e349835d184d3d1e9c493830569385e1ae83489b5f12dc86d4d1b8d260d546364d0180ae550a67dd0c920f2326e009843884cb09947b18f8504c634ba132cc9b04d6099467d4c9b9e9209c46814c919f023c2c7c18e7d1efa340c25492b2991b326c6808c9104d23232680c26b04e636ba64dcdbf2a06326a3b0c76125b933e668d944519e533de86e822c994350e46508cb304ce3882650ce1704d23282355c6ab1a023d1c67b86ab1a023d1c67c5585822e46c2680c6ab04de09c41328d0099ef09a467b558388a2112469f5581803e00cc2164895912a56043168880ab0318ac44a508da036423480a557f8ad6107ca27490b86c2242a44ac8952b02035c00d80e12afe080c04e809f036600a429981509c2f09ac1398e16ab0314d444a53ff87024f324a2c3a524c922564a2862f11293c8605180a127fd3a4e790816f1d25220e30e8453110555fe30e88732afe05cc4624f4784d609cc1388f46aaff0e8cab7557da1ee52daabdc30d279935262f98d48aaf30e2c94050678142027c1869066aaef038c333557581c6038444e83b8aae7035c00d9042aae3028404f83af1e2955be050809f233946f6050809f237946761c0837a9027204c8ce8ceca5e300cc0188316909315ac20f8849131d37fe15a82b71bfe464a8cfc38b233d3a8e2e4803105160c54974923320ce13140c7847a9cdf028405192329b6b10946da4c078b9a089c4c745b78d2a4bc41c1841f017632dca3b84b90b6e301c7518e6f09ea139c08d811d03720acc1ba8690980f107c65b80bb0706301c0c59049037155b62c786c6aacf3064ab38c7caad744ec64e555b88a2115caad556988da1922aadd55b18f1559e2288c78a7431a2435c802b0142006c04e93cd2742))) (q (ReplayFast.packedGroup 6 0xdac6424daf837e078c0ef8daf1aad435608094ea933b07640f181df1ab658d46ab416382c603b460e95291ac9058e81f81628e2f56ac6b3427dab8207a6304825882c7058c6ba8d57190a40940f4827c82c7355c0b180ed133a096412b96210c0e0c8c86a8c8502de356c0ea81db03b235649968d711ace1c5ca5850d59ae649dc6b194e12c25267606d801f208626740f48d56933b083410a8d61042e058c06d8d5b03aa07646ac837f1ace35941b095130562280238bc7270e5e44043df8717040a0854b20471784b251e42f686071ad635cc2598453087d09f66ad81d91ace076c6b881d51ab2058c076827d04ae58841918d7521aa12dc166872d0e2e1e6c08090da84fb356c0ec8d6703aa35640b18217042a35841bf8361133907a6642816301fe05bc13e8d752c4208346ae803d01021bec38187250eea4c646b381e901164e1a98cc1bf2b5936be996910e84fb32140b780ff02c606fcb0a8daf26320004001803d21c2357416082c704fa358cb178d60a63305bc0b18daf01fe06fc98c808100164e1298cd02500c6058c0df80ff1b5e474486c8d59059a077c6b3416381b603b4b1b81632bf24c6412b55f9abf2576ab1bd5f91aae036c0769637190a410c00f95b104ad58deafc8d5701da40946ba8d652c720cf451955f981da57e4191903f190a058c812816f00fe35d46ad963903aa076c106937d265a35c4a3c85ed1ad652c42599636abf3036c0768257003e0834afc9043190a4094b1c8d74abf303b412b801f01b6410c0b155ada21e077c996503f81b602421f0c4b51ae9058e0df80ed190a058c9be8259271209746ae96391ac20c8c13695df1aea02641638d631aae3594b1e833924ea0f846b78d5b2bf2040c0ea932d21c1058e81f8d73190a018c0df80ed0bda181c3048d751ad612d4ad68d5703c607740eb8d671ab2356c166809701fe4ad438a8d692202058c12b94dd040a59066618d60ac7f0bdc6b1416381ce038460e82532bbe0d0c0b193231ab956b681f8d730c0e35d43048d6b096a3214ad68c8501b603b412b820d1aba09b46b182fb2c7b32146b2826d1ac60f7c1e683e11ab556b66b58d750bda06fc191815f0e5e1efc21f844100fa003c00990e1059a0b1cad68d66a07f321406d80ed04e209cc6ae8d651ac628cc19e83391aae07a481f8d5aac4303b412c86071ae651e46b58257064617b40df80db2c7a3214229963f1ae212ccad88d572c4210fab1fc1e503ce076c6ab81e91ab558f68219405009e179c4d156399aba09c413693879ae64e1c6b156378e5e1efc21f55558fda1eea812d555204a356aaaac0ed183a05bc6ab8d652aaa357ca94c33d2a515556b0a816f1aae14946b580ff037e018c0f18d67059a07746ac809721f61d6487b963719be110403f9554ac6f17dc8ae502583ae40946ab5615896a12dca81cd6b266b14846b8515d8a4a35aa86dd15d1ac540960b78d5b1aca03bc06d80ed2082358c33691671add36be19180db01da095ca6e820d1ac2357404c82c7204a36bc98c8c84a04b0c8ca6e8d61058e02640768257041a357400f825d01b6410c64281e921b635cc25a86091ad50f860f48d73190a03fc6b381bf01de036c0768063183a4cd41918a3304ae537412e8d651aba007c0198219042e35842f686090c0e09b43488d6b1aea358c25a95e1256a1bfc6b494ff08a235bc286927507b210a41f0902509cd4cd60f48d73190a03fc6b380ed183a09f46ae826d1ac64e1c6ba82cd266a35ac304825927123584a8180991ae212dc6d4538781b603b4303925905f64e24ae35335837e0b3425a90791b5202640078d61088217b49c4427d83d235cc64280ff01da08349fe937d1ad617b43038d75096a4ad49938d6883d3321407f8d67037e03b407380e1183a07a46ba961504fa09c46ae8d65041a28cc9c19639066a0c8c2f6860d1ad61a4422996371ae207846ac932d22fa4e1c397905f1ad21efc3809323010614040038801087635bc256933484fb58540f48d75190a03fc6b381bf01da018cb1e8323215e357401e94cd04ae53740408611040a358437d86ff1ad60b14af09119096635c40f0827d1ab158f664280ff037e58f46ae803d22b60202b1ec1e91aea321407f8d672c7235ac2299637010e35c437d81e10e4a58d68be8d58ac2b32146b381bf01da358c15f9525064646eaa92cc851ace0ef415f80ff26d328cca928d5c83d307a4b0a50eda9d635720f4cc8501fe07a46ac81e11ae212dcb1a8d67037e03b407380e100c6307487682711aba35941068a332c6e4e0c19183351ad6183c348813f264635a48af938726d21bea876cd71096e43b419190af1aba436cb1dd4dd01323582876cd6701fe06fc876879b22b946ee07f83bd04e646ec1cc563981da18449be563781fe06fc06d80ed08a612cc47982bf058a358c6b09633853a0bda0f4d635037e321404b81e91ad617bc25a84530dce1c5c138820d1ab907a60f5815302ee07a460e9503025258d40768c850e2e12ac2588d6f1ada58cc20181bf01da039c44a8c85183a28cc19193871ad2017481e936b265e183c70a47178252025c0df80ed0e2d58d607780db01da039c64280c3058e0b341608d611ace358c10a899903c6077c6ad8d571ab205bcb1796339aba00f413891d12c630c8c12b562fa15e0eb49ad555380c6) (q (ReplayFast.packedGroup 6 0x3d406b8d6305be058c039816f023e359419c8d672c520ef48dd83991ae61e5c30386ff26fa43b2a94c16f0386000c8a05513858a3582a6ac1cf0dfe019486d95e11ac21bec3da800b00261f1c16482bf1abe358c93b8c85271217b430888011ad5456e0e7816f28ae456ca55d0db183a020c228845b1ad635cc11c9542a8af073c03290db0002001c001803d02b2357439790e727061efc2f688011ad618446ba932d89560b3487d48899ace074c0e28d711ab6046444452a980ce358404c8d670df61bfc3e38d111ae23594444cd67039e355c0e58d59026e07146ad81632b120f7c19b8203032e0ddc444424d859e0932929c26729554726add8d5a811b13240b182d52bce006c04651798bda17cc8bc8d72a23b0b5488e507984c247246ae47b98f72074c0e38d671ab6571492947b988a2436c25a8069058e02648d587c70e3a417c37d87bf20f21ee42fb8d5f270625746ae8323007a0214b0f8d57193652c23dcc099058e12d403490db0f7141e603490db0e3a1efcb13503f85a20bdc17d84a709860a046b6917b0f7a1fbc81f8d61058e195a81fc2d1098635b48bd87b7220240fc3df870508a20e1c86d829d29ba08546ae949b28ae00f41ce80851ace577c1668d57039e33f281fd38904b235841028cb5858e09fa140c5ed0502357c16882fb05ee0e1c7a34281a07e321425390db00d2058c2fb8d7509960b543628d670f32464c0798d61013e082c1408d588f330b240368d57039e0ca46b28cb52886356c1dd816f07321e5c3cc90e72c3646aa81fc16306d6356cab995d71ada130c8c795e71abe0b542fb8d74a04b358c6d7cd7310bf19ac6ba43d9a0f210e2123c6c51acd063685e884482c70f64123818d1ade436c81f8d6b02c6357c077845708b635a46b9903b0a4217b430285251ae235d46ab86e1204a0b2cb0694591ace077c6ac4247831a35bc12384a91ae240fc389c5211ad5091e1ec932d1ab606346b790db02c6357c12380970002002c6ac81dd03be355c6b3816f10be4aa2123c18d1ade436c12381631abe06fca6a8d7304d636bc38954d5a07e35aca6a8d750c0a54268bc8d64a9ab06346b790db207e35ac0b18d5f00ce06fc81282cb21f61bfc04180032192544a996c18d1ade436c12381631abe06fc1b581d703aa07646428d571ab24cb46b3809705920ca438990e104ce35948128d63196a35d286dc103020e436a8afc36b1ab5091e2f68247190a40fc6b580ef01b6542422342478bda40fc6b581631abe019c0df80ef048e111c21883ef07f635b46b4809b007e267687d88698f5e1052123c1631abe0b24123823f1ace457c434899ca53300fc6b4503f82c6357c81f8d5703c6359c16481bf03ba356404b818d1ade075c6ad810703ca35c403384a723561fb4926c59b0af54486224923ca07f06346b7903f1ab6129c08392b307b140fe0c68d6f094e058c6af836b03aa07646428d591ace040c41146e189661b846b5418d831a0f6681f8c84831b0f646b381d903c6077c6ad8d57265a06343b7d05f02b506360c68d7307b2359c0f38d7122be077c0ec8d5b01fe1dbc6b586e11ab2025c0b18d5f00ce06fc38091651aba44848d546e1896e12bc6ba86e11ad944860b18d5f01da0b0c15e91208edf0f646b381df1ab2025c0ec8d5b01fe079c6b881e31aae4cb48af81631abe06fc07684b3100e4bec865905f1ac60b0c3808d6122ca09346ae46e1880612521ecc6e11aae075c6ad80ff03ba356404b81e51ae2058c6af82c900ce06fc60e8d650a4a35ac25987c70ede0f646b1826701150f6607780db09ce03b41ec8df88dc303bc06d86e102de1e6e8b38d5a8dc3058c6af8329037e057c0b18d5f06520b240df80ed0e5a1e6c85e86e104ce358c93a83bb07311b860b18d5f065206fc07694970dc242dc0808d5d224335846b1824d853a4a620c6c18d01fe356c07780db22cd063612681631abe09ac0df818d1ad617cc22994d51b5f0b246b3915f1b5e21a68608086831b058c6af826b10d235c412681bf031a35b404d912122be359c6888759249a544e2928d56a49b0b2419482490022437a8afc1d903c6356c0b78d56a24306346b6809b02c6357c13588691ae209340df80e701c23074aa98d752242457c8b280811ad2357401b800507f640f428e85ed0c161a4485c94111f820b0c6b1935b1ac1448604d81631abe019c0df80ef01b61bec38086ff0e4a1cdc9b787491a220b0c15e8d6703b2078c0ef899d1ab6355c6ac84e7265a14fc2cc817f224207d20c6c40302c6357c13588690c3a03bc0768c1d086217b49268d69007e116404286fb21a643f46b0938720d64dc427c818d28f34dfc14d53878b9e191430a524d81de036c867424d82c6357c13580ef01b603144348d71095e35b412684591ad2433e24284e2849b58546ba80c510d235c42598d6b049a1bec2578d6d0806021401b803f1ad2121498990ce90d3058c6af81bf03ca079c0ed8d5710d2359a126d0d30e6e1c9406981631abe4e1c2f690fd049609346b08205002249346ab83291ace07640ad8d5aa49b06fc07780ed03ba07946ac8d71095e35b420186450536120c1af924ca70f1c9406281631abe06fca3c8d67270e35c40f281db1aae21a64348d5aa8f307640f181df1ab6355c996815aa70f12bc2188d6ca633041408090db9ab6) (ReplayFast.packedGroup 6 0x1846ba82e1026e0b6c6ac8d671ac20b7c6af820b2202330a3b5c26713f115e619280611aea0b7c6af81371ab20b846b382db1ac20d8410580cd26e101861fc8325026e356404b813b0272033460e85791ac60b3c1688d611abe1dac3ab80610bda43f493b8c851aca09ac6b9882520b635aa412cd5f00ce058c25a871521b603fc1bfcd6f1ab601e61ef910680c31dac3ab83250af2358c1688d5f00ce04dc6ac82d31ace0b3c6b08361041604e41bf83f9012e03346bd8715104a35ac2fb806124ee321403c89ce904b0c942bc8d63026e0b4c09c865320da1b3a3b5c1371ab20c942bc8d6305a6359c1678d6106c20b446af820b019a4a522bcc13b027200bc60e85791abe1dac6b595ef02ca096a3b5c5791abe4c643b58c85005e04e409d88251aca04dc6ac813902760334017833d1a16096a412cc1d04e635cc6b2833d29da096a3b5c32501ba497a2bcd5a12632148c6b884b70af1055698c85f702aa567c6ae457987f2019c09b8d59012e033487d90f70e3642f42928d6b0bee50cc03043f9826e35640e68842864b45741928d7507f200a401181630ed603cc07a85791abe04dc6ac8097019a17dc25a88251ab6070496c9434904b03d41b5934b2b66322c64243258052008c0b1876b01e603d41928d670af2357c03381371ab2025c09d8139019a00c460e86c50d2235c40e688251ada12bc29f95df23550fe6014876b0af2357c09d8139006230748af8d7307f241746b543f98052008c0b1876b01e603d41928d670af2357c03381371ab2025c06683f91aea17dcad084b51ac633246ad81c10fdb1c6c3f7865687f300c409b813902761dac014802302c603cc60e85791abe457c6b993a507f203d41928d6700ce356404b80cd0d221b146b881cd23561fb44148d6d104b19044124829839a14fc2be476b8ed60c946b3816321b635bc4148c85020203fc6b18d5b07a6441a414d0db2c3120069458d648ed70c946b3876b1aca0cecac4476b8946037c1928d670af2357c03381371ab2025c066801d0e3643ec38e90bd21ee1f3c3b58d751052130425c8d6b1ade17dc400801500c256846b195c505f5200606f880113f3410c6424829826e35642bc88291abd210e2918d70905335b42518097019a019c38e87cf105214fc6b884c7108635aa414c4a308cd1dae25184c9099613146b58d71105235b2192c5791abe019c09b8d59012e03340e5832506561dac25184c90996131438e8d6b1ae235b43e788288ed70c9409b8d59071a15e46af813b027200a40178c1d0ed617b49d28d7322be27e4066820b06c243f49b8c757252b440489c515f82c609a41358d632bce32123b5c031064a0cac09b8d59012e03340e585791abe019c09c813b07f21c6c3b6838d005e1dac14a8d611e97082c661476b80ce307434886430ed527e66b095f905292096241847d0ac215523b5cf4b1ac10fe660e83f91ae212bc6b686eda6e21a421fccc1d0a5a35ac1fc84ad1ad90fe633383f78c821a42195c0230052058c07a90db01e612fc6b74325826e35642bc8d5f004600a40b18d75064a03d486d80f31ade12ec25e84b91ad635c46b6853f26ea555441243259aea04dc6ac81cb0af2357c0338097019a1dac6bd871b21f642f487b85251ad617dcac38cdf088235a400a83f907ee42e4127832b064a50146b286ed190a2054229807f0d4235cc35689f88ed735d409b8d5903960e342bc8d5f00ce04ec09c80cd005e307434885cf052a358410583610ed644e26bdc139026e12dc25a8d7120da35aa3b5c097019a04843b591010e7a1c540bf84b5096214ec6b5906b1ad90a5614d940d052915e6ad885789a1730742348d75096a17b404b86910c0635cc22995950dcd18366b7934b023a045c6ad8d63190a05bc2299500868b00bc12c40cd819a183438b8311068a307416682c51aea35843218e148c1b033415c8579805e095a1a2c0cd057200bc12b80cd068a35d41668716868b033415c8121005e15e425f84c9099613146b78d6b1ae235b4306825f06461d041a28d5729624184a5b4345805e033415c860d04be307409b813b068a359ca3e95128e831144ae88c848c1b198c2bcc0cd0572008c014802f02c603cc2bc829b1ac20b146b382591a1657b22bcc0290572008c0668031003a00bc60e8fc109fa0964234c60d0d210da6a06846906fd033606182b9024200c400e80230052058c6af82cb05920af41618d751ace358c6b091971ade033466495e71ab632142bc835f1f820dcc1b48d590e821d3c6ae86c50cce00f41318d710b3635ec09d85011aae120c0b78d6d22ca50a46764d7b81a6307494a8d6b08a235ea3a0cd5f058635842bc80310052008c00e82cb1aea00bc60e86431c3515e66af82bd1ac6058c01482b9019a0b246b3802301e60b0c6b082cb1aea00bc60e829b2102190c17892c3077103366af82cb1aea13146b684c91ad60fd42658d710046465c6b782c31ac20af46b182c91ace034c06780cd01920ae4090802f0cbe0a5414d829d06be0dcc6ae8d59040e14fc676873b0e821b943ce803d0af232142cd915ea32f0b2c6ba8163097e465aafcc6430d21577e3f6857ca6e313143209370ab83074cac4833b1acd56b625584b5096235bc6b58d6d01462022aa9c6c7278f1acc9e351bb85aa03cc17d84cb248543b66ad81c30646)))) (q (q (ReplayFast.packedGroup 6 0xc42be853b0a7e35b4322848287f301846ab812b1abe05fc1948d6702aa35d43958d6b09660c963628d7082ff358c09d812b1abe1cac6b580611aae008c014816302fe359c19284a3094e45bc079934b190a200c6ad43259ac64c64374417f82764c640958d5f00c2355c411872b1ad601846ab80230052058c25184a701e635bc08b934b190a37946ad413ba63205546ba812b1abe01846ab81c90e5635ac090803101e20b8416d8d671ac20ca41b0813b0dd205fc256853b1ada198424141558256357c0308d570392025c3958d6b019a17dc25a832507f2358c98c81550c1a32141948f4b1acd0fe6192872b1ad604ac6af85f700c2355c16796091ac10c963958d6b0256357c2fb80611aae0484011802902c60fe43f780f521b64c6419280f31ade358c19484bd0972359c6b28d711ada0f3490288128fdf01846ab812b1abe1cac6b584b50392033404b80650e361fbc2fb86568ddb45ec6b6460d8e561bb46b543f98e5635ac25a812b1abe17dc0308d570392025c06681210646437c192c72b1ad601846ab8121004600a40b180f521b603cc6b784bd097235c46838d6c825700bc3068325263204ac6b1432582ee1834192802f07f21ba2192c72b1ad6018401784b51aea0b7c192825e8c1b00bc30682dd0c2756ac12b460d80c200bc30690db263235bc6b190c705a2538493a8311069232141ef80ff1ab518362f68d670c1a35cc30186070c261cac6b58d750ddb12d4374c0611aae025c0e48121019a437a309c72b1ad635d425a80611aae072404b8065019a0484018802f06461bb46b1931904ae537438a871d01e2358439c87bf06c205fc29d864b090635b41fa84408c1b05dc3958d6b00c2355c011802902c6187430982df06561ba425184a701e635bc9a5860d023a045c6ad86fb1ac63214392917d02de0c8ca9246e980c21cac0bb861d0c260b7c1958d570392025c03280cd2356417c37491688c27470c309868b02811cfe25d8d6e8e5701846ab873f00c2355c3958d0b1abe35941948d6719da321465889cf0bda0c8c03280cd00620074011802902c630747a58d7b1ac620241e68d6f0772436c7e08e0b04d635cc30086050d2235d409f8d59012e1fb2705c0310052008c00e80611aae1cac1948d67019a273c2f68cb119da32147a5832302c635946bd8d63079a0ee47e088091ade436c90f8d61262e382a6bdc0611aae1cac6b283291ace33b464289cf0bda0334090931904ce35ec1e78d5b02de479ca334d7b939e409430580cd196217b46768c8500c2355c39583291ace3d2c1918031003a008c014802f02c630746bd5025819a4c6465889cf0bda33b46428267243e35840308d570e560ca46b38f4b1aea19ac6b989cf0c0235d43958323006200740118029005e058c60e866d1ade13f470d83b929de0a6c8e7906509be121c95d4f4b85a60b646b18d612632099c90f4d0b939e1cac191802f0c221824863902499db00740474cb199da32c46b34ced939e1cac19180611aae00bc1948d5f0c225374b038256996332c464284a3139e008c014816319da03cc99b82e12c0d33b608b85211ade12a46b84cb1939e1cac19180611aae00c400e8023005200bc0b18c1d1a1633b40b796151aca356c6ba8cb10c16357c1948d6705c20f3c6bdce1b0771342e25189cf0e560c8c0308d57005200bc0b18d0b01ba35ec6b9827304d6358c8c78d5e9af718243028d5f1aea0ca413384ab1ace358c4008d6e9a17058c12b8d5f04d6099c6b98d630c0a56b46ba4ced818a03444e785ed00c2355c0668121221e417ca338d5f0c2258546ba4cc39ace4cdc6b049f980c2355c011802902c627e24e7c031139e111a4fcd241023a359c8c783291abd273e395832300c2355c0668121003a00bc07880df0946131c26084bb04be35c46b68d6f1abe074404d90db0652359c6b290c92086216c642816f1ab51cae0308d57019a048439584a3098e130425d8d711ada35bc0e8809b21b6437a395c01d139e35bc395903719091cae3958d63139e35bc01884fd088e01846ab81210a4235c40e8816120be27e40b78d5b2696459a4fcd3190bda01846ab80cd183a53f46af95ef0c2204f46ba8d59096e5162395c9cf1ade00c422380230052058c395811d101244748c99606939f4cd486d8031088e17b427e80611aae03340908c1d03a212a486f8097230a35646af813d2bdd20a6a5e8d728ed71dac042482584ce494c3b5c00504911cfe0e893348e5701846ab812100621cfc16882d3059e357c6b38d61088e17b49f2872b10891cfe0308d57019a048401880230052058c60e80f31012579c07a81191ade32146ad816f03860564870905f012e00043808d59010604f409f845b20ba35ca376c2d10dd300bcb184437819a048401790df07f30c8c12d43258622382a09dc73f0eda3d2a030c0cd024200c460e8137027204ec6ac8097064a0fe40308d7505aa0b8416d82df1ac6359c6b08d5f26320d8403384371ad614b46b886ed1ada33b425786e8886f0c940308d7505be357c16d8d61041604dc6ac82e11ace0d841fc8121086e05fc39f85798eda330a21bc01d064a03740308d7505be357c16a8d630ed60b6c6b08579041603341259043190a019c98c83f9026e356404b853b104a1bf438a84ad094e10dc6b68d6f24a640d494c4825864a) (q (ReplayFast.packedGroup 6 0x9f43348d728e2f1cb40b193c08dc3058c396918e82c335943708d63058a02643f780ff06460cf438b8d571ade36a408e82d102c6128cad6918f02c235d2370c2c504f602643f7960101fe01bc031806105c6204c139826d1aca35cc6ae833d2c0608346ab84a3106a273c04186e11ad2017443b49cf894601bc0308037007e35a443bd36b297a35b42568d6a906b0ef441a46e1889a1b84a8148358e021d2488648138fde58041918d6326320184ad58d67077a204c6b2833d066a355caee95292709204e6b38d61013e356478a836110ed1fbe0b795da8e5b257408c8d5b023a35bc395cd650e2f0c8c19e8339066a355c8ad8d668dd30c8c0b446138b9217a2306cd61038a57822d2c09b1ad915ee374816887ef15ec08b8c8507ee358c6b98d65086e16946af8267057a356c98c806102c6307430685ed0c0a17fc6b586ad0c7e184c36f844d1ad217846ae82070496434c37d94eb02de57dc6ab86e9866e4ce2309c6e11ae20314ad2460daa1235ca2d2c0dd0c0e097419e90ed1aad15ee25f8d7302c615ec1fb8d63057a35cc2d28d65086e356c98c84bf0d5a139c31e85a70bda18146b88d6b0dc2071c09d45a5897e058c2778d5f04ce41e4642457b9abe13be16f8607278110de08d84bf22cd0fe61fd849487ef12fc60e811d05aa0d142778d64868b138c2b384e68657321403cc0ff1ab64c646b190db1ade058c03c8d6484bf0b4430942478f6a52da0c6d07b1ab105560e3936e8257047488e40c59ab632140b781550256358c1fc80711ad612b46b680c501a601bc6af8d6501b2128c60e8329230e357441a92670b4a121c272415582c2058c0aa82d523490586030802b003600b405188951ada35cc2568d6b0c0a4162095c06f0256357a0aacd5b190a358c06684a302c603cc0958d5f0d8a43b46b383bd190a03340b780c501a64da2095cde5048d033616f82e11abe37946b34061983a00c43958d6b0256356409e813f00c2128c25a84b3095a35d46b88d6d0a9e0fdc2414061825635640308d57019a0484011802902c615ec6b88161031a35d40aa84cb01e6097c6b7934b235a045c6ad8d63190a05bc3d2425f84be0cac6ad425f8e5635acad9818d1aea15ec6b8825f06d632140308d57019a01940b0860d02aa48540e7824684bf06346ba825f1abe15ec6b8802300520cac6ad836b28ca32141338d62865705842bd8d710c1a1cac6b580611aae007495986e8831b15ec6b881610c1a04ac6ac872b1ad601846ab801d004606346b191ad1ade0cac6ad92b3208a3212195c1610af635c40c68d6300c2355c12f8d5f0c1a03343958d6b0bee0caa0c6c72b1ad6097c6af85f70af635c40b0860d00c2355c06680230052568409d81c31ab60dac9628c85021235ba0b0c25f1abe1cac6b580611aae03341a28161086e35d42fb960d1ace0b4c16c8d631ac2568433690fd1ade1d7c3df93752b0e35b481a8d6882c303c412f8d5f0af635c43958d6b00c2355c09080c121b64c646b78d6313f20b5416781611aea358439685f7031910de12f8d5f00c2355c066812105c20b6c6b38d61039e0ca48d1434584be357c2bd8d71025635640308d57019a04842a78d6d01360d1421b8d7505c2359c0e79182886f04ac6ac857b1ae2153c6b6853b04be357c3958d6b0bee46521a2c0f10af635c40308d570242030486d93191ade358c4fc81610e4e1f2421b425f8e2e356c1b58c85068a17b40308d5700ca097c1688d632632033416b8d6101320b746b381cf21f643dc0958d59027e04f43958d6b183a10fc22987ee8e2f097c16b8d61013203341688d63263201846ab806505ba359c0e790fb21ce048400e815b0dd3023c6424437825635643958d6b0a76153c65d8d6c868b097c1688d63263201846ab82dd1ace073c16b8d61013210da12fc57b1ae204ac6ac813f027a01846ab80cd024200bc60e860d068a35d4234815504be0c8c86f81cf2be6359a1a2c6e90e5635ac0308d57024200bc4098c8508a20d142f6843f0f76417c12b832327ca1c5a409d2772b991fbe34886031ae51ba62bd8d710c1a01846ab80230052058c6b792c5097a356c07981c3022e32140b7857b1ae204ac6ac872b1ad601846ab80cd02424324479809b089a35b46b4854f20691836011802902c603d486d80f3097a35ba2bece67262d15ee030872b0ae204ac6ac813f0a5d0fe64008d66865758346b38d65079a44ba0aac12b1ab200c40178099013635840aa8d6c831f1914a87417f8bee568409d4155898a191414d818f090504ee96c94d3088104ae09581551aea01846ab80970e5635ac06680230052058c16a832b027603ccaf38119023a32146ad8d6f02de129c865413b82aa35d40308d570392025c3958d6b00ca033425184c5097e1c746b68d6f0f7e04ea095c1551aea01846ab81c9012e1cac6b58065019a358c98c83f90e3a1efc09584c5097e35b46b7813b87ea1d0421c412b9ac64c640308d570392033404b806507f21c743ce8715220204ac6af817f1aca0ca46b38323027605546ba86c51ae218346b0812b1abe082c0308d5702aa35d40e480cd0062058c60e86c10afa15ec29d853f1ada11ec89c835f07720f3c1e38d5b0d7a166c2438d6e8c1b01846ab81551aea358c0bf812b1abe0ca46b386c51ae24c640e480cd012e01941fc871d0f3a) (ReplayFast.packedGroup 6 0x43dc3ac843b1036001c19195f7010503ae6b580f10dc20bec8c484a3048e01e40468c850d76357cadc8d5b01fe03ac6b787411aea132c26286ed1ae235b487b809b1a221ee6ae28d668e83023464282cb0e9e098c6ae8d65053a0f346b088890f7233f43a040eb811a3214adc8d5b01fe128c07880eb01ca018c0b183f7234a12e48cb8d751ae235b40e3809b21e11d3e0468c8521b65672376c08d190a0fdc26286ed1add1aee8c486bb00f2091c25180f11ae63d1c3038d750e9e35bc42c880923912166a6e90af056920260468c8501fe1fbc95a8d69092215a426f474f80f203c46b9808d190a40fc6b887b91ac25374add873f8e56356a1bfcc1d06fd1b860788c1d05f60dfe9018d6485031144ada41f383e6359a123c2471abe17b414087291aea17dc6b5843106fe35bc665903d09760d1424f4445abee356a1bfc2810e5235d41238d5f0bee35ac2f684311ada0234642837f1ad240ec07882fa86ff12c401f845728050a062f680791ae60a0492c82f705a6325431e428180f2091c6af82ef088a35bc2f68d730c7a0dfc6b582812b8a3a521e1c263040e00f41e195b486ff01e46b985ed0c7a058c1bf84c7203a13246ba437f80e20dfc07944458bda058c1fb8d750bee35ac25d880906ff00b422342478bda0b449c19389048e35bc93a95c705ed091e2f680791ae64e246b08163048e35d416893c1088a35ac0468c850f720a046b8424785a24f04072895d00de46ea03cc08d190a225403c85ed10b20dfc6af86e1270625dc6ae803d088a35ac2f784531aea021426286fb048e35b2222c2d1011a321438b873e86ff01e444a81630be217cc6ba8d6b06570b548934079811a3214195806f1abe09ac4468d65065601e4074914c80f30234642806f1abe09ac0388d6b00da01e46ab861d00c2058c6b394850592073c6589497094e57dc1bf8d64865722540468c8500c2058c60e874f065609ac1388d5f1aba35948c782d1215e083486b84a3066a01e49918d69088a35ac95a87ef2082356a222c4c70d9d0cae3a78d75112a187404681631a1611146af861919da464c0798d6106560b4c04c90fd1ace1d6429096151a2235c2222cd0b0e9e225430e808d190a058c8c784a3088a35ac8e18da91ade12e425e962b1ada35c46f290af1aba01e46bd4de5811a321404d8453102601e43734da9811a3214229889500c2307486d8d7b1aba08349918d690ed600fc3df87052b69342e44a808d190a058c6858d5f0dc20b449c18d5d12ee35ec6b588090e2e35ba6bdc08d190a114c01e84a3258d342e3a78d75011a32140b182cb19da464c6b0832b21fa434c37d8d0b1ad612d46584d0b811a3214b08808d190a021401f960e99db0b2c44a808d190a058c07884a312ee32c46b588092c2d32c622986de92ef0234195474f912a0234642816302560b546b780f321b6128c26484c5099635ac6b68d7122f6026c3de90f7217a198c42c92cb007a35749c18d5f1a2243f46b38d610cbe4d6c638837306de1d3a42cc08d190a09ac1388d5f270635720f9c3d31ab5023642c85ed1a1602346588d62811b342c42c85ed011a35ac4bb8d7503e635cc44a806b02c633b46b784bf215603cc6b482df05b6112c1f88d5f1ac209a490790fc99db07ccaec485983e635cc676808d1ad607cc6b98d7b1abe17cc4bb8d75112a01ac0b18cb11ac619d41348d6f097e42ac0798d6905b6112c6b0885921f932c60468d6b12ee35d40f98d73112a0dac6ad806b02c604ac16a8cb11ade03cc6b690db094e113c26583f51ae210ec2dec59b0b7935ee4bb8d7503e635cc44a806b02c60b7c9848d0b01e612fc6b795c30cea58fa685c1f31ae633b608a81172b3102360f98d7312ee35d40468d6319da045cb094ced92ee35d40468d63099207cc6b9889506d6356c035816301e60ae416f82db05c2357c6b08d6704d2082c67685ed04961d643b9808a99db25dc6ba808d1ac607cc6b98ced2c25341e821931b288933b608b903893f3358c6ae887f859e58ca3a0d6231ad907ce4bb8d7503e635ac24a8021011d07ce4bb8d7524ee358ca7894e11ade436c1b58d5b03e6355c0e18065094e27e4a729405222e35a46ae844910fe43ec87b87410ed645e46af487f813221fc6b082611abe181c9c449f986d6356c0f98d5729c235bc86d92771ac653c425381c313f2574467d49f9a4ee358ca7881f31aae53846b784a706d6356c0e190db001e57441ec4977a4ee358ca7095be83e758641b58d5b00c2058c60e81f3038e07140e08d711ace35642968d6b2bae35b426195970a9e11ec83d837127d107ce4218525095207cc6b192ad1ad227e46b5844907e225dc21c4cb1898a0b54af341f380c2058c60e81f31ad635940488169011e037c2958337004241720f9c1f32b9d27e61b58d5b0b36210a0f9c4a706d6356c86d844907e2148c6b8859b1aca0dac6ad80612236359c21c83bd0f761d240f9476b894e11248f84741894e0244a02808f01ba35a400f844907e209642f6843a8dd335ac6af82bd00d2436c251866d1aea13142658d6d1ae2026c1fa87410f9a01840b181c703a2356c6ab836b190a52dc3de87bf217a1c14374876a939f071c6ad48779aea13146b684cb1ae21d041fa809b00d2436c25182151ac20aec3e68835a55e204e0e881d32bfd1c5e38b84c91aea))) (q (ReplayFast.packedGroup 6 0x358487e875f21a61efc37d843d000e494a128c1091ade01e40758d5f057a023464282672632355c6b282510bda09f46ba83f7112a114c65884b31ae203142d782a71ace413c1e7948c854f099c19495150eb6434c82f86fb27ca000c929427d80f203ac6af82bd263209f2128c07901d6357c15e931904a235d413ec4b502fd09466ab81091ade01e40758d5f057a0234642826707ee12fc2f984531072219489e91151ada35c406285af10a6358487e90d30df64af4123cd69090a1382084c43300f203ac6af82bd011a3214133931902c604243748451094e35d41238d6101420b6c079806d1aae0944416824c84a3073c13e8d66848f03ac6af808d190a01e413381091aea10cc37482471ace0b84128827d1aae49bc04f8d59039a0c9213ec1d1064909460758d5f0132129c0468c8508a201e415e8267263209360319214848f03ac6af820b0132129c0468c8508a201e415e82672632018c90a84a7011a3214228807901d6357c15e826702c209243af90d30df6494c003928c82c3073c3cc40eb80f203ac16f8d752b7e03ac16f8d7500f2568c60e81611ad618249418407214623646b2416181d60b5c0b082dd1ace03c403c931905c609341238765077a1e6a126c08d190a09b46ae8247841a4c9a0b0c08d190a35a4226824701d60b5c03c82e302c222dcb028d5c82c3023464280eb05ae358416e8d6701e205846ad8d650d5a16e441b84e0848f03ac16f8d75096a0b5c6b0809905ba359c15c80f100f24c640468c850bda180c128824d1ada433c6b4803f07e2113412392c8849b35d46b0809905c60234642846107ea19441238a35089a35a499382b11421091e2f684b526320234642806300c2058c60e826d1aba35949938d69089a10ec87b857b21f6073c6ab40eb80de01e498c808d190a018c0b180eb1ade43a46b6809b049a35ac12384ad07ea09cc13683f71aba35946ba937d21ae28cc19e82c10bda359c6ab81cf0dd509360758d6f00de058c25d80f3005a22546b986092505091e0758d6f00de058c1238d71097a03cc25e808d190a139caf28880848f03ac6b78079011a32140308163048e114c1fb8d75049a0fd425682c12632026c0468c8500c61c743e78464848f12b404d80eb1ade01bc03c9319011a321412383f71aea0b0441a86e722ea17b401e937d1ab9093640981d12be9091e03c808d190a058c44a80f3097e35d42f782c1227a0d146b240eb80f20b8c07595b71ae503ae03c80eb03e7181cac740eb84fa35ac03c82e302c6573412c8877278101e60468c851ac601e46b980eb03e635bc1238d5f05a2182438b424783e635bc6b180eb00e2058c1538247095612946ba8d6d05aa028c079424786fe0a9c1268d61058602640468c851aca07cc6b790db1ac603ac038824700c6058c87d8759108a0c8c2778d7505aa1ca40798173079a55ba277cd63048e09346b082c303e635bc86d808d190a018c1bf80990fd90dfe1268d651ac6491444442a7849a358410582c3011a32146b281f31ade436c6b180eb00c6128c26384c91ae235d41538345ab8207446ab42a781321c6c3b68cb4849b0234642824d04c627e2126c1f31ade436c6b180eb00e2091c0b18d65054e464c12684a3098e13042648d5d1ae235b46ba82070136502416590bd06fe42e2153cd6503e635bc86d8d6301d601c412380791ae60234642806302c6358404c82c321fa1d6485e8345054e03cc25184c70e3635c41bfd5c127d6355a153c0a3054e223a1a2cd610132436c0468c8500c60b541698d751ace222499642a78c0218143288890849b21fc6b141f39ac6058c03c8d7301d612ec1268d5f03e601c48c98d610416139c1a283f71aea091c1538757220232d2153c2f5011a3214afe88451aba0c8c15391f91ac909361688609278107ce07584bb06fd03ae07581f3049a0dfe1a2837e849b1d3c0f980eb1ad6023464284ef1ada433c6b4844d1ad601e407581f309de35b48678d6907e20fdc6ba84b5048e023464280630876093487b88010d760bec6b38d5b059e03fc30646bb83e603ac0468c85183a098c17a8d5d054e16b427344ef83e603ac0468c8509de03fc3cd424d896a45b4a52820b1aba09346b044ef813601e40f983f71aea0b2c6b584b5011a3214031880105f6359416788891ac21c6c10591d683e703ac6b5824702c635bc35d8d6d09de35840509193231e357c376806d1aae023464281f319fa0b243dc41f38386073c0f944ef9ad6091c0468c851ade1aec6b6917b0f7a42f43a084ef1abe0b0c42286e119fa1e6619195951aad13be3a0827b1ad6091c0468c851ade1aec6b6917b0f6e1f2407580791ae6058c037823905a24f24277918f0ca24c2c6ba809f058e32ec6ac8cfd02f2245a3a0c6bb1ada35ac6b787410e9f44a46af4741848e0234642917b0f6e44041058729196a35d235dcd6b1ade129c0468c8508a2436c075824700c61aec3768d6105f635941698d6711125634af046ed82c6510c8c946bb81d6058c051918f1abe35ac25390db048e023464280630d7635d416a80f3004a01b46ab86e11ac2191414d83a30f32359a370c4a7011a321486d806304f635941e68d6711120ca4af0875910891aee253808d190a114486d824700c601840b182cb0e9e098c6ae8d6507be0f346ad8d67038a21fc6b092a92bc2) (q (ReplayFast.packedGroup 6 0x35a40f981b50df6434c1238a331abd091e194824883e701e406e808d190a099c12b8d5e836b01e407a808d190a01840b1827d01024d2c222413b802a001c6ab8d67011a3214136813b1abe0ca443a413bac7600560038d571ace073c03c80f501b202346428061064600546af81b50132026c0058d611ada08540f98d692986357409d8d6f269604746ad8d6302de091a09dc0610132358410a809b1ada01e406c94c31aba002c0008323000e355c04684cd0276358c08f81790df61c949f24179811a3214136807901ea037c04295cb02f1091e0ac90c129d507ce0da800b00020c8c0038d57039e01e407a808d190a07cc6b1811d023235bc6ad845702de4e1404141f3836a02646b0800b0646001c6ab8079011a32140f9934b1ab60ef489941f383e61ed4aec821500f203749c481e9049907ce0468c850df64af46b981f3271106d60038d57039e01e407a80dd011a321403187c721f61bec3a190f7048e04ec0da8d631ad209f495e826d1ae635749fe937d049b35ac2f6876a848f001c6ab81cf00f202346428d6f269604746ad8d63077a44320dac0071aae073c0468c8500c601e407a87c70df6037c06c80d700c23074266813b1ac6047c6b2833502c2357401e826d2b9645d40bccd6b08b620a20b0c20d264504ee03c808d190a046439f40158646001c6ab8d67039e01e407a80df011a32140318015292e461c13582671aba35cc6b1811d1ade03ae06687c721f6438437d875900060044a388083049e35a422885ed207635aa066c079023a35bc0038d5701ea02346428099001635840ac85f920be35a43809470802b02346428079000e355c0b78d5b046e359c0e780f500c2058c411960d069e35642f6868f061a41ec2b180150a4248fa00ac08d190a01e408c8d6304ce4d2c00380f51ad614bc228824d0a9e1692003c07901ea0234642806300c2058c003811d023235bc6ad80150f6a04ec06695f70fde35946af833b0a4a359c6b581c50592114445440cd819a03ac6af413b80f257ec0034109853a0bd2066d5b101d603346af40eba2ba00543da8079000e04646ad811d1ade03d40468c8508a2129c66f94b7087e35d46b685ed10a6358416188f3038e210a066c0150f6a01e4003811d1ade03740468c85183a1cb42f693f10a5635acafd9176802b1f4403c80070232356c08e8d6f01ea023464285250a4635ac6b88451094e166c26c4007a2ba358c0848d5f057a02346428267000e1bec3da90d3019a03ac123824b002a10f2075c0070df61ed40668d630212357c15e808d190a01e413390d300c235bc08f84a70872005412483230369033600386fb1ac604246af82bd011a32142288d6f048e148c0668d70800f01840b181691ac604246af832310860af40468c8504ce01e425980eb038e356c9a595b305022094003928d0ebd03ae03c80f5011a3214031813b048e35bc22880ea821301840b195b102d103ae90a80010501033625987b500f203d40468c8500c610fc2208451001e4d2c4e787c680f303ac6b380cd02f235bc03c81611aae0744aea40eb819a04241538d6a819b03346b080a102f235bc0848d6b00e201e40b180eb01e60b6cac740eb80f204246b581791ade1324ac740cd82f235bc06681091ad601e40758d5f057a023464282672632018c04c921f21f617b437f827d1ad20feca00958e84fb00fc22b95b482f303340848d6b00e201e40758d5f057a023464282672632018c0b184bb02f20fdc44a80f305b6358404c827d21f6487c37f85ed257a40f46b4427d82f204246b580710976058c1fb889501e60b8416b4179821235ac25d8071011a321403c80eb1abe099c98c8163064a0b5c99b8d6102f217b481e8d69007e09f43e586ff0eb202040ab90b684fb04246b584bb02f217b422383ef04fa35b40668464831b070c6ad417984fa35b40848d6b0976058c038832505ae4cdc6b080eb1abe082c0668079057a0234642826700c243f43ab91010f9244e41af84670a7605e40c6432584fa35b404d81091ad612ec066807100f203ac6af82bd011a3214133931902c60d1490f832519850d1603c80eb1abe0af498c827d1ada026c0468c8500c6033438e87cf021235ac25d85ed088e0fbc2324325819a01e40758d5f057a02346428267263201840b190e306460ca4afa42d79ace0a9e0e781d32b3509f60848d6b086217b407581091ad601e413e8d67019a357c15e93192c1a355c29686ce84fb04246b584bb019a01c403c80eb1abe4c640b193371ac210c42f6960b02ff14942908d5703a235c2066c1611aae128c0848d6b00e201e40468c8502c658546ba817f1ae212a42578d6f1ada43a4066879a82ff04243894161a2ba042608480d102fd0426030816304fa0c8cafa817f04fa05846b3808d190a01e40758d5f04ce0af40848d6f048e4c6436f816303a2070c6b88d5b1aca5794a094157864601840b181572be909f60848d6f011a321403c931901d6357c15e8267048e32c41fb8d750dbe11346b490f51ada094625c90ce848f17dc13e417f84a201b40bf84ad096635b41238d7082ff04246b7807901d6357c15e808d190a099c98c813b02fe09f62f983f71ae9091e0848d6f097a0234642816321d209f422695e5048d09f60848d6f00f203ac6af82bd011a32141339319191635d41fb82db0be6) (ReplayFast.packedGroup 6 0xf341618d61002a01840b182f5053e0314413832323a235641b9940b20f5031600182bd1ac60b246b383cd059635d406286c124c60d52062c0071aae0234642800b1ab605bc03c80f5011635748b286fb0e4a000c0678de68117000c1648d67057a358c1e682c30212358200ac003011a321400a8d5f057a0b2416182631ac6359c6b08d5d1aca0f3408440158016356c00180d300f2035c0468c8502c600546b382bf2c52358c6b7872b02f1005600180d30199002e00180790232358c15f8d67057635841608d75057a357c069808d190a002caf886fa801701e408c8d63000a35ac00182bf1ace0af46af95cb2bd9001600182bf1ace0aec6b082c11aea0af46af95ab2041000e03c800501d635ac005800302ae4d2a005c0d11ac602346428267002a357a001c005011a034403c811f001635b46ad80eb1ad6001c6ab8c850116357c00186fb0e4a434c21885ed2bd6056a005c0071aae023425884af0189000e6ad808b1abe001c6ab808d190a05bc0688079023e358c005800501d635ac07a8081036a000c6b4903d0bda1dbca7e408b801601e406e95af000e355c0468c8502de03446b1800b00f203d406e816329d61bec38191190eea05646b0808b0276359a0acc0d11ac6002c00280eb1ad6404c81086091b5d00560688d63000a023464280152b2503460028079023a05646b7400b800a0c8c0058d5f02b2001c6ab8079011a32146b7934b023a356c4018d6280170c8c06880071aae01e407a808d190a002c6ae81591ade4d2c08e8d5b1ac605bca0a94ea82b303ac6b5815789524cd2005c07901ba03ac6b593fd1ae6083412c800b1ac6184442f40eb800e355c03c808d094e12d42598d6f269603166ba80c51ae10056106807901ba023464282590016358c1398d7327fa181c1f08d6a801701e406e8163023a56b46b78d75094e18446b54005802a00146af800b019b56ac0038d5700f203d406e808d190a09748588d5d04da09c46b18d73023a04643048d6f1ab64acc6b5400b800a357c00a80071aae0234642800b02de35946ad833923dd002e0038d57019a063406680071aae07446b88015000a357c00580eb1ac6564403c413b84124772066c015000a357c00580071aae01e407a808d190a018c86c8003007a43846ae83230499002e0038d5700f203d406e808d190a01840b18c1d0132026c04b80c70002002c6b08d6d1ab2020410a83730df64c5483d87250a920564aa894b32451001600a80071aae0234642817f0e021d246b2800507760f3c6ad800d83864432002c08d190a058c0028d5d040e01e407a80dd002a03340bf86fb21a60924191800d223204ec6b191dd1ac2092c0038d5703e64c5ca2f81c91ab100360038d57000a357410380cd02fe1bec86982491aca005403c80f5011a3214031816f02ae356c3e383cf001905fe0028d5d040e0234642803d019a00540038d5700f203d406f808102de35946ad934b023209f41408d631ad235ac0bf903b0bda50449a29184800b03340038d5700f203640468c8500c2085c0b78d5b2696091c37d827d1ad200143af90bd0f7e093c04c809b1ac255146b6424f811a321403c80071aae05bc6ad934b01ea4fac6b885211ad611449098280800b033403c80071aae0234642821702de356c9a582470df609f46b4805d000a04646b180151aca0f3c1248323104e5762002c08d190a09f46b4807901b2035c0308205000a00d414083fb1ad5091e00a808d190a001c6ab82171aca05bc6ad83cf019a01e407a8063183a434c00687c702ae07240e890b71ab235c46b08c7103324822006c099012e00346b08d5918d2092210bc0cd00f203d409d8d63049e0eec8b180cd00f203d40468c850102091c0008216849f04ec6b180cd002a07cc10b8079000e355c0e18d5b269607446b895d30029091e03c80071aae070c6ad934b03a235c407a808d190a021cad98712842f04ec6b180071aae023497d8c8483e7001c6ab807901ea02346428099012e031c6b08d5918d21d7209dc0cd002a001c6ab807901ea023464281191ab6070c3ae8d6506460f340758099012e569a075c0071aae01e408c8d5b038603d40468c8500c651aa066c015000e355c03c80f501be037406b808d190a018c133915f04c6358c6b98d5d1aca047408c83cd1ade356c0b781c3019a1f1c37d80eb00064322066c0071aae01e408c8d5b03860234642816f0132025cad480cc81d701e407a80df01b2035c0468c8500c23074a3880831ad211442f0805d1ad64764356903b07f60d6c99793de802b001c6ab807901ea037c0468c8500c6359c0e7813b1ac6047408c8d6f1ab605bc00a8d5f0652525c13591871ae603ac6ae40158276358c00a8d6702f3023464290af1aba00f403c80071aae04646ad816f023a35bc0e780f500c6431ca6e82171ac2578437f94aa827700540468c85027609b413381f31aba08346af413b80f203d40468c8500c6001c6ab8d67039e04ec87d875921ce05e46af8329048e00449f24179802a02346428179007a3574126c20d00f2037412b4179802a001c6ab8d67039e0234642806300f203d409d87c70df606d46b480dd00c2058c86c95f71ab64d2c51981791ab906d60468c85007e06d209dc0151ace001c6ab807901ba03640308099013600040068d611ada04ec6ae820f2986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c144864a9abb169c26f4d5b87060a2c1594d59898a5282683d5e90c1200cc68380dd04b130460508c1090cb11444324d5781b603bc2734d238d2e4922688c1c703a239d2685c6c928ca1b2a66fccdf036533c60d981bd0ac64dca040c03b01fe05c40404ced85ea3ea266fd40b0321332e0b481d71e4d330e04c82bb21f532fe08e84e68efb1df413c4cb58b0620ea5f9c17717e5257e230895e99630e349df8676991718f492e4c85871e424ca864c718d36427a634c3fb148e111a614c69f0a71307699780350bae339a5fac5c11c9d189e34c86270d411fce3f987a103da2fd484b4bfb8c7a21ba5face730b3d2fcea4f83c09693134c3158df08ae70e3c183901b1b9e4e5440b882102d6071c091891d0f161e9c8739015197e0efc3a380990576455c08287a50ae607c25a3c72512392c6e12c938905a20ac2589d3c50f412c3e02e85e123b12c2e2c391f4960b03dc9d54affa86e4ef2578c38f197d2b9e70494931ce92b6634686ea90073b3c7608ec71cb6200c6674ad18c721aba162c2c9058a3db255bd3d70aa526462e485e512822642530c6890d1e51e2523c595269928c62698bd0905b0704416439983a60e62126c311049916960e085a487ef04bc1fb49f9889e560a4e7c3891f21270e04c952a92ef03e46784973820254024b7c1db24d525b61c48dfc92d3099c9b6482788b6209a48bc11d0ebd241e2539120836b16640da48d9854a426a454c1d7220d22462e78f588467084c119488f81ee53a2446c0392a21222625c93049087159c42145498da61522440c09529cd06460ee81908547083c15141278892049a43bc3851fc9163627c858c90bf100c7164215842a51ca1cdc1cb073521661d390cc8e1f0aec38748458b963e3a421c6db27b920de1fd84050a3120d66148830905f016484e482d81f207c2414c06d0142083c0978059006a0b6484092df06de04ea1ccc2cd0731209e01e82712b690f561e483d50d79208e16d864525bd20264838fd28fdb0b7412e479b90462c6c7f489c310462c6c3cd8b0f0fda2b9c0f686a7103e1fdc40448238da2208c57f48258b1e20f474a832d247d208e349903114c1204e2e286dc8fdb204c58d8fe910262c6c57f87ed161629843cd8b0f0daa0e2405d95371eae2c123f6c6d510262c6c57f856f081613e42c7855515b21b2c9218177071a2b443f688170f1632fa40dc1fb07d913be36a84ee90272bfc406c56f27a120262d084d315e11fb634d87ec9003083ca8747ef905e509c7b382df14651fb672e8af08f9f3d0c3568f26843f094c10f47bd8ace471a3cdc6d30f351ee69fd82b68f372c4c5308aff0d2a40c23ccd2650116473a3b7ce931a451dae7968e9f02de34c23b2c56108de106c24f475f897e139a3aec34702d11d6e2c6847701e616462c893568e9f196495d47418a2e119a39fc05b24f91cb608c82028e570a4410f471780b6145c83a81508e27148c74a46ed8a46490a375c34906960b74a7d46e99e1639f40b78d0289df13bc36546e7874613bc72446e18b1e1b7e27c896a8d7715b40de81b3070a13da328c14f0a2e3eaa306c4a7256517e60e181f08b7f05bc0e191408b4b05c4a5d45858c0e53322a4c5890a57198c36344ef8daa0fa41f394650d91119e02d8e850859111607e8039110a45ea21ec02f006624fc47c842c887747d436543f7a2a254bc0b443e1895e4d0a1bfc1b900a606da1b0c05900aa06ea1a2c06304ce0af486c43258c9e0ad426293f885af291c3108a30854f16149ab429f80660a4c14c82db05f10a761b9854c84bf0a2c1c182b4849f0e8c8b0424d9b024c2c1ce813727120d3a125c62d109a0bac89b42478842203211cc6b3094106d60da91ce842f0e2c0db41f39f8a3e841b08eea836b085c0da81f317ea08e42b38bd684731b4c33186650d3625cc4b78b490b0e49949218d7f076e0e345cc93e103d616fc9ed8ab8842f06d434c8bfa83e706d43158bb8836b1a6434d86590cc2197c5a38bf30b0e1b4c9328d7f076e25b44b48c37156d06362cb880a82ff028c261936082f33a6471a816d1a55058e0f0907a82c30c349f94159a612192a0abc6930db221cc780834907ce08e499c413b8baa428a075c06f02c1034ea1b850a81a30a2c32740cf806a4064066c4190f89023625481d30f8d022e170936480f30e241f5406183be4fb200ac48926060084757400b820e49c2003c10f05424d7a002c48d2701000e00a83230116357c0038d57000601e400290af1aba562cb124005802a0c8c0458d5f000e355c0468c850016356c0b7800301a601e407a8d63023e0b0415d80051aea35846b583f72026572430e85ed1ada4ad4a0b8ddc802b022c6af80071aae0234642800b1ab605bc001807901ea01840b180151ac6047c16082bb057e00146ba8d611ace35ac1fb821508a6540406286fb23c2356200ac08b1abe000c0038d5700f203346b380151ac2562c6ae820d04bd00560668d670116357c00a80071aae0234642800b1ab605bc03c80f500c2058c10a80c51ab2474401b803d1aba0a7411540cd80f204746b7808b1abe00540038d57011a32140058d5b02de000c06980cf01ea0b34a2b8d7501021beca6a947a818b0dcc98a907b0ac65542045cd65000e355c0468c850016356c0b7807901ea022c6ae803d00060b246b382bd1ac6) (q (ReplayFast.packedGroup 6 0x2ef44ee8aed0d4e07b418188211c961e9c11083c5174a2a5c7c8c2e3123d3e3e32c902886130e2c1844f73a78e018621d80610d953d9e9bb94d89eb314c413f4f579e9607e40798111256d38260ef8fea802f005c7044d75802e35d2608c017182136a600b8da89bbb005c6ee4d6d802e35b26b5c0171ad51b9e00b86e69ae7005c6b94c1d802e3072417c017105d342e00b8d0a8f33005c3cc475b802e1d6a277c01709dd194600b865082ff005c0bf443d802e10f27a5c01727a9168e00b85a29e8f005c8e94f2f802e43a2796c01726453c5600b94c28257005c095408b802e022a067c017019d3c0e00b919e9e03005c9a94915802e245270dc0171c353bce00b953c9dd7005ca854ec7802e548a74fc0172a2d3a4e00b90709d03005c9764e77802e518a73ac01728d139ce00b946490ef005c43b458d802e163272ec0171ffd393e00b936a9c8b005c9d4439f802e0e7a26dc01709b538e600b932e986f005c61b4e2d802e3f0247cc01711f116c600b85b09333005c4cc4de7802e464a664c01726c52f0600b9336976b005c9a84baf802e3322585c01725a907e600b81f89277005c8424937802e4b12409c017234903ce00b80f2806b005c01a47fb802e40623b6c0b1023d09fe5d7876d0d2609fc36893ef17491ec646692e88edb2f145768f0713b91b762c194cf23b6155a32ac4f924ca0a9c58545fb8712158c9e745c58b1e490a13fcba504fe1b845e145c38536543c16c86c88a830e2c05d9477037611847b943918b9e51421b2c56f279d09fe13f8363974a2a5c185c6930da240c213fcbaf04fe2ed45e28bc315da0c2c59889630cb22f0497089dc86172bb434d8e7713b909fe5d7827f17850c2605d82b484ff2e945da8b5d178a2df413f8bc1152e1d143a7846109da0c242b885411c8a1f8a184c6590d9e0e34576830306c61a9a13fcbb516ba2f14276893b126e187c34c8309271e1a840a18817152e1f643cf827f19c2195402494030a8215142b881770d8e1acc35a80bb03750c265e28b5d176a24ec49b865304ff1a64276938f0d42205c40e878b0fb21fec6708049061219fc2e285c3082a204c3d881250eda0d941b3839104fd0c2640785fb06160c241f886dc86c7205c410878b0f4e0d8c6d2c3bf04f60b8c4764da1a1a20aca40dc01709de0ea46ee92ed103536261c383ec9923197c79d4c739ff63fd429f8ef298e30e0c6f3495385163cbc0684939884a4f8c28c4935a732450a498c93106e64b42498c4730d8a1932496c0171ad6531401a4929870a4be2473c691119b005c8e0487d8cb2529a428c583264120661d886610d91118e0f5859e81d34bd49bb923e81b3196436340718b1e3a52036c01718e6254c1438d6a80d7501c0de40258672537200cc1191b41005e00b85350031005e49c801908c615c449a801701b20094a0f806d10fa4c4403583d31d2901b63568018804b00642318571002e528c2f24017803201b400b853301d1005e06c80190db200942b38017125101b640c8221003201c403685350a66118c2b8852f09d6005c428892d11ce23340a38f0d276e3a02037c3f10825008e36d838921fd00666388935126201bc06c802300320d640a881ff1c9d31c649891e29273005c49c406f80de24c606c86d50d2e525406c406f8a7224c4932406b80d60e4c038806f00da01ac63882631e1603fc6484c719e063d842cd8f5e92370984606439399ca34b42cd8d2a804b0064012891b04550cbe01e94f2847b0c1c11e8393065d24c61d280d8923703641c38019004a4afc35e4819a83a03621e0c6970aca471a074c0d906a2005c038806d08c615c42978d8911ce369483f84f921ca24c206cc3c122620362073c55f25f90366012801901ce4c44037806b01b203a4179822b0d55039e037806b262203a406c82fb20fe0f0448d806d05d60d740738cf91c72328a073c0e701b2206410145f5870a17d24a1c4a7087115fe2bf923e8a13051c284493d860231c248fc38b01760ada40cc38b24e5030606080828f471b4c364476f871e1dba1e0c7a31c9e050c71689431b4a0f0433d8d888783246c6d28e2d1286005c298891f0782397447347a39c5a250c48d81eb002e0f0473988e6878301bc036834d29220e3400b807100de0f049f087a30c3a206430b86a50d3224f2739cda51cbb406c41087a71d520f1411082e310f9396e28b927a9c9f01b40358ddf20fd21f6037806b10f938e629994529c5b03a406c82fb1236039c29a907f126a507c23182030ae250ac71c94609c17196430d4e098d1e35ac6fec29106f937c602d907c9bcf0a2c4c1837b0d121a3435e8de58d824ba2373c38107463f843734ddda8c613ba419c8331aa252648004dd78d1a1a3c30b90f3238527e6324864f05b653da419c83313f2351a6e7c4d316b137369c4897c980b19646024c9f883e15ac64f4db38b9a08342f246f7871e373437b86269b5f15bc2504da9813e36ca6cbc4ab096e12c48034d7b87160ada67dcf6708590f6673383b8801f33ec00783d882c3153c0b048df812a026c6cb44098a96130c204416182c2237c83d4d75a03214626b8c3f11ae135ce851943e9ae301a425a90f89adf1b4ca374d6d8d2235ae28084ff006935a693a80f1197d359e06884c525d1359602a82309ac752d4a1480809ac305bc0b88dd69abf) (ReplayFast.packedGroup 6 0x288e5118b8708b611546924b879a5e115c7e74b2ba1c22e1a404c809165652046954b879a5e3f7c2288fd68dbb157436e4b438c662312595d45b08923492591c2d50ccd2bc68a5834a94fb3d7c69582631f0128be2268ef694473f7c69584591f9527ce71e8cf293e3158c97949ed922a427a4ebd57f083e41e23f8c7f10d41274698f85a31e012726167947891fb028404e939c917b212420f8c07045235d2433d3bd19c2050c2a047e1a37e340a378c6d31cf10c1e1c79122847b037414a423ba37e4ab415b406d80da29bc3cd806d165608ec59190dd1392288c35388210f4e205c3bc869f06b641a488f90cd028608845a68b4311fa44e211dc06d13921e6c11d8f07168508ee036823b0b6e2cf211dcb4d00db29f44dd8a7d13ae269486e869b0d4220543c188170f1601b44e88307071e2bc4a43908d047a0cc484a823b0fc101b686e869b0d4220543c188170ef21bc43cd89ed0716219c86e869b0d42207c3fb88170ef23ae4478907f0442050c34a920713e601b44f884ed145e2fd445e46f18716219c86e856d0f363ae447886f10442050c1c689f529064f4c2128877050e3a4a53ecb9b170e437434d86a1102a1e0c40b87790f3629f45e28f9094fb43745088a7d0de12f168378b9b8f362e1c86e869b0d4220843d388170ef22f1473f8bcd0d3e437434d86a1170e205c3bc88210f4e2e6c1ad91450a6244f28a2d0dd0d361a845c388170ef220843d38bc514792e6e86e869b0d42205c3bc8b8710421e9c5e28be0970f437434d86a1102e1de45cd879b1cfe23c475c8b8f028608844248b869f8f171c67346f18d363ae437882611f8d450e7e19141923e0064184513d9d7223c41108143227315b41c594831ece50146ef81eb078a0b8c7a994dd055d44de15a8e8f056d44ce04891bf260e45ca898c14f029a2452572c24115c944a665b8e4f254543360a3884e9f2326ec73f8aae8b2f165c7c8507f97da39fc4fa45b78ada16da1d6ca47268d0bf644382fc86d30eb41b44ebb87463aea37bc6990ded10f6015843c9fc312a4894460d820e3f82288c0ff0c1904d6288813492a70e0c4a9496f823625ba46fc6d320fd19462e590cc89eb025c46f40cd89ea0332287c50f0ca10c96192864a82af0d440ab50d980c643621a2c101068903160ef80c48aef07342bb47ef8c661fba3adc4f90eb510f600f843c820b0414af1400b838e002a894c1c72499449e22d955a9fc3071ca964e939fc23a4a53ec38f14f9448634884010a2251b2868d39121a14476273849a976b02c421a43b187660ec45da5115a496165473b492983fe15a4a12813129f11506207854080db158c491892903d602d42cf857100d90bf62c185490da64c843328f4a85530aa417e510f897a443625f83d8a203499497791cea1ff061c01a50f983ca078c36550b98d361a645a54dd78d12375a777c69b1ddd41e634590b9122938a683c84f9159638a287ac059006943ce0758b3e993f107c64f50f1871643c255bc55d156d43c648f82b7016a50b2876c0eb0c3e2cca874c3590dcd329e2e390449107220c6538d3708aa350a870d34f1a56114c7e950dd8c5618b451a50db8d2a1ef273cce79030a160c21d50d7a52610a2868c4f91e8d1956369840b0ca9433e34d8301028e4f0a286c6950bbe143255bc68b0b062adc42850cd8836178a865d4af2466430632f847a85a34e2416850a380aa01640de5093806a245485150838c5a4302415c58f0abe48fa075c0eb1055411620f85e281d74114315862d20421a542e392c3145a1a5444a861d0846106c8498e3901d6224451a5045a042171c30e85e2993f15b430e8c9f0bd6053482246db8ad21b6c8414135826a49ea860c61f143542f62ef8d7285a3096416882ae905718ac41543c7878e487284ed09d208b1874a178695112a178c3459044a17305343e250b78d2a17249614159a7120562858c165069d42be12c930911ed14362868690a13f38e4673509d912a18742f585e52137109448a50858d1a421284bd117280a17aa849c8950c3a23e62f5841b11f1421686e85e4a0ff0edc2c586caa0fb13c4297507989f2164214bc2970c9941c634b84f30d2141b61da80f286871a3c1a1852ea0bb0e2c15a50599d3205bc695504f855e3594159460f8d16183c2975045905e1462820d2430996258a81fc3af0be940e61298616a06f132c78150258cca198c07950218d3e1d1280ece391ae540661c1947ea02713ec7a35007879a090a7ffc4790c913fee1c58ff5817615bc0dc465d8db607fc03c45418ade150232dc65b0cba03ca14cd37f05310da618681e503c20da41a74feba51e41727f4c69729293f968a286c89f8b19643674fc19fae371c7ef81271f9d3eae0c18e809f2316540794f598daa0f4c6854ebb874a55d473b4e79a6e641ec2c5883a8a570e2473c43638b2a14aa035c06b037509fe1b1838904fe39e62b686971fcd2df603c94ad07d92cc683d94f8952f0e9c61b436384fe14cc54b836316f92bb6754869b04423e4473c436386c62cc45764bc59d7223c45e1c221174b050c5ae4b31870a2f145d28b311eca0a2c5e14ba58602406c754869b2786208411081430f4e2d745d249dda52610aa1b1c36313b935be1da8d6e93bb1d144ee4bbd88e61d3a4eecf5913b92d767e18ebb123d27765ae8bc516fa))) (q (ReplayFast.packedGroup 6 0x448402b82b5056e00641d7830d0c624f1c8e486070a512a365468017233e2a92495c80912552b661c28f6494030bac5004a8d954a184c1b785c7127e1964a9c874f07fa4c04a3694c70d661ad40dd93150d9e163ca7a494586ba37321b7ca8d064a005c34f9173071625147ed836f084a1a5431e85e515b224524a2c69f1d2245cc9028a8d064a005c34a869f127e46cc1c5863d128a43c474782b4a3670e2c18683af1eca100494494bf28da02d47f282b700324f1a8d6c1650dd52d4e36986c725624bfa546c5690da64bac902832523de427c9328b53071a07ac9f08a8ca33f39bc30990b71d592b660b2835d15b137361c183af1b9a3d928b9d205154944c60b391baa0b7192420486cea04f1a2c89887c49def172c2f44ad98d162b62756c425083a27b26c3c56d003a053c03543ff927e10a41ff83fb1d5a361ca87861a9c2b107471c93ba97af148c1a6421f861e087a598ce15006a1a3c221852e864b0c941c4856d204d28f631e85e4928b18f47488057285924a61ce9246864b0c94614480f83fe15a44948b308aff15742bf4325928a005a05ec3a509dd005e05e8b3d002e15b405e86951cde184c2e4841d084a203c533838b20ca2f5c8d683251d4e00d428b8ef6802f02f459e9209233e158c2e486131cde1a541c2818b09fe37c4716801691830e1490340bd817a28f446092089def15b49dd8f6720fa04f491848c191823bdc5ebc6130b92416c7538bd69def1a7c8b98ef7118138a634a906497af163c71448c1817a2812407c69524362a9434f886f0c26487c31e436f8ada17a48989482817b02f41b7806d0ada1a548328aa486df1a7c43785850c7a382c34f80bd10de18f482d869f10de18f42c2836e817b47045e691ef0d361a8440b88c1060246cc2f485c1101e02f48e084ed17ad46ce8e08bcd2382103c05e91ef0d361a8440b87d919c22f5a1b1c3632365470634f80bd22e7470443740bd817a1a542b1917320ca01b28b9c0bd1def009c8cf40bd954a1a7c43786130b0a02f48b9835505ea3d4c83a893f00a24aac9bd8ef6a2e7184c20791ef22e6485e1c486950daa50f205ec613081e47bc05e91738d361a8440b87d922e62a7a05ec3850ac613fc0c5946d017923063cd869f10de4874460863d242e416c8d652178c261a7c4378585242d230634d91ef15ea1a8440b87d90c26103c2e486950a0a13ac52a80271181485e17a9216a43b48742958af4a43b140c34a83890c26103c34d91ef0d42205c3ec86d5287a487290fc5490cb21d3c42893f6a43b2bd46708af6a42f0d64a028f52a42b045415b5213a3b625fa907d56b1609230649f90751181467e30985c90d2a24fc83a83170f551da61618768a0b713cc2e48db50d2a477432c919f20b60a247ff813d29954826437869f238318f48d6c5c923590dbe34a91dd09f2163c82d8fc506de4702705c5c923e2382a902c86f23f31a7c31e51f18c0a16d44bf4f4da7123d328f7c61d10de437241ac1d110693e5e7b283af278e47242948f96a3cf49d42a892a2864b0a24192486d81c2035c07180e52782410c43651e38d921b2c28d84688a534a74294834ea3c3028404e80d701c64e9a436c6ab10d9477632c94aea3b739bc8dd51d7876e41b28e9c5a709b60ed441d51d1a73e0d3a8e4d3c703660dcc36451c7897e12f43664329865234d282dc5cf0cb2224482d861aa387106c748457daa763f1432c857ca38354eca778fc4a377198432f80f2a367165c77542a980aa0aa28d6c659233e1d3c2da861aa34b4dfc2e151a38daa0e9ca37519f8cb25374a9f519788e6158496885570d161afca1d5195a316579a8c9c61d24ba437242cc85926b145f636986592a7e03643d1828522f945de8bb8890a09b136c826501181e6165c1db9010a31f108c2f451899202199a8c3c4c50d8d461634585d5085614628c1c64f0c9219849ac50c1a182193a43cc87928a945f62c583b8a237485c20085d8846b40a411a86c89cd3192c32685d508f514a627e852922361b2a6fdc47519c7197c3244ca3994637ec671816d1cd1278e4f189d8850300f4140429f919a0a7c01a4fff9c7a02844668fff006945be9da916ea2f3134ca015177991e54ea5a5c61f1695005e0c580170d2145ce6708aa0a2df23348384fcf86ee077c1be4ea7886247ec3244ae795ce3f3c65945599d4e127a27fc18b0ac613fc23c8558a2db175414fc29f22b5459688b8b2aa01f403c5d55163888e500421880f1052d457e303864aa2bb197c8d9515b88e2193a8abc6b307ca53e274ecd2f1e5605bc74e514d8986399a8a2c4712465447604e80a301ae039488e513da31632fa89cc4271a9143862d1861a8c031804aa14d4d8a7e3532866cf4308a23cfa746c48d0566191c7464de98e861832573cae702e205bc6f4509fa39e12fc8805013aa86185a70ace15202600d284ac5cf19cd28be22b8a2ea0ff00c4216507989a628e2837c4bb09cd3f3ea498ccc865333341948d0c93c7134c4f14585a9ba1614a574e7f9cfe340a7c8c80904fd343e02e842a9a1315ac24f4b9b973634242f78d0e9def184c72792329cff3df42288f809cf30b6c1494e3d8c96193405188cc9a9320cc13f4c07a18e4ccc1f54bf580b610b25e2c4271011121e2439420973717c46a44883807600e40014833910620ca5c3c11d2541) (q (ReplayFast.packedGroup 6 0x4b1618e86811e191e263c4922ca4cf37fc7d550cda4ce2a226b7c54911be35bc0794f718452089c01a4d19a19a33ca043c0ff010d34169928d0504e609ac7b84d059a3209a468252bd85be53ec2348607066a375a95dc069013612b487d52b7857a0984a5452b588921c2c3d783f10829092610382612a3a0af412452b3840e54741309556837b06f40dc813129ad4ac655e81ed15114abe048808f01b600740b452a980ba015c89b49d1aaf62742950cd2919a334b429f8cd099d333a4225845919d53a3e1d18e8e9d633ac4673529d81ba036c1dc40fb81f6330a4a9c95319394a668ef9340a52b12948775293822e042c24d528f86e24caa64dc7250f6a12cc64d88069e2300fc041954701fe3c424d6c2eb13594a360ec81db1d293cce14282b499d33ccc2298ce8a30303c48c0528ba7d23aba920c1bd248206ea4aec72d01da44ba158d4dd12ba0ac283fc01d20fd4a0e9f4847aa4fb46fc90a809099f348e47264cbd85a632523f6c7ed299a3252651cca315ce328467c827304d205ac65e4e719c0a33bc0b68e709d8f38c4652844d1c5d245e48b8ec6a2232a248888abca4e71acc9c552719efa12cc7c1526fa7060aca935c6330d5d499e1758a0ca4c70a1c10f495f89da257a92fc2b500320ada3dcc38b0f7146268c48f3aa4b3452c9848c94a49b4e248a5837691f3506401a822911f146b671c91ad0069492611484251d2149162e682270bd149060ea872c9c2b1a542ed8e14a47f11cc99f5229a0662cd290fc2210c2502f61c480bca43b107c748521b80ba00d2286ce390a19426e84d9026a413176c8134159841a05628f0cae303da27028e9c5e30bca01746b946bb8d761f128afc5cf191e457a8e4c41b084638e270ac4251c29470631d904304c926162078984855b0ab415b51b38cb20e428cbc387017915662ac84dea31b147c91a5187862251228bec16703b650c42974157861a0e741c081569be34fa424044718ada053c6f887c4881b173c2218471083210328adc0dd016211cc82650f388e251da844c30d25c50e0e1869201070613741d78fe493a30c344e85037822e1282819c8df23a510b600d802d085a513a810c3af12f93ede3478d7280a301442164ddb8ade02dc6ed4ef385120c2275ac4710069254e89d888c913b15bc1c2889d1d6a3bca44ec18b232d203e2b18acb101d10d6295843503ee07ec1c486d5205a254c6ee44359f6e227421a449988da12fc24c443587121b541f4902d08693a86750907a9fd312ec7264f0f9e1e410a3fdc7fb11cd3f3e0bf918692d715bc9d183890daa41943448e03205a40cc05d8fc329f204c44b58fcf07d525ae9b9943b0d8a25aa701c6d507120e8c7d784dd1c9240dc364443587460ea421a80b112a63aea21ac56f0712380c21a4fe3a4f626127e7c6cb0d92078416a881320f6153c24e4f638c6e31b27a6cdff105d3a3e7478d5a9e1f045c7874f2b85f2192c14880349de711cc8444e03a9f204c493d898520f537fe0198e029bf746ec80c47ff8ffe21da1bcd37702d20c541bc42ad855a4fea643c22d0485254e8dd956887630e0c145825f017202cc432809d1c5a3a4c7e783b1237611b432647ff85223a4a395c47301a2254c34587fe86270c4c3954b4b8da6237c8dd86c70d9216248364aa38a7616d24b6c87d22f924c60758b4a925b19ec879472b8bae1caa32bc2670cad16de01385b6843f174c10f486d8baa37ea432c5d522b5206e1c3881a8a1f0534287480f864a24b23ffc931190d195e25388648487090c00b86570ffe258a32bc24312c6195c16a90410712203c4368ef303ee2c2c9d6486d85e2258c16a92432af2165a407c2430cae258c34f82d50daa0e941c482f7271a45c408784ef10da25b44078fe90a7125b636a83a507120c347a691d090db171412146578486005c4b186570fff19645f04657802e090c1d286d5139e258c03c81f70d3e18dc3ff801b10d9090e55182430cae25b41788f2b0cb2198c6ff4f2b802e2a8c12183a312da195c17883a910e21ffa4b6c01707122a8c48782430cae0ea44b687ffa3762f8232bcaa3048646cc36a865712da0ea436387ff22e637fe1d183a9071239dc04e8dfe8fff2324a4d8e808caf1b5400b90211546090c1d191b326aa0f341d383a90d3e18dc3f688711ec63e147958e8117c2128c7f182cb0d8e130c40984c70c9a3f7ca6082a1020e195c6e387ff008646328d9c24315460e24487896d1cee45ce2ca8e66a2431b548ae4d67837a04c49b94243802e2f84551869f0daa2a34178824324961964438952f23752a8e00b8aa28f4719648e7439f8cb21e8a121c24304be25b404e80b51d1e0e7c6b3868d119a061c4c150f19e0e2f2a5f6cf0717d93eae0688d6708f53a3e1458953233a40642628faa9b9b18b45064a8d87120d641f3474f988e31541318c188e530b841f543ffa5e24fa2192c09f0146155a062c3892879005e192836f151a47842e385e9002e1a540628db51c2903161b785c7151a17a419280170d2a37341ff85c70bd224fc83a86592a721d3c47b83fd260251b41c580c5056e46049fb40c58cb255b41c584f90b1e1acc15b8fc50aaa0bec00c80c487ff0e2c49f913700ae0ffc21482af07f602bc17d872904aa186a4f8c38b13e137361b785c7151a17a42f28017064a1a5418683832512) (ReplayFast.packedGroup 6 0x3dea151c0a7222e3d2207dc0f5189e0474088811b022e3dbc6d88f0b1a06025401c806301f625ac86a8083160a3d244298969096a3df446e80ab0bc20a8c384863f1eda159c15d8f7f095a1c5225ac4b51f0e04747b781171a0604446d880fb12d62c144b4811b1e16214c86a8f49189e148430284951f061494218863d07de101c73e8f7f0a6612bc94c84651c32387c3e54b19895e1192525c6c51ef11f363848cb881f7045c6818063022236c401c809502363c2c08e8f6f01b6035c62786e902e21ef470c812f0a4a148c28f8f7d24e23e0c0e38a4b0f9a1bec37f87b5020a03ec91e84391ef23db47bd83ef231a087402d80349497045c681811b1e161ba40b88e190a4a04bc4cace5b11b91f360318117023a03d406b80851ea620bc1f782e70f9912d608b8d03022236c401c811b01ea12d44ca8f83149623744b580831587148c3744a4b932a28762908f82932b046c78581c7022236c408b8d03096e04747b782c1096a3dec03192b892df1494374496b8dfa1c2408b8d03022236c449bc03901ea02a247cc3731ed912d608d8f0b096a214e0e381c31f06148c73e44b590a63df425a811d1ede0b0432981171a06018c0888db10072025408d8f0b01ea036c68a87150dfe1c2447c90d901021ba43de8e1902ca396a47cc1171a0604446d8811b1e1604747b780d712d23d4c2f0805d11f200c4870863891f31cfc464ccb91c31214e08e8f6f0582045c68181111b6200e404a811b1e1603d406b8c4f07f61484292851d1f0639f437484b7038e43643d28f530242415c90d48019a063e0473f845720763dea3decf0b1a061ba40b890c51c311eae61786bc8f2b1a4c36893ee8eef1a54815474f92d641949d181fb03ee1a148dd943a82ff05fc49b92a28a0306ec13d8e8a876b0c0c353884f1c961d3c4104367a0d21ddc884830307160c2448f827b05c60d9c689817703d63fd21c7c38f076906260c4850125a11d9644e82448b6f24fc9224559923e2004476449f816e108c24f43a1875254ba1bace39068d08f611e8fc307163fd4098809f074202ec1ba830911da3dc48ac876520f616dc9a04375847a3f0c1c58ff502621e5404f80bb0d2a15647b8841b0eca51dc9f483751cbe4caa2acc23d1f860e2c7fa81310f2a027c1d0891f0f56424448a85e9083600d414385588f57247c167838b047a3fd47e181310f2a0e8434a818b23ce51e22acd15920f508f611e85590f2a1e5e34a85c923bd1e563ca85c91b7a39bc7b88ef300691e5620d90f28ab348842ac838b0ade02ec0dd823d1cde1a542e487ab027e423a11ed221074202ec2b7838b0d2a4e4c91c87952056156424187971b561ef4a0c88f91ad60624565859103761b0c3968203026608f447647bd996e0e842f091408f2f0e842b7939312de2b2c3cb4559817615bc01980310042106c89490530ab11e56951811b0f291eae1d087979ee245023cac4e725451e262b1818b18e10be617c8b75158630040138bfc85f32b0c2bb8b9d05f22d441c78b19076a2f9217cc2f918011d3e11087a71749196e359838b015e5524aa843b5876a050c83487770ef244243d08da524590ed62b780bb07163f0c0dd81eb17e50be617c83b5071a2c642bb8b9d0cb609ec3c48a4a85f31d3c36486b11586357c4ca8bfd17ca17246de82f920391d3e56189950cbe19841c5865b17fa2f94429864305121a546de856f0f7a4a8ca3b841b239200d4726901f0d21196e561838b0aee26545fe8be50b92451418488ed0d2a36f42b78e391ee21a44897901e8aef2ff486d8be48acf121426f8537084d0fce07f920c87c3232432d439d8bc2109a16fc60705be4df21cbc0bb0ace235c93291cf04fe0e3417083970c564f8407781eb1af10e5e61b81f928350e561f983e1236a02a20a0c68b0d1a05021c0c09924a10dbe68c836f08a6113c677436f9e7a116c67542c984460912147c53f0aed09360fd80f284474b641c0930b052254c47cb82230d2a172435e869507020c3492693ff049a28741f18f890f56428c43b836e84474b6407583812a623e5caae81570c6e08b41118c471fcd088ea98838126160a44186924d073a0d3c6c08f9725b2557411681572a6218dc14783810d7a03ac9858291061a49341ce835f07760c8c50e920307c6088c7c58f771e264b043cb87950dfe1c240538db7237e1aac686808103363882111c0eb0646088c7d88f3104c24adca8e90d31b961bec8df8d350102066c71d422381d60c8c1648223072a074c0e285231e89088e11680eb06461e5c3ca87590e1252a495b86ab04463c7c8df8d331b7d0a3e96c80eb07024c2c148830d2a62493414793ff2aba36041ce83230d6231bc62a8e0105920e5c3cb875929524adc3a7919518c90e5e075839d18de0d7c1dd8323072d4b66aae815725b21a5456052d987023f9c7cbd30b2aba0a44a988d81033e0e040cc81a30d6e0c349268f969c0345c47004a4d848629328e1c69f2386005a86dc3890d2a1b5481550938ad24fea7b2c38521b60ebc7b48f65207e061c43b86f505220a1c1224f898d2a424a43bc4230c26424237ac9150dea21da713c2211f12389a591c24f1c921b443498b230a421fba591c3a30702009c36492cb16460b6c96ad30d07d54b2e0138fe48fe7051c3f992c58ef21f6496252c986a202f2963c6d12a6d)))) (q (q (ReplayFast.packedGroup 6 0x1ef41a0830d061e0dd42928f79033605441f78f7d24e23b2428b850f012e237421c90f72bc243ec7b682cd031e3e1a000c0ad1b62043c7b7810b1a0604147c180d51e16071c07d8f8109520f6407a810d0e8e1d2437f89c30cea3db47c280011e2253fc0418f7b1e9200dc2f082a5045d000600080ad1b62042c681810f1ede03ec7c081051f0612a406a8f0b038e04343a489c31eda086c06d80dd0f7a0c340578292821b02b46d8810d021e3dbc08581051f06035478581c701f63e042cd800101ea036c30681f1077a3de41a087bc815b04147c180d51e1603ec7c0859b0159035606a870b01b6037406f8b0b1b62044c49b8d0281ab0a8c70c80db01ba037c5858db10226340c0828f8307b21bfc447816d1cfa14947be80d508f90a8e06d80dd01be2c2c6d881131a0600e408c80010d1e0f6407d8f8101ae313c09982a30e3a084441783ef0faa1d8411885e11ef64a94a7184148fab036c06e80df161636c40898d0307b2254a38ec0db01ba037c5858db10226340c01c811907b203d47a9919911190a8e08c80db01ba037c5858db10226340c1ec80fb1f02016402d8f531ef6223489d92a4822b149473e410d81f63e040828f83021a3c2c2cd810f1ede042c68183d901ea037c73e86e90bf21d1c3a186ff19363c441518f7d0cda3dec81d86051f0d041607d8f81022a3dec38e81051a06551c37d87b5120e10fa38ec71d020b10fc08581051b611c7629181151ef603ec7c08d030a423df448387b70e12037c06d80dd0dd22c2c252cc9d1b61045607d8f81022a129c21fc5211ef90a8e68183d9111e021c6d8810f0ec1045600080fb1f02036c21f85210a463df473e871d022a340c68e905f0949045638e8f7d07b203d408a81131ede3c2c0e1800f05820a8a38ed4050002340c0b68e190266396a252d1ed26623b2221fcf7901ae037c06e843f1e1633247b782bf094a36c40898d030072018c04a800107b203d429085231efa39f40e7800f0e3a45d40b687bf1ea63864a5b821102663c547bf443f887e1f4ea028d02887f03ec21f8f80894b03ec7c0810b021a340c785843f8a421f547be42a38d8a3e1a140c4a51efd000600087d31efa208c6d88281020b03ec7c081151ede1fa403480fb1f02129c52581131e1604547b78095020a1c1c1514281904636c407d8f810fa63df400083d901be037406b8d03104e3c2c6648f6f087e0a0443488531ef521a607d8f81193a1c2c87b890685033dbc7a482812276029a429c5e104fd209e68180fb0faa3e02411c0fb1f0200043e98f7d0216340c0868f0b0fab148c2888e7c8fa71484000c0fb1f02037c6278f830002166c78581191ede03547be843f0fa314747f5443f81f63e0433a8f8481ab3e0c06d80dd01be03ec7c0859b1e162c2c6d881131a0604647b784a907b2327438590f70dfe20a41408907087e3dec2f685e10c7100067c1800101aa36c223ec1131a0603ec7c084a907b203d426c87d30e12327206ac0fb1f0202b6254896b0fa61c2407a80ac8167396c7bd400180023df47c180b31efe0fd40858d0301f63e047c183d908fa03547bd447d807e4a5443487d481ab3dfc1fa810d1e16071c0878f6f00d203ec7c084a907b203d423e8f6d01aa330a23ec0571efe043c08580fb1f02037423e8281054a4b7c11785e1267d0a066818f5305023d2223ec3f501f63e0425483d9259902ce07d8f8109520f6407a885301f63e0425483d901ea13640868f0b00d203ec7c084a907b21f543e890f70166224c00540b3821e3dbc06f8c4f05820aec7c38f6d0c8a02cc9f4847c8167043c7b782bb1eda0b047c3810b1a0603ec0598f80800303ec7c08f83095200044138f7f080623246d8810b021e340c7b782c1057625ac7c38f6d0faa356437f80b3816612344118f7b1ea609f2464cf8301f63e0425488c90e221f5c4b548c99f0600044138f7f0806035c64e8d03022a044c7b78f0b05820aec7c38f6d1ab2191483580a7197215847a48e192a36083c87a48538e0a1f5c26c482781f63e0425483d912d61f543e986ff0f921c244138f6f021e046408a8db11a0625bc447482787b203ec7c08c4f057e0b0415d8f791f0e3db44138db1014e3d2410792a51ef60fe402e88291a06044c42988c91e15214e06f80d707f600d4223860b23bd20a64b4888c904f3db417183d901f63e04627810b021a340c78588531f0a1d844b9882701021ba47a48e19054a20a2429cf8701f63e041fc961d1ef5000607d8f811f0612a44298db1021604344b58d031e1603ec7c083d901ea25bc000496b87b203ec7c080f509b1000603187d50fa21bfc00580010105214e07d8f811f0612a41ec80f5012a149473e806503a21f1c8f4480187f23dbc3f4c66d1f0d0f6607d8f8107b23e1422d8d03022a180633a8f6e87b3214c07d8f8101be0f64302852110023e0c08a810b02263dbc6d88f0b05461c1c3f48fe087b3214c07d8f8101ea037c6278f87095625ac7c18b051ef640ec1fd86010a4a39f403281d116a2340c5ba8f6f021e04646d88f0b0dd202542cd874d1c32016c1ec8f79059a0fca1ecc0db01ba035c7168e3907b12dd67c380fb0cda3e025a8c0fb1f0212ac07a811502163dbc6d882c1012a1bbc1514b0581f63e0422b8d03022a19b47b7496b8a42214e07d84b59f0239fc7be8449280a) (q (ReplayFast.packedGroup 6 0x177c7c2826508a6267a09bcc4f0bb6477a08ac01100b647641fd8429047a043496980012362004402d91d9001204542ed85c904ca269208acc4f23bd0436008927a81f71c0438680ff00c6025c00480011e9210f44bb90d507f236c47b78f8709264c0417b8d97057246aa008c0111f02145c7bd80e10a06002400091b11a0600fcaa386fd0f5a105a070c00108ae46c4681406fa96e3df2008c5030012561428b8d031ef600fc0088fe91efa237403787b30e0a006644781a51b6100467bd95851a0600040088f0a80270fd425692cd111d0046008906f11b9004607f803f0012020c37d86fd0e4a1eb403784131efa004c292815b1cf900260088f0b00323e042dc80091b620384681803901ee000427384a3097612e47be8f7f01520fd41ab40e180320432046d1051e15002600c8f8100223c2c04680b700124144681400980323e0404684891efe004478581951d92069470c8125035a313c0b68e7d115204dc29194b3250e3e0c7bc8f6f095e14fc15f810100110236046801909be3e02046c0111e1600642dc8f80803302347be84a700d2006426680111e16000462781a5032a06b470c8ec9024a03846818e7f020605b401d8e7d03ae03ec1018137022a3dec1f885231f0606ac7bc8439012e1edc87b873921f64cb40be82b91f0e14fc58584c51efd06ae0d694b2826f07342918f82822b340c0818097189e52cc9438f791ede1b8c15f8f6d2c5a1d847a985e111b103ee00c80111e1606ac0d68c4f23ed03868df8018811b00648df801900223c2c04681a51c310236681816d022900666d880111e1602340ea8ec901f639f409481d91ef204dc070818f00ca03f40fb86e300323db20e5c001255504863348f86811b02347bd813701f639f40088f0b189e5014681816d1c3204846f0872c824304dc0088f0b07ca03ec73e8c4f011a3deca028d0302da386492a930e81f714946d880111e16075c15190c51c32010409b81690052063c00e80fd099a00047be806901f63dfcaa790431cfd03ee0088f0b03ae431470c804126ee3b240b48121005e00041ba8f7903961b8c7b6837901f50dd60eb816900520b4c5d78cf50da63f3a151cdb1011a3dec09b82a31c32010407e8095099a004478580012556340c03185250a3e148c7be8e7f1f0649c4aa78f7f06ea49547bc81d3058a1d521bacdb11c3201040088f0b03ae00046278de726fe13141ba91cf19e90dd67bc897d03a603ea151c08d025e3dea0b0d3971e9904de000808d1ef64aac26681611cfa04dc14ac5251cfd04de6d88001011a3dec9558d0300723dbc09b8f491ea6029c89d95b4826f36c4000808d1ef64aac68180391ede03f409b8f7f07fa0a548cc8828852b01742f0822d0856360c47641379b6200040468f7b2556340c7b780fd015604dc385866d0ec243dc7c385e107f218e47be85ed22f505866d88001011a3dec9558d03007203f40088f0b02da38640d381611f0a1d8422d91992b6905864008d031b6213347be8e7f02c21cfc31c83fd0bda11147bf41618bc23d4c15b8a02825f04bc72d4137807256d437e870918750236000808d08ae0244681408d9b62103c26680111e1602b414a808d01c64954151912e811b0044785818f1a06018c92a8161254a1c443eb90ef0b32257417780111e160f741f292a50e0e3de40c78c4f03ee3a0404682cd1f0e1af49878e73098a066470c8f831efe378c764408d9ef203f404a80111e1600043e3808d039e072c7c18e7d1d92130c09b93770b1a1d74186940682c3004478592551ef2063c681806301fa025400092a50e0e1ea417b917105720b3c3e3808d039e072c7c1961d1cfa3b247bf813702c24dda151cf79013e0284051956f1d923db424d890a852b02b46818db105461ebc0568d031b620a54151c70b19390a567b78d03008a43dc37f8829120e3df43368f87092a0fbc20a42938a4a3df20c7c4ab09523e1c7398f82802300040088d03031e39f40b591b11c3108be0009042831f0044681818f1f0200049558f7b0a4a3df48df81271b61063e00894e11a050436a708f80820b16f448340d5a37e36c2056c001012100460f580730dd21494056807303d62b0c0b88e190dd2043408281e301da03847c181c7025e03fc72d807311ba3dec7bc8ec924e23df40978063189e147c06a8db100a60044473937f05290416086807303d62b0c9388f7d015a05c470c86e9025e03fc0008c4f0a3e4ce40828db1013a014c7a389152206396c2998f7b11ba00fc91e87bf0e0a02147a691c0820b3b249388f7d1f06071c07f8039025e025c03180011cb602cc7bd923d072a1edc87b81051efd043603981eb158649c47c181c702e2386437480ff033636c47be8039021a3dfc059954c821b02540ee812f00c6000472d80b31ef648f43db90f7020b1c2487d92a505723cbc7c040fb812a063c7c380a9059a1bba059c12f1cb601cc29288dc815b02b46d8807303d62b0c0b88e190dd204bc07f85251efa49c44ca80b301ab00e4442923c815b01cc0f58ac31f06071c0b88e190dd204bc07f8063015a078c0ee8ec90a4a49c47be80971ef203b4029809d0002004410d803507de035421c90f721f60afc1668f6f1f0e0a8492d8e490525035673f88dd09263e4a008c0971eda0b14371871b002215e2056c053013a1a3456186e9025e) (ReplayFast.packedGroup 6 0x137a0bec09f00020ae407984bf1f0e0b3416388f91ef1001e2928f7d2156055476481eb000e003c7bf90ab1a0603fc0318019095e071c04d87150f9232ea003c1dd013e011400082b901e612fc7c382c1059a0b1c7b78f791eda49d41b98389000e337a0adc4530525055668180ff008a3864031800f1efe006425781c70136002429f8d63296a1cf439b91ab0e860ae40f781278776045617292751edd01be0938ec9013e056c0ee8115001e3dfc00c80451c3200240008063007603fc04186fb0f6a055415c80f3097601ba0adc0451c32002473e81cb1a0600ec07f8083168e1bea093c019001e3dfc0228e190a7e169408ad0ab1a0500667c18521003212d4086cf83020b000407dc4bd2415006600c8f8281f303e407f87e11b6100662908f7d001e3dfc0228e190a4652dc0e48e7c801f003c07d8a1c801f003c6d880451c3202ac00c8f7b00920024a7081271a0503ee0868f0b038e003c6d880451c3202ac25c80f900120004292808d1cfa1c9c3a687090b3203ec270400f822a12247c0810d1e1604147c1800f1efa0234397879d1fc1041621f800f808a38640868f0b001e3b240e08097020a056c08a84891f02123c00c8f7b0146000465b81b7070a05f415c80f303ce3de416682c51f0e1914814417d8892129c1f88069020e01244ce400f820a056c08a84891f0200647bd8449094e043478581070146002400081e101e60ae42918e7d0386003a082c11509123e0400c8f7b0892129c0868f0b020e04147c1415b822a12247c0810d1e16041c00484c302b5045608a8f81021a3c2c00c8f7b008a38640be85210a463df473e84a7089248f40e4d061123905f60868f0b022a3e04083800902b73e0c0e3859b03e205f43a1410d800204346d8815b097212242dc84e482b7056c7c0418f8a76120a090c0ed1f02340c0818063000204847bc81cf0392063c6f395e11ed907267c286011f0104867c28f8105c204820adc0191ef600240be86fb2a8e056c681417d80323dec3da8725120e05f47be415b81aa04360568d0301ee011470c80191ef60124004810d024f2374408410d808a386400c8f7b0092056a00cc10d003236c207ed1a1010502ae7c080fd008a38640208009024e340c05588110e1639fc873817d8a4202347c14127a80a3e047bd81271efa03f40228e190082056e2908f8324f202360228e1900121494046410d891a015c1fe80092626557c0864019808a3864004801902b614842928f831cfa0744418872720be1c24380888f1a06412c0be401980323e04242811480331f4c07e8019099a501473f415b8a4200047c181c92556056a0e4c4c1000207242da853b039a09447c041cd808a386400484a90a4a39f441a84d50b3606ac78581951b6107262608001090a12347c08db101fa12a40d58e7d25560a520d5c095008a3864004800102460744864883105721c9c6d4870902fb32e4785415b9a0614840228e1900760024764815b090a12347c082951b6203f48ea8e7c82b710c41fe80010b6a4f9c2dd92230852109c7c0805d29be005c8074137808a386448e87cd0e4d045625c800109c503ee0228e19091232e46d840e18a7640d2046d4b91cf9022629f93f4810f225400086750cd23dbc1958f86808b00442cc8009008a36c402981a503363c2c76481c1010e3dec0448f81020e07c43a386ff2a8e08bc6814089808a36c40d780890021021e0228db1035e00440438089989e37e2043c0451b620694785819b1d92070404b80110b3200247c0810703e21d1c3a586ff0fae02247be8069094e48349838d031cfe021ca7f808d05ce3d241548f6e8113000404492ab1a0502260228db1034a3c2c0cd8ec9038200442cc80091f02041c0f8874b0fae1d1c37f81af0ad201cc044808729fe3d2436b808d055249a43b0408d891a0a0426c408980e60fec0228db1034a3c2c0cd8ec9038200442cc80091f02041c0f88749035e014c04e808d08b63e1428b85a90e7e51b458781371fea03ec01a4045808a3dec0448ec9016704c472d408981123c2c9838d03007203dc0088599001248dc416408da5fe148473f4089a60e340c01c80110012064c76480891cfa16e414a8810811304a40e480092396340c01c80f7249d011602280f701f202346814045802200040448e7d236201142cc80091a06331c7c085b91e1648dc2fc40898022166400480010a463e0c0448d03198e3e042dc8f0b038e07c43a386ff0166223a01fc4cb01e50066004803924ad0046004800100223dec8d88d03007e3c2c00c8f812a8e1bec3da8725120e3df42928e7d23da064c764401981c200fc78580111ef600048d88d0320de3df400c86fb0f6a48f482492708033002400c40e1800246c408a403f800246c468180111ef600240ad8f81007e331c6d8403f81c20004029819b1d92025c0e09043020e00240008d0300c600fcaa391130df61c041dd874903e213443e382b905d20bec7b7415b8002561468180ff02fa3b240ad81ab0df61ea482384e711123e0c25d8f7f288e3df20d5c0111ef65614681803f00120454041415b80223decac28d03007e00240ad417d80223decac28d03007e00240cd815b9b6202a438586ff111e04560088f7b0002038446e906f1f0104364f18f8080230434008907f022a3df40048001189e46c48ef8d030bb6))) (q (ReplayFast.packedGroup 6 0x20adc7ed01a905563688f19075e0c3429441378daa5102093c23d134d04960b58cc482434de42f241198d7a1a241bb4115a08a107cabf9026821b46fc0de4105aa5e3c0a07ec695047a1d9436d806d061a0eac2fa40d584820002009d18b0025030e2768866815b030c52e8afb0f362c0c056920110fa1cac5668eef160e406c85284ed102e050c08a40ad81862c0c3cd8afb14ba03540a180bb01fa2c1c852869b0d322b34588953101862c0c57d879b01aa297405d80fd160e13b41c581430fea02b41cb8b0d23c216843378e6a81fb06247f140f98dc22c1a06ac0c315f6235c3cd8a5d0ade0e2c05d8fc3037607ac0ea80d501f22b8c3a7894f00d503e652e838b15ae235c3cd8afb1d2e2b3407586a7103e20843fb87a7078a19cc2d08b0d1696456c1cb40d581760e2c48f83091e6604646f3817f237611b4363904d0daa080a061c0d501f2041407e810d018504563ec879f0a821412086d2010762088475489c71e0e2cfa082cbed13e903f6082814301f904166ec892d109d03f606a80f901760e2c2b78303037605dc07e822106363aa46f7878104f6208435390dd2a7624c207ecfc303d615bc1c588b501ee247c3c582e30f420f147ac80ac81f326e47838aac81ef15bc1c580bb0a020c2206ad0f113c9030e4e68f0716d9030634c87f10bf902b65718b8b1e0e2752055c0b5056502361a891968113445c93e4087995a537c3f7805d2431020e5f58bc9047a2aaa034d0cd00d20bd41ae863f1f5901a66e68ac0809707e4022c58310a20b8441d40138daa0bdc73b926c801f445473340099f3640342fb9000800f3e742f99002800301147c1800f1ef602b46818013000e3c2c0048001011a417c38095471f0212ec8b340458a42004a007c0451c3202b468180630026001c785800f1efe026c004800100960fe47c384b100d23e0408185210a4a3e0c73e808d0246074439390e71f7a4cb41c0870905720b047bc8f6d1ede0f4c17982a1094901a66278001002612ec0078f7f00960fe47c384b1000e3c2c0228e1900d239f42968f8309ce16642d68083032e3b22041c125051d01a60008013010636c408680ad1a0603dc0228e19007600240e892791061012e0568d030026003c7bf80451c3200040258f81097601a473e80831b6203dc2908f83095e074404681ab0e4e3b2439c80888107124c9ae4069802640f425d8f85112a011470c80ad1a0600ec0038f0b001e3dfc04d80090002075c296815b0ece3e0c15c84af00d23de40e986cf02563dbc3b0810121b101a600984bb1f0a225405680071e1600048e28baf0c2a1d842e78a3480973e1400980071e16012c73e81d7010d012e00480ad1a063e1422d80451c3200ec08180830df61c9437f84cd112a004c0038f0b000220c48f681d11d923e0c26381211b51004e02594e10096001c785806903ae011470c8001189e340c01d801311ba16e48838437289a0eec7c380c1015636c406184910152148c0dd94b30e0e3e0c9bb8f790f260c8c1cc40c3800e3c2c02585b909bd02ae2dc80aa818303dc6d880ab8926137a009c0451c32012c0078f7f1efa001c7858009189e004ca5b8db10f7e1c1494d8101250a3dba025c4b5000e3c2c0558db11f0201a40608103009503060078f7f1efa52dc3df8705000e3c2c0558db100d2011470c80092536012e0258d0280d3003c7bf8f7d07ea12b4060806880df0dcc9234069801e3dfc7be8e7d07ea12b403780451c32048c03480071e16026c0048001189e05748f6954b06463b247bc90eb1e92011c23287cb0dca08141048f6d262e4c541e983cb07ae4a7c15b406f9cfa3df40078f7f008a38640048d030076030c03794b68187011470c8e7d0246003c7bf8f7d07ea12b40048e7f020a3e0c40380c198d61c9a037c7bb0f7e417c38280c1106100662d79328800f001c0558db10032018c3f040198032001c7c0859b020e003c7bf84af038e026c004920d00de39f40618525000e02ac6d88f7d01aa46fc73f40d5801e3dfc1fa90f7000e250c7c040c3800e00647c0859b020e071c004875280df0ae400380191f02166c08381c7001200040378f6f0186439c3a390c28187011448e8e1880df011470c81230032001c7c0859b020e071c00482e903ea1d1c8738806800f00640228e19000e36c465c870b0e12439c06a808d1ef9001e003806f1efa03e48df88dc80df01bc0078f7f003212bc0e3809b0a4a023473e905f00ca030c8d540f980de00640e3800f1efe03e4abe92ba81ab01bc0078f7f003212bc0e3809b00d203e438a40c381fe1f82037c0c3008a38640038f7b0092003c7bf800900de39f406a8d030a4a3df446e80fc81ab01bc73e80d524ee3dba06ac001057e0aec1608f791eda3e1c05091c480df011470c891d00de340c09b80d480df417c38090e70e8e030c15c80451c32001c7bd80490032071c004800100e6020c04088dd0976139c2cc812703e9001e00c81c7008a386400480071cfa2474873905f0e8e1c0403782b9018607bc1dd90ab1a060454040406f8032001c73e80451c32048c0078f7f095e071c04d800921921e9407f8f6f255a340a003c06f001e3dfc00c84af038e026c0048c4f2156340c03180ff02aa3b240ee815b1f0a14940038f7d0a760fd40c8817d07e64aec2cc90f7088217b431e86a927de) (q (ReplayFast.packedGroup 6 0x192c0579131019e1a3428784f109c60d0c1878311014600d42018479081a0e2c2b681b9054a192ca9b86bf0a5d143e2788343019e0c4401f830f09c6028c01a84030a6654dc2b68479081a11d4298868d09b20e2c8cf85290c960a142878337066a14bc870852d054233240dc452d87160adc05784e106ba090c3a285770c7a403c004450f871614b428782b68a5b0e2c15081b922ae0cac396452981460e2c32282af20ba4e64287c1a5015e4042271c03f0a2e0d0c067830f06221a3432780a1006a47ac2218531007e13641c584f10d2e15b429984df20ca143c31a827f09c60d1c1ae8a228a1f1a3431e85e289c70c4434b816089b30f8432780a1006a1064a3b43e181463ad21a1c14f007f033c1868181007d085e860864a8303006c1c59537016a361c78e865b1e661d6a01fc531019e0c44187830d0d1a0e2c2788181233e4ebc01a80cd18a2393c1fd86490c9e0a141a385330ada54dc32d858d00d60a842068217093a07dc01f83e307c23a7c1a18f532a0a18d415690791fbd1276918880b1f691036188830d02c6202c83d4347a37e48548214181819e1a34187831103020e2c278856d0f8a06ec72782a50c9d072e1db952e8303033c1878311013e00d42b693d30461033e900856d039610341a38ce70bae13c428c805d05d21b8427885190a620e2c05d91e51f86033c0c091070e5a3a3424e41cb8a66103484a838b09e21a5c9d784d90396239a26cc34719ce13c43e2838b275e1a5c28980570d7a097c799905d0c8e0e2c32d858d1b0d1036299834719ce17542e485d7212a0e2c278869709b200a400e8165129e0b4431d9505011e46b41a783cd079e103226ccce70b92138c9cb84d905e2003a26cc5c90bae0e2c26c44e38a660d1c298909519ce0e2c2788697275e239c12385c90bae0b4431d950507aa1366827864312c50f561219277201e137c7b58d511f3639547ef826307be0e640b88f42868f339c2e485d7212a0e2c278869709b2138c29885150a1e480c1ea816105a20d1a287c5d50bae0e2c0a785019fb600d2271c38b09e21a5c487814f11cd136684a85330d2e13c46738515039605942e485d7071613641a7952705a113661e386ea89ab0e2c2788697279a260c1458131033620bc82e41cb82ca0c4401781cb1c2d131e34a91c92179131697b93728983298415944b58d4e205c40f87790fee167c1f7c3ef052512c65578f0713750d8635986b506c112a699c8348894b410436a8695070e3a0496a44a397fe2f9c11e8ac4893f0d64277400fa2423bac00786610b2d12460fb8078891f06b4939403f83b600fa241d2b5254911f61068d6488cb170c1594445a68240c4969443f81ba455221ec6d90d2640c2008c0111ec2098c696443999ae3bec2288ef4882f0b5465e4415a51a441a209d0bf055910363558ae707310fe66f98d2a87eb090459c43f39d0e3c4c0b78d0c87df447c0ee43dd8ca237fa1ecc18710ca4fbc4668e930d82192a1ebc9cd139608f44d543c5935e27641e0c23d04fd0eae1c38d2287330e0c4d143978ad24baa1cac2210286212400b4383934208f44cd41bd99d206f21c0d25f278d0de639988f086ef1a6c73240fd913a03f2055c38b01550dd62b7849e86af04f4a3a42b1916e0ac21a0c4f108190cae0ec917c858f03bc16340198236006217ec5d3207103a6abf80e885e7077c94742e98b924612173c6d510350b967058890858f03c488742c58c66179a15fd277139e0242156c2ad14590ae643e914723b90ab613f823d14050a9e1c293cd21fe3cda151ca9d047a2eaa14ac16d1d79030e3ec879f01850a4e5868af9047a296a147c6d107050a068dd94ae84cb20bc973425181d61a9a117c6972a820826978813a83eb26b44cd41f1a37e0244a02903683df1df488f41dd96e229e411e8b6483ab1b44a1e41c18d5a38d2074c56b1179012e68b86ad1a4101163199016804703a402288510cca160c36980d90d96152401188870aba2b2c17e804b124607043478553299e0a9c37884db06823aaca4741c181d2011444385490096248c17e80230b064a9c0e0903309123dca0e0d2a7008a0bf407488510cca160c36980d90d96152444386dd2516077c35c8f5681d303a4011865481d301144288665110e237c07484db0382160c369804501b23a1475792a68383160c369804501b2214433288df110e03a426d85490dba067434b8df881d30bf4022c0e903822cd446f8887008a48a455b8cb50b061b4c0ee81d50afe3d5c35c918c81d3160c2ae80e883bb12fc42841d583822cd4ac2855d0b06221c02284f90aa6533c153819d09b62d4c2188479240e1b5c1e086952a0a18d4a36827f03a730640e6cc79089a31d20e5c35d15e107260a389fc83834a9c8e78887098a07e4262888701ba1e62011c8870382008c10087988047160c41d92a7110e0e9c1c481c10da6160c1d48f5700463aec42192430a562cd42c1855d1d0a03a43d18eae8383160c92195190da603c407781ff166a44348e341bd9e7e3ce42268cf28047160c4438c09038206140de83a7070e1b4ca8c9243221e3d5c7408023033607fc1ac86d30aba1a4c29b82ac83831b4c2ae94cf0d0e418a0dec6d30cba471c74041b789b63d2a0d5d1bb0f6106264c7801682ff088c1ae9020824f26fc09389c082fb36cc92c415d8d5a) (ReplayFast.packedGroup 6 0x4ec10484f10426086423894cb02ca00d40a6822f9ece3ed49188e091f8a08bc367421982ce14ac34b803f02760824298838b09e208c410c87c48463053c0a6819b0406140210cc213071614c42b681670a563eec34b803f027608240c082e913ba339c09e83171ee20a2415742138d2e13c448f823d13264892076c01b01d904ee2958167051614c42788697027615ac1d8886520ae3c6c9c98e5c8277059c145838b2a6e04ec4c1837b0d1a379209dc1670816059429884df0a6621f401395050c6a00fc1ad838b0ada3eec0c1813b0d1a0d5c7d580d11bf60ff42da80af1f8104ee0c38167071614c42b68fbb2a6e13c434b813b11ce135405a8f1b0701059e299803f0946059c0364203a2a60ada0c6c35907d905d6190879a82cb00cc07f40ed805639bc07640ff8bae03fa08ec231042603fe1448216817300d47169534807f00fc27880b900ba01643e240b989e21a5c0729225007d013678d8230807f039429980b9007e13c434b804d0a62059407f811d02ea135c1c58089031a1d141ea86ab149905d608e8165017213c434b8175031b11a44b1417582ca03fc08e85ed01ca14cc1c580b9009a14c42788697299205d42b58247275e06348c385b0831b0e2c9d783c7216216c20bac2430856015c26f8745201e0f547cd8f6b1f7e4acc6e9411d809a13c43e285130716059405c80e509e21a5c08e82b700ae4c7c48f842a823b04740b280e500ae02e42788697263e02ec215411d89e201341c593af01fe059405c80e50a661a5c82e8ce70d7a0b3c0ba818d2bde0d74a0282fb023a0c7a0c6c6190a4a0caca4541758c16063432d902482cb0394299863b01ca09fc0b2838b09e21a5c02680cd007e039405c8ce70bb24dfc15782190ad614cc0ba852519b6522a0bac165009a135c066838b09e2091c1a3856b01720394299803f0d2e339c2ec937f20ba0abc2498cdb1655059602680e5017200fc278869719ce446c3e2404d81ca14cc05c803f071613c434b816502ea007c010805320ba44dc79485d9009a57bca45834f12520d72026c175003e00fc072838b00a644dc15b905d0506013402d8165275e14cc83e8369102604b46a4417582ca0e2c9d780e50a6602e401f84f10d2e339c0ba8203214e00d42ec813104aa183c28a86bd0d860d24a078cdb055d080e0b280b9069e339ca45838b0d2e14541e886bc82eb02e4673816507161a5c01985d10a2a1af40ba948b01720e2c1974175871602e467385d100660b420b2c38b275e039405c84f10d2e05940ba805b080210ac01a937f061105d607f853101ca053c292852302ea080c1c59477068e137c6a44203817200fc34b8203017637c2101c16501ca00fc1c584f10d2e417415b89c91e5227441438eb282eb053c2b6816501ca02e401f84f10d2e41c486885530b763acc0cd937f20b903fe07285330c7d039607f838b275e03940b28ead02e903961c580b919ce03fc07285cd09e218c4101851325e60cbe168832b87a20d3a101c0ff02eb14cc74840ff8172339c07285330716177c34b856d204e336c48740e58172339c2e585cd09e218c4299838b0d2e1bac0b280ff0aca15ac07292492359039600d80d701ca55cc9d7884509c2177c49540ff87161a5c05c84f10c62339c2e685cb0a66492407f91ad130223f207fc697017213c431886eb02ca339c2e685cb0a660e2c92491ad27461402067c6d10d7902e6299868d01fe033c2f18db5017214c4188803f0716023c26f863d0a560d7447e89ed088605864048ba8819f14cc05c80ff0a620c441c584f10d2e15b43e2913302c205d406782430685033e0ba80b909e203fc3e283110d2e05841c5856d226614c4067832b066e0d74a4783bb1aba18fc3a2900f10663d0c7b58d51065e3af20bac0b9019e0e2c940830f062213c407f87c5029e00d434b8161028615b4899830d007e149429084430c7654140ba820324860d72101ce9d13f505d6121835d1d3a049c42783d6817303fc188830f061a00fc0ba856b289e02e401a840328ed05d607f80cf06220c3c186868d007e13c42b5944f017200d48f58ffb08de103207fc0cf06220c3c0ba8e4f0406027401a8ead08320fec8df853107c614cc6ff824309be18fc195900f0e8a0cdc19a83331aa240247f690011e863af47cd80ff013612b40b7942287c714cc0ba830f0622080c04e80351d5a14c41fd91bf08320d0e1ae832b89be18fc18fcb2b04fd080e067838b0a2e133a0bac30f061a00fc1c592a8819f0c3c186803f0716033c95480cf029e31420b3c6d52a6d02e61c584f10172091c02c9136819f033ca9b40ed84624eba067c5310716033c71c890f07ca3f6a067c6970d664194187802d019e0c44186868d007e0e2c34b8175063e069410180ed02ce076c0ec8a61069a2cc4937431f8d66033c186803f071613c441b849d06560654101c2030e5a037426041758d660c3c186803f071613c489b81a5032a20dc24e40cf87c614cc1ae403f89e21a5c067868d061a0c3c188803f02860d0c26c84e30146393c01a8531080611d42b685330a1e088429481eb220a469c0ba852f0ae241941ae856d101209fc84e84b5054505d617f8153066e20241e281750e621cd43bc8821063e09445794529819e1a3428784f109c60d0c1878311014600d42018479081a0e2c2b681b9054a))))) (q (q (q (ReplayFast.packedGroup 6 0x205c3bc82211d72225a065c8d125b6234a064c0bf102e03240658897102e1e7c04b809b0daa490c2b8854313e2234a065c81701921e2c61a80ca819f08f448440cb902e1e7c04b809b01961b5492185711142150c4f889108197024c18682231c0622fa064c78b11aa30d44898223130d02fe45280c9102e1e2c05f828324022492064c01504a202fe46588a5002a01b44908015012e0264013823d120a02fc00b40c79212009c4a840bf844237ba00ac01511862384063897501921f9c3c880bf186a246205fc015017e240c46192010945032604b809b25b603fc4b240c7802a02fc48180c7207e2462063c153002a249c47088c3012e026461a82871bde1e2c0a182210f422d744ab40bf802a238400a88c3002a265c00a80bf1232009c4c540bf802a054c493838f12ad00560a98535002a033c1af82188117051c041407189124c0a00ac0cf0126025c04c86d1027e39b40c880151d2a3cec48080bf1db601c494e808b1d82220404b809911123b642cd88b880e30edc03840bf8c8a08d2038c09301e60c8c04b809911023b44585810b021e0cec19c8802802b050464a8191019e04fc0cc88811cda1b443498093012e0264038952f0a664a7c7608015017e390c9789054817f46ec10480b108f5005604c8097110239b403893f91da6325434991bf199e0054320893525863b3c88181f502e237aa00ac099012e3b4444080bf0196031c0648e43002a41ac82a83371daa28bc7428d6111e505060c880cf027e06644408e6d0d26024c0f381410b1e3ecc7209055016241b49784141827e033c0c886c50332220473686d10d26024c2c7864b1cd2175c2b786bd016e0a7c0d785230281066673686d10d26025c04a8c8f046a191c3228c9503ce53bc5e084090162363c6ce85270c3632646ca4191827e1b440678693032208d43228f3b192a0a74a774191827e066473680cf0d2606442a781e10a9a4cac75086910b9222ea0c8ce6d0da21a4c04a80991d2a3cec48081df07720db46dc832d066635f434886411d4250f40ce81970006367c0b5883e827f1b440678693027e06440cf80cf0da2025c04d80991dae08d416c82970136025c04c8ed7019e067c840821d0436323c7658f8f1dce20e434980970136550c3568ef50be63bf20cfc0cf027e1b4434980970136026464a819f1dae3bb464782351cf2325c765820f253e24d47628ec31dbe09841de887a833f033c09f81998da21a4c0c8c1a103461af209fc6d10d26026c04a80991b7613d411a813f1d2a32542a68c9713f104fe04a809b013236ec27a9081005e1312067c6930136025404c823103aa033c0cc81911b7613d474a8f3b12024dcc179802f027e57e414d41919cda066406781d50462067c0dc838b1102076c0c888ed22b207920c8c1911101079683d8031026244bc7e1847a83b70b5415941b983323cea0cfc199019e07547318f3a83330754118838b012e02540cc80db03c2076c0f284f51ff606cc0dc8d8d1aee16d46ca91b1090e32242888d988333075406782310d26025c04a80990616066485987eb00624fa410481631b22364c731833319290666349809b012a02646dd84f520f64cac2a6802f0d2214cc36885c30b9225e449088d512b61fcc43140cf8f2a07541188693019e39b47d99283051606641b888808333097c013901927ae499a067c231012a033c001809b013236ec27a837309ea0e2c349809b012a1b4474a86bd0332368c42a809b012a05ac2918d84819f08ec11884f5033e0e2c34980ce84770754118823b01de130c12a825f004e11d402c811c847711fc12f8165004e4b3a0eac38b0d260752118c38b0d261b44a1e82e90da2025c04d82311226259c46a8c350f1e54dc3f292db12b508c617486d1046202bc05d838b0d26025c04d92c70b6e4a7c18a8c050b9242bc18f82a50c2608ec26f93011d4e335c21c8efb1d960f0c762431f8b6e0c542e48693012648cc10b864b27d239b4330901125e10c563688097013602647d985c31dad0ba611880af016a02ec1c5809305422552167c0bb17c10a864c1828b062a0dec1d981aa8507241461a88ca84631b441184191832216d4349948f0a5e4a0c077836c84ab217c240423183460e2c90841538462054c435823102a625d447082830a5625920a9c2a1059e095404d809705d2150c2a286810cf219f427585710db21a4c2998e491cce490c74a890d11d60e3429e87850662054c4b0852f22ba1964104844685d31b6434987e70f2230d4299890d27de251a167c2cf07120d9446742cf8136025c96d87e70f221f8c3ed86d90d26210461a884b27de2152150c6d90d26234c42e853312b2051c143891127de252a143c78d18690a0e0a388da84ab14cc46842318bf6485c4c5422f8c0e4c2210cc8ab0f2a2282109d015290e0c1c3fe419b8d3e01a20c0cc2d184a19b461841679c4a3a240b68d1680ef1584832407580ee01d4156413b90f239c207fc03f07161a5c2988167027608242b6852b042603fc9bb819b2482060405d82a105d254ec4158216833703fc1c585310ada059c2958fbb0d2e00fc09d820909e2053c0a6819b0a0220bc144905c81ff0e2c298856d02ce14ac7dd8697007e04ec10484f108e2532c10c814d0a0220bc77980fe843315b4298822e84270e2c298856d02ce14ac7dd8697007e) (q (ReplayFast.packedGroup 6 0x8c29c42879d72447c58e40c79736031a092c399024a0ab2141c5eb28320e2c11e9537255250b212fce6f0a19001e00385f10bde3e52119c2331425095650d911f144d086e10d85c7061a419c34a81e51ae508ee5c58b81047a2a0a11acb2715be0c0411d8b8d0d3e08d2123c3850ffd08ee11d8b91164e1a6c5bc862b0d42205c3c5806d15be091c1c6953b04f648b45aa887d1505091e32c86cf073e15c43c38082847701145c5423594522e2c2f68b910c7a189c40b8779063608844378b8e84672b9456342318e92076a069c083052607740a380d2843f46dc95685ea824b04ec573836f08b6113c0928caa821f295400e842310ee02dc6d5856f21b6464c02c84cd00d61ad44fe8a51021e0bac40e88210de61e9c6589122821f087c1288a67002e1a6c02e810e843f108c8c986a6843b463c00b421b844e498a10cc68f05fe228c28c4209a22e50142f441e78cb2171c18683af20b618c20f2c2291b7a005a00ac0151ae1078600a83448017005400541db802a46aa0eac0150f8d06e600a86e4835f005487141a3802a437a0d0c0152169067e6e781dc8333337c6ef4191a48a184c923418b83be078474a415b8d5a20220a9c9ef0fe62fa208cca93023208f45d04131902e1de488f8b6282332a4c0988118827f037406f8c36826304c45758b9517a604fc07f8be90cf6050c7e181eb15da2d149008bf6827f2dbc5e9838f076a03ac5a2413184fe04c409f823d16c504fe156813f0442050686d8242827f18b457586a3223e2cbc3c0896310422ee432c8627176d04c61d191bd012e2ee2095ca8d061a380a08cc0fd177503de07b86f916b9043e8c986a08217447c3518b1e81fb042c1dd810f06a603f2087c10b055a2bac2998bad13b6051c08786d10fe649945d9410f95d60e341d7912316262d6a085cb7b12664b2413f810b176e30145dc410b96f609fc4ed80fd0d5a2cbc5758533175a051c15686d10bda188c12087ed1c422a4c98383f71c52343474381a900ea53cc78940fd965e0ab413f86d124d6056c5db40eda10e2a12074c4d30ef5039e1ff847a81b3005c43b89d70311033e0a392c4819b1a04735407180aa01c2065d1bf070e49dc88b82b681930ab47268832818f34346a385f71aa903061e483a905e203b473b91bb229a193205fca670d46295204dc97f0a8e1af204cc3a30d9a04ac09b409787460e2436a810a8127447c1eb405393d626f411e89f6802b0054029881704a2014c40b80c9002a024c04b869b0d42187430f88390b9e02648f781210571026600a809700a6205c34d86a10c3e20e404980c910fa22ea04bc875002a014c40b86271072024c064887d2a3e226a049c053102e00540498053102e1e140648015017e025c34d94870d4208dc30e88910c3e20e204bc053102e005435388c70132025c6f78221002a47bc47a4093a036238a029c0d9112e1e2c61a80531142024c02980c70f16032404d82210196107c309409b8f1630d428187790642050c07480ca8127014c3c58c351211014e063879f0ef20364066805304420c8418d81430d02039c04b809b0181014e0668053002a031c3cf8779002e15b474180cf070a032404980e7031613fc0a7814d1c5a37f401a40cd80a6036400a80c7019a005c45d40cd8ef208841198eb91e5223a2029c0d9018e014c066841f04590336063877900a60884190814306361a0406c80e711661e7c04b809b0a89025623684990c91014e063856b01921de404a84210c263a0c02984730f3e033a029c56b0ef21084741879f1a12014c07380ce81831514459409581261de406380cd01921a5c04a803300621fea04ac0c701b203f404a88491175025604980c9012a0a440874095860219fc00a80c90126025409f80c1110204c446680350312046209fc0c90126025c04d80991dae193c09888cc81830324049848d0c2623d4060810f829a00d204ac3010cfe15ac0498849012a043c2468d750233030447a410f813602647a883191c45025604a80991b4e0c6400140c1802a03ac0648093005e0c4c2eb821f1e5608dc41c8653018103f606c80bf002a031c3bc83bb0d3e0c740a1884900d1033634782ff063a050c06682471c59036607f80c6819f025c04d854512cd031e3c580c901b2031c067890d004e256a063c0d90f3e025c04d92db018e03f44b380c90e561e2c06540fd8136025c3cf92db0f1603244a588cf186a1e2448440c781b21e2c11e80c9119e30d406340d9915e22ac44b809b012e1e7c96d88b30f16032461a889d114103264c388bf047a255205fc015019202fc42686a10c560ab205fc015017e1a6c34c883901b2231ca98879a81b3005434c88390d3602fc06c80fd11c60e8c925865911fd036606c80fd802a032412840d9986a1e3c3f280150d3619e406c80970136151447740d9817e005407e810f0d361a6441c858f0daa036447f410f802a032435240fd8b8a02fa067cc3511a1032e46a8c351225032640b879f0f1602fc04b809b019203f436a810f1c52046401380cf0a5627c461a80ca82331e7c08c89710ac2255208cc09701364b6c07f8960821f1b541c38093130e235461a89130746042e747828b233a068c08c40e9921203a448640fd917e025c00a88170f3e1e2c04d88bb1136172408580170312225c4578c3525b6228407e88b28217) (ReplayFast.packedGroup 6 0x1c00c836b0a661b9c3568e4902ae09142908b23227100261b5809f001e00640048521013216ac34980070daa030405e87ed10e2148c0008f59013603247f286c5296606a40bc81670cda099c69840c9a51a0374078944d1bb902f682089632aee02f2060c2ad070641e440487170a4605e204fc0990012001c36a83cf07be0f6c1a886ad192a3f943f682db013e33fc06086ab05062812060c6930bbe14cc97282b319ee1a4204fc00f000e1ab400c852110662ea204cc00f0a42006413f836b0132056c419400f9e760024003918909923a541e7800f06d610dc0b0400f9d2a0f3c83b836b00122404921825d001e4d5431c85e11ea60e0a007ce9507961a4c36a92911d2a0f3c83b8009251a3cec921836b1202097421b93550796003c38b9075073a4f3c0b48f530b6605e404bd0790559003e79d8009248621c474a83cf06d6003c77584c9086e001c0b0400f9e762404004800701be199a004d28d0daa468c0078f3b24863a5433183cb26aa0f3c04b907724d6044c08d800881370e644f1802b9e6a3ea2007d1a3001e00ac349851b27e100ae43980298c0e258a007c00f06a20e945eb400f8b564a340078c9522c2469c014902500561ab40898521284e02646a4402ba51a00a481281130daa41dc93580098c0a002413f40298d261b54015801b005214cc0b98317118a49ac944860506d63e4204bc0f3121e3aea007c6d5079e49ac13f85ab09be0dac29080098a662f12003c00703f61964790800e800f001c004801317c5002600386d5251a00240ab83a32ade206472486e7049e1fb43648f59237639d42d586ad012e044c291822d0d560e6413f852101920b5c83c87411caa01e614a8d508013001c36a800906a22b42004c0090cc24a3432f800710e253347ac91bb1cea08040898079079e1ab474a83190d56148406480998a66109a03cc0071115002600386d5192a0f3c56840078daa1a54003800912c625fc64a8f3b1cda0e8c1e5809b01cd0026003928d0011001e03c84df0b92004c36a82f9201e18f443785e302b231a400381f7001307ec8ed4007800e002203cce6f013d004e04c86d500260e5c03c409f8402003a03cc079020a004c36a8099070e1a7c8df809f018218f4a0c821f08c9030604f8013013201e48df8105070e468c2e381e520860bc46d082b6813f004c03c85c9041101e603c809f074e02640a0912504420f4c1e6838d020a0e1c0608143036606640bb83d72216049a060c099013e01e4178814110fe030486e86a7102e1de41108174828305040094079813e041400980991c520e1c03c8017055e0adc24b819080f31a7c03c86d501320e1c0c680130132089c1c3890f013e0ea41d381051c521b541e7848f03f60b9ca908fcf2426170a04fc07900260264714869f013e0d648dc409f81320bc417786d50d921b2c1218013020a01e41c3952f0b2e304404f802d013a028c44a88ad02e64ebc0f98cbf092a178424d892a820b01e434f90e880f302641c380130daa0e9403c830d09ba086c96540798daa004c04c8297002e089c08285c3248615c41d280e52a5e129404f802900f104164b183a52082004c04c86d51cde198408242978daa02641d58c28844712c43cd40998026436c04c41ff8c7a41120b1c5c7284e48642f14099852e088c009801710b242b48658aa480f3004c00b82210d3e4d0403c81eb054a0aa40d94079a1ba12d201ad147042d004e36a83a1006a2afc01a801307121a7c36a80790ade1af49d08359086901e6643803581321b5401a816321ba01e40f581fb24961b2c2b88c1103fe25ec5ed8d0b11d907fe274859e80f300d436a81ff00f20b2674082438d96132c36441638daa058c0ff80791d02197c364416380261a7c1ac81fb07121b541f382ef062a090c9d7856f02c603ca01ac013074600d40fd9355059224bc00742c9806a0e8c009935503f60e9c1c482c9133239dc585952101fe22d2164c013006a0e8c9aa91730ab22f820b1c0df205e46ec34282f2806b0b2405a80bb03fe058c14b82cf05d200d2179c6c70986338a167c2cf059100d60b2803485930e8c0098297059215bc17981b3048637fc1108059023a437459d86a315f500d6436803485e70a5c1d182c90ade4dcc174c94f04850b261c48d6729f107fe1c4894882c73a0434f82a481330e2414b86d5108e07fc0b182c9013230242c48e81026e2a5c1f540998026058c16481ff108e0a5c36a85a7013204fc36582c71dd50b2642386d501de0ea4174849082c71a7c0098c870592058c8e742c98daa0ea48b8849082c71b540ff838905e6211c26d8c090d8a127a009c389052e1b5482083a52486258c0b1884703fe19742c088df05e63a040098c8682c70e240b1894902c6490c16481f712c607ec608852b20821a7c739902511da18dc12184e51bfe43aca1c85211a910b260b18963074a41041c486d525020bcc08241638a56094440f87f7248615c44b183a520820e2414b86d5190e0b242b78abd116a118c03c82f3002715bc1c49171002624ec058913502c50cae57d911f16cd0c7e36a83e7271a13ba111c69f08d61b9c122822306b10c668d48dff2802343c6a44315a72e3d62179c2d50e510ba674082f10b163baa15cd11f1d522c82152c3890daa2df214ecafb1d522cea14dca55223e29ca14bc52b0d3e))) (q (ReplayFast.packedGroup 6 0x22749f78061030e01c41ec829106e6451c37a40718ade0dd443b8dab214611b4726406180da2274009869f00d201841c2807106c221da038c0130d3e01a403685851cde172434a90730626470c70d406b8026003c00280550d3e01a400b822100da018430e80be80c339bc2e48695070a49744378121210a4cfc96991471c7a0df475f865f07b24fda02ac38500da004c34f80270f120a2c43e80471ab60ad49c186372a0e0d5468d88fd1bfe253c7d08dc700020b0c105922f1a5e013c08e83d90171011e1c2809d015e02d41508187030606aa002c0610716003c0028563008e01c402a806d217215f441e4055801e01b400280710ac60c9402a8013008e1a9440b877900d6025404c8661053a088415a80af0eb5026656586cf0c9638f434580ab0b224cf204acacb0ac6191414282890d9e3ffc1dc81df03b20dfa035c06d0ac60c94009855723e60614345843b0c92193c8dd827b017a0ae40358ea480e3163c002406b8442050c32d4061808e032202ac00f000a1b840364047800a1a7c007806d0b92011c02a8473177a460c5fd4055800a003c03685c9008e005c8c1847700261a5402a8f4f20ad015696987f904560c5c02a86910a9615441b08060808f01b42e4823d03ca005c113858f101d001634f8013001e01b40028047015a08f400b816506aa095c110800105ca01ac03886a70d4a464c8418679081e3d52038c8150f0601c456a823315922bf4a868a1480e3205c3bc828680d72d845a088e515e9011e34f801300d2003c03680470c3a47bc8bb82210c3e297c754862b21d9011e007806d0d4e205c3bc87d900d6011c92e886f081e08840388ce1013101ae40b87d90ef2003c03685c90032020c1f782210bd2103c99d40478d4e20843d388150f06004c007806b046a026453a8a6914ae1a6c49e908d290e0c1c023876880d71a9c40b87d90ef2003c03685c9002601ac08c80710bd2103c282850b0cf21e1c5358a770ae62a12038c22102162962035c8170fb23384007806d000a103c309935923ba47e2002c00f00da0374078866100d601c404a86950b9252bc4bf82d9051a039c364856f1b561ad41f091df09fa1a4409e81bb000a451c30940958026003c036866100d6066c038c0f11abe0a1447b8e69196e381c184406b81e2037400c84e6801f01ac009869f001e4804034806b15b20064a5f830d075e004c34f8071002e079c9be93b880e3172434a8ad905220e147b48187061a3ebcab8856f1eca3cb404a80f30162414c9fd400f80d6094440b87d900e2027c34a823d0b9239bc8b680c1001e08742f48e39081e1d44348400f80e201ac04f823d22da39bc2e48251102e1de4110918308e6003c17f8e390636043a007c071013e094440b80190d3e088403585c9047a460c23980c10ef20fbc2308e6f0d2a207c3fb879f0fb21a442758505081e4974007911f021e35cc31e820f2a75003e2828507009208f4527889f14ee0c6c0a2800f0a8a0c142ba817b14e21cec20881b88183006404185c90d3e094440e87c3102e1de40758a7514ae447c11085e91522103c269845d086646cc5fd409f80e2004c12888210f4e205c04f823b155a2db43bc8b03223e2f0c834409f80e2027c52e806b04a2205c06180f8813f004c00c8071013e08842b7867b028603241c580bb2482247a04fc251102e1de41f78251102e1de488f80eb14f60c6c1c580bb019901c60358251102e1de4038809f04420cac1108251102e1de414d8e6f0b921a540098251102e088434f881d0ec61f640758229044e030450a8add05d609d411b810513e235b440786bf06223ffa082caf705ca33842078c8a8183094440b877906360bfc6b9409f80e2005c57d8f0713c9003e2ce800f24fd01c612888170ef22bd45b0911f0442005c5e5406b8446004c34f806b015a086c4a2406b815a094440b8779047a030400b4019803201c42b486d325d601ac13f4071803201c4369856900da40bc009896d25d61a7c1ad8f6280e31b4c2b4806d002625b4975950680d700642b486d325d6008c2c08071071641fc213927b017601aa038c5690da60064975869f0716027c01188df027e35bc31a80710b0e440484f8a47106638348df91b100d5027e2b488b480e3480446f8023027e2d2a00cc023020a0064038811b025604dc04f8ab4826f008c52c412b80460064554411b804629aa04fc0230236004c0da86a1102e1de408588210f4e20543c1893d029229dc5428307013d01c6011862b02310066082806d0f460064315861f21da277c57790cf0c49006600c8899020a1a9c40b87d902560064670840f00da1e8c7778013214a050c8e7926505c21b4c8ae85871e9607e40568a551f1a17243098f7300e2460a00cc6a7102e1f6409584ed1e1a13b4082806d137226a42e48018825749941c6810500da1e8c0098235168207f43508817102a295c3bc878314d226cc478816b06ed046e34a88c0820b1604064811b14aa04143cd411b8192044c258810591be39bc5a580dd0209044e12888170ef2005c110829a820b161c3698e6f22ba06da064c01303350306110879b223e2da205ecae3159a423456b409fa90e1da4846406d802601b204cca570d4629a200cc7790fb214147298eb8801f13448bc4007826e11ac00386d5074655bc7ac8245025600260048e490b56) (q (ReplayFast.packedGroup 6 0xf613982670079027e01980732292023410792bf00ba00dc0378015182e30346018c13016a027a046c073229200cc10792bf00ba023204fc66d254a306460d92b50c0a3052046c6b709421a5451d407380520094ab180b918c9009634980330d2a0094022cc170cea030a012c693002a00cc34a802518a619d401ec63f18a900960378693002a01cc046803d0bda00cc34a95590eae434c38486fb24a61c84012863f18fa011413e8d0118e902362f680150066302c61f8c450cae19d43368c43188e1814624407380e602346058267187d0236136891a80e700a46078c4104c63132037c03300521a5434986372a0a31943398c7c802b00a434a86b90d26005431b950527123064632806f188e0abc1368a0c80df00a434a86b9041a0232012c0330d2a1a4c31f9566802b1a4c34a801500de00cc31f8024802b005403780330c12184463e866d19050096ab38018802b01bc2f6803300521ae46328c63181e1824303810318be319c2288073013e307c05782af29ba3164012833d18b630cc16681cf002a33f405e8c5c813f00a463180730d2a1ae43498697014a0adc04f407380521a54039871908fa317401b8483183d01be014806f181e00cc63180bf88b6006205ed2dd18c101be019806f0cd619d463f861118ee0206229801880e7017438c406f806619d460b4033817200ca022cc47005231940538c208067006405f806f00521adc34a86b90d621a4c34b80bd0182018c31f8c65188e30f41368101007a01140398a3b006610b406490d5010205bc3d58c6d22a230e2064c5ed097600a463286fb0dfa434c3849559014e315461082dd0c220444aaf8c8301e631ec16081bf25ad00ce25d8c3d00523194290844708621494640803318f630e4688914b095e05bc0f08c54808b00a4632826d0d2a1a5c2138493008a483c61040c38c7e3062060d563183102feab18c6d00521ae43588693229e02f634986970b7214e2037c0bf00dd02d6014826b04d2303a046d04f045901be00c9563017a02d4ab180290d2a1ae435884bb017230646328063020208b46ff84470bda14842928c8118720744046861118aa099c06084af18f6557c1598203270e122c03786ca81830af40d7922b034102360e8802918ca040403186b70d0a1ae43588c830c2a0b0425b808d03b61eac82f816d106102fe02e80290d2a1ae434b822d1bfe4afc2178493040502d634a8693016a18fc63640b5805219c462c407380e602d40e640bd83a602d605a82ab182902d622584531825023602c8718808b1adc35c86b1183230f40b8816f0f5604bc61c40298052023402286852ac6149430b408d805202d40468689227e0d2a014c0b5011a011401480b5046e0c8c04683bb05c61a4c05e83cd07be0cf405c8c6f187a30e40e280bf00a60e640af825121ce20743a38763001a09da05fc6b70d721ac40b7816b183249843d540bd8d2a1a4c3a28c6c81731a543498744816b02349d08045015e0bbc17886b106c502be34986950d2e027e0028ac0811b1a4c34a863f0e8a0232022c6950d2618dc34a86932a0a027c63683cd0d6254bc04f8077015a31b41e680450d620b22056c6950d262b0204fc6950d265414046c35d18d901de34b8004808b1a5434280a10146193c4c44019803214d402285330031011613f8077008a023400c809f15de2ec45db83c5028e2bfc5af828f153102ae0a180f6813f006402285c70c661a4c3689077013e404c19c91e2813f18cc83b8333066a3a54290942680ef09fc00c86d113e209fc00c86d1011a158c03b926b153101de13f80190d5a421427c86311049011604680190da201dc0228aef16fe2efc1e287f30a662ec2022c01904fe011403bc019011a14cc1e2809f153202345998bb115de0064046869321ca03f403b8ba6813f006413f853321b6021a046c08d013e2a04046809f00320c2c5bb409f803202ac18580ad100a1e84055801904fe027c15682eb0c46023417a912328ba0e340f58c95114e2a6c32985c90cee13341e2820919522a543b68b4a815b02ac3bc87d9015a2a6c529827f078a02bc5488509028e103c90f8320815f09fc2e48a5300321b44691898f070a08849ec40ad878202ae00c809f0bda2a3c1478b5901562ba400c877920d20f140a392c7173d02ae00c827f0da20ab454787a1078a0bac65483971745027e04f8a65011a027c00c85ed055a1fb420982f50c4609040ae8f76813f09fc11e809f004e2ea204fc27f047a0ab4596809f05d632145ac409f96ee023600c827f0bda0e2404f8351074a023418f409f84fe436c2f6801904fe1fb400482ad0c460f14596824101aa027c35690971e2605c4686409f8bda1fb4368824101aa027c356930707ee0fca04fc24101aa1ab4710408d8da202341d280e31cde3f9204ec7411f850256811829280d71a8c1ca893c8033006404a8a9a803309fc03585c9013a006412888170ef200147588188813b00640388a52813314c4002406b80d6299404ac01900e303fc002406b80d60ab400c951f10421e9c183862d0b9201c40c482210d46294c0138ad280e3001400c406b855a0064035862d00e22b6c54086a3127a08840a19143002d01c6009801880d7004c592406187121dda00cc2a304fd003e0e881a2800b003c00c800500aa0e1403680130d3e01a434a8e6f00d6) (ReplayFast.packedGroup 6 0xd40678f1d0009033e01b8017006a08a4010801f00da02342e791f1042e00147948e79072100d601b801700da02342e780e5025a033c01a40e58d3e039429c403780da023401b8004825b42b48e14037868200da067c5dd276642b4067406d800a03fc009869f00d201b455280050ada1a7cabf8115243a482485684f1127203da042c08500e22842042c073025a17240028f29010904b60398005025a005c1108173010a094440b8779223e2892096c1730d3e107c64f81151c4e04b20b9c00501fe27f20b3c6df00790316062803c82cb154c01e414f829e1f1206acecd1dc2099c66e40c38ad2030a023c04701aa2c52023c04717fd03565f18bff15822dcc18189f70176035407f8bef10ae3c144c2803c81ab27dc0a380ff17dd011e560898d10fa011c9008e8f05f20ac45a7835501aa29220b0c0bb0716080c15b8ddb129e44a20afc603015905767e68fc90a7e3b8a0adcbf50f2e396a0abccd30a7e34e20a9c0f3178245aa011c0230079005600a8f74829300548094145802a435a0a0c015239904fe00a8444827b00542544137802a4af2098c0150fa104ae00a918c823b0054a7d411b802a474a08cc0151661031600a80c4822f00548d2410f802a4ce2085c0150531041600a89f88207005491a4101802a57ba07ec0150af503ee00a8f2c81f30054aa140f7802a3c02076c0152a6503ae00a94f681d3005481840e7802a4d22071c0152585036600a9288819f005472240cd802a477a064c01527dd030e00a93b08183005485340bd802a4fc205cc01520c902d600a9056815f005435e40ad802a1a42055c2bd2335029600a868b1f6d02667379396811b02140024089802a4ecc115863d04223d1a042c013002a03fc039806d0b9202242b6808504421a7c00c835b0a62137c0469193064e1a9c983881710121de4aa1821914a902362e4841d084a0234017820f042245bc10b408d884a08aa044c073010a08f496990ad002a55fc2788264810b01cc03685c90312001203bc561007901ce04c8013000a006407f8abd22222d22027c0190c5e006401986210c3a21bc11085c90242497412a877f0fba1b44027942f04be405a027c01524ba103c5208ce1007a158c975943d247e2642019c0330031011600c84df2432459201ec045007a14d4027880d007901564048018809f00645e8803d00aa2f4c8ff84df009e2cdc51b862f154216dc043825b17aa035412086ad1f35013e01e804507121b640278777129a4b22027c03d008a2f4c21e8ab4808b013c0398b9715c2006401e8a2b0c52274c03f8077008a2e4c02a823b172a134c06787c108be103c5cc86ad24b901de027803d00ee14d45c94077802a006402789d3145601fc0398b970c522b8401e86d10a662e5411d814709a6033c3e0845f081e2e0c5cc86130ade08f43ca81f1088a45b48b18ec680e7005401e804f00e608ec5ca8019145618bc2e3863315c2274c03f8147041232cc8ef934124f60b12039c04f007a2e5400c8a2b0c5e18cc653853709be28c44e9807f1aa22a14037c38b0111013e0278b0714b208f457b406b8c42006202ac5330079013e022804f007a0eec07e8055156603b407489b480ab00f4368823d258e2f444f087f3178d013e5f8803d0da22ad407f8152808b14d401ec06f15720114027805500d6287c50b803d023101ae0228055009e01ac0398b292a3e205c3bc806b008a2a1411e8027002e08840424073808a18b402a804f000a036411080730d361a8c1258a59046e090411e82e5161101ce535823d166d0156027806b148601a45a280452a3e20843d388150f06205c3c5869b00d62e5402a8b6f0dee084a02ac0550089013e0358073008a094441087a7102e1de403b8b9514862c1c17583bf071a42245b7911f0442013c5e9407780e6009c03b408580d62b8488f8b5680ef08f457b8045002e0884098825080e7011412888210f4e20743b188170ef203ac03580ed00d239bc2e48a85141251741df838d154201cc110861310de08745fd91c32392091c8af93b880e7282452c832104f205c44da406f80e20112035c013008b01145ec404f81560d9a022cbf9047a2aea01ec0050c5601aa01dc06b000900de73790b70b9213c42b58939183900ce310862b05f100a608b80fa802b005435c80290d2a08b402792bf041e5582014c077002a00a435c91bf056e02b2012c1170ebd005600a803300521a54349806f0bda01cc01e8025181e315c626956521fa434c37d80370e42023201bc0290d2a1a5c94b8085188200dc01d894f02a23092012c693007a01cc03785ed002a00cc01486950d720094116894f209e007c10280452aca02bc62982bd2aae1d6486987730df60bb41dd80a50e4218fc63e40af8052559435c8695045a413c102801f129e17b435b86b10d2e19d405780b5077602e4042803b02a2308c3d581810cae181461540b98df61c0c86987752aae0bb415d8c4a816b02bc34980290d721a54116904f040a007c4a785ed014a1bec869955706ba0002057c6950d2618fc89340a58d2e021401d8151184d011634a86930066011201ec0150d2a1a4c052803d181a02d4061403d8d2a1a4c01e40a580521a5400a8693189a02d4046c63f18c901ce019802900e6083c95f805d011a318c6078c5d013f115c00c408d811a1a5400a8693013e)))) (q (q (ReplayFast.packedGroup 6 0x441fc89e302ae078c09581688023137c1cc809702ae04ac01d400b800a04c406186d900661abc30e838907da032c06b84df07d20b4c1dd80550a4214940b28e8502e612540f4800b0732025c0b1400b8002019c26f801107f2278c3b5807f059633940058de882cb001426f80550a4a1b64357815702ca278c1cc94df29a229f2065c0cb0263001436c838907d20fb416990a9000a035c09883890db20fb45c380050066109c02a85350a4228ec4f2807f07262af2098c0050db20e241f483ed01ae42ec019813120ea1c5c3738cf0826305bc2f4800507121b641f6918b01ae2e1c346813100a905be462800482cb137c4f28ddf021b149402a40d7800a1b6401981270d5e187406483890ade043408983e907da0b4c1c6800723160bdc8b8913d1276035c3bb817702861d04a4e805507ae077429285210726522404f816282b3350429f8cd48293001436c80c4824f14d40024113887a0012003c0050a6a0a4c0dd8006817332940e78e30800f02e429192430f3600140038a190172147c36c85c9015a031e09c8182800f001405c800710e614d4093807f018e4abc6a88d5702d2137c28f8139015a001436c902c800f001429a8127017201fc28f86d90d5a001c69584df1aae044c0b48139205a02b2089c6ed0171001e1b58006818f001430e88730172149428f81131bae18c40a440b9817206e40b2405b80b633ea05cc005024e059403f816f03f60dac0ba8873118a35440ac885b01e212ec25f80b90c32031c1948ace82eb00140fb85350db21ab46958159097612f425c852f1a52063427e8cd1036e032426f416f800a0e2409385350db2001c0b1816f000a049c003816307124a040b285350db221cc5738173180e05d406886aa82eb001429a80330db204fc26f4173806644b2003c00507121b648df9307057e49dc899940529c2023c6d781b303be066400e8007036d05be35683ed227a03a426f4165800a0e2436c8a190eee28520b1c0050f9e41643568d5102de3af20acc0050a6a39320abc0050db2377c93b8d88829306e450c411380d606e450d408b81160a4a072c07f037232ca00ac05d0029034648b8004819f3d0426f40b984ba39ec05e408d837e07146a1407380e602fc0e681d31a6d01ce0398d3f0032351a042d00103a2354202cc059010a023405c81bf008b011466c40b99fe614fc778408d817e07340ab4085810a02fc0e68d3c810b353c0df8ff680b3079c639809f00b101ce04f81cf1fe101c608a8d27004704540118fd680db099c1cc40479d6e073c75e40279f36073c7cc4023817e3f4a002c0330009005e00b8164800b01c429c86d3000a009c07480cf004e1b4c0748047010a051c57f8022804f058c0b9806d029217240138073011a034443e8ea3034607e2039c0270046039403881590172044c0398005028e07b468940b9804e05240cc80b8804f05640a48071004e02341818857000905660198158829f06ec55e40d781be037406b838903fa2ed20a6d2a1039e3f54772853f1fa1046e91d94df084d045608a808103a634aa08ac1e51a5d03fe00c809f1a4d02260f88e2e80d31724737811a806714cc019806880b33bfc805853f201100fe6578e550102391a01dce3502f234ac08781710272332a019c53300664b9c0ff4033806614cc01d805909e203fc0a68114806714cc01d80ff029a145c298803f0c3a225492e909b048a053c019403f8a6614c40bd84df09e2053407f803b00b200fc0448fde807700ec28b8612807714cc01d403f8a6600fc1ac414f807e13c47e380cd030101166a5853f1a9d00fe299803f029e01140ba803f09e200548cf414f82ea13c4212814e822b022408a42019f9634ac0e88fd282eb14cc01f817483ff03fc0a44037a15a00da0fec1f70499009e013806880e7044c1758072832306447ec4027804e00ea0fccf71147907ce7288e590a7e37d20f8cca503a238c20f3cd531a9a33720b5ce9902d63c9a0c8cfdd0a7e3ba20b2c19102c907960e78fde83c306340b241db8cbe068436341d9831a05fc01e4019889200620e9c44f003107462268018839f114400c407b80f6006203ec07d003101fe03f8018839b115400c41c5889600620dfc459003106f620880188377134c00c41b98c5e00620dbc53b20f500f62aa803c836b155c01e41af8ab600f20d5c4730079068e23c803c8343164c01e419b8a9e00f20ccc563007906462af803c831b13e401e400f8966003a0a9c26d22fd02860508152825b0984aac41198b460462038c071025a08f403441898d5a3c920c2c1bd0031060e87c8168830302d418b404d816a01320bfc58f0079014e5e28018800b0014029417b800a403a0bac005158105ce0028be282c7001447d4159800a2f3a0a4c005154d04b60028b00822700145c440e5800a2f7a067c005156102360028b6a810b001453f4073800a28fa038c00514c501b60028be6808f00147c6804680d300140234045800a2b1201dc005094500de20d8ef6802f13cc01e4013861a02b2002c071002e01b4042869f0c5a004c00280690b9248140ac81ff006e00ec533817f022500de34f8017002601a4002806d0b9207fc52a403585d62a2a00bc07300da1e8c0368e6f011a42dc2e7801710de49740908ead006a131c8e48253029100d602280d9066a058a00bc037002e) (q (ReplayFast.packedGroup 6 0x4ee2b380048267001c67c4131800e2572096c007235d04ae003929c8247001c8c041218616001208dd189000904663f68004822b001c6b44113a4d60012086c00711f9042600391f481e31c4c00240eb800e10ea072c0071511037e480800481af39b400240cd800e3ed2065cf3b0009031674a8004818741dc00240b7992a0012059c6d10009026e0038b848127001c1dc40838c66001203ec00705e901d6003835280df1ab400240578d5e0012024c6a90009010e0d880ae807f4964002403d800a00f40e08e54807b00fc0218e2b007a38fc0df9277195d00f600280070c3a00fc0218e2b007a4ab4657804900ba384c13885350a4a0e644ae813a809300cc8ec403f8c3a391c01f81c5280a38fa021c07d000e010c70980491c7e01741fd8895004647ec305851d01ee0d4a024c1bf222e32ba021c005000e0884137807d008638fc0df8caf06d60e640478e05004214d4a00806f058a4ac2021c26f00fa088430e91fb00ea184402b8e1d0006081c021804880fb19ac72b407587f647ec0198cfa809301ac0964043808608943ab403d800e395401e85c700921854a138e1d05aa1dc4657826b0a4a001c3b8912f02760e62024c007007a171c72a889529b60bd401f94190a420484863852501c6046201ec21f000e3954657803f037e38fc8c0903a8057001c0844023800a001c011803d009201d40158633024e0dac03e8df712ba32dc9228259013500ae002804900ea1aa4011803d13ca0dac04982010ade10c4290802b093501d67e580231fbe06fc1b58d2a8093001c011803d209634ac1cc80491fbe09cc1358fa922560002024c005000e00cc01186a901660e2c0748427073a33fc1cb895d056d00ae0ca807480470124a028005009200cc015803d00464f1c3578399016603a4213839d127e18cc1fc8b1b0001008e695802b009200cc01e80570106008c90c8fc300f9020e0028033005600f4354808301660e2c0748427127e18cc1cc82d114f902ce01e807c81070e742f08fc32b024262024c0051e4e00ac71a803d1f9601240418d2b040206fc29285211fbe3a647ee86a90246247439387c90e3e052c0de809308622c647ec4083807a46fc88b92771af601f2015c00500563f7c041803d01661abc28e80c31f9632b40df89e51a5608e405b8f0e8187396c3a081330c6102ce002802b1fbe020c2908431010e037c8d886af1a561acc0df81e11f9602cc0c8402b800a001c041803d0d524c1c1cc8033225a024c04380f101be07a417d802a8127001401e863300fa03a44f24087888e00cc74240839fa6020c03d930700a901ee72d807b0e81020e983811480f7176c0664075832206d201ec005010e3c9c03a808302f206a40d3803d0d5202ba01ec007000a020c03a8179010e3c9c29a8033034a48e47428193035234ac7ef8023037e148428e84471f9600f408d88b102b6063a03ac005000e021c79381d70a6a37dc91c8b0b1b8a1cb47d48033010634ac03a807b0a3e149410080230d52024c21380c901d202a40a080eb0e0e3d7c7cf91192639024e002800701061494100812f1c6a34ac01180871e4e075c29a8df724722c2c396803300fe17846bd81c9140d021e0418d2b02e2416471a812f0219020e8df8dc506d63c9c9839405222e024493b8e351f963d7c06e8fa902d6347c95785250a461c2c1918fd31fba147c87b875907e212cc22092b70bda0474000407d800e07d4676406780fe06e46974063800a061430e86ad031227cc0e88f2280c3020c149808b1e0900261c580ae800f001400486ad00c21b641c4877700c61724090925d06a2001c0198a9f16460512031c0050066001c03086d907121ddc5e6406180c2001c01981131559018600380331795001e002807d010e01840338007028e0024356814900c6103c92e89e880c700140048351138a018c4f3869d000e0c0427686ad19c21a0c3ef85c10f0217941108b230125021e030800700ce051c4f2407d80c2001c0338147136101860338007028e044c00286d900c226e2033c00500121ab41a8803300fa021c4d48a6713fe29b4537865124ba056c0334087800a001c36c8379018901f60028e9b000e01f41bc819880fb00140048351000e01f403b8aff277a1f7c3c0831d06420bfc110823d169a2c8480392e280fb001400483510d5a001c59e8b3b10de362c92e4067a12e0392031c00500120d440198086808b5014a708091011e38bc71a80df004200642238e30807700647184011800a0b1c8b0400b83b6033a004c00500162034004400d836e13f4708400b800a0e2436c83ed01ae002c154801109be001400583890db20fb406b82a90022003201cc1e70072074c022403982b23512008c3890066424a006c00507121b641f680d700160aa48db83bb001a025c6958f271b8a00e42df8e99000a00cc36c86af073a0432006c00507121b641f680d700160aa48db83e905a600cc1dd80111a563c9c031807f00fa1abc9fd839d033201544f285210a4a2a8c9fe8b431fba3a647ec800113ce071c257800d047e08c2008c00507121b641f680d700160aa48db822105c6001c01986af27f6278c30e839d033201fc02a81ef0a421494551819f1bbe4a840c393408017001406b83890db20fa401981310186137c06586af0016109c49f90750bb61c5ca6f82d10002) (ReplayFast.packedGroup 6 0x642138003024e475c3a080e9016206cc0ac814f0045006e2ca80c32322032a00cc001006641fc21380b3001600640d0816b01d22afa00cc019018a0004019842720fe02cc06484c5000200cc213816f0006006406f80f3016202cc074907f001601dc09d83fd00a202bc0cb803c80330004019842720fe05fc005c16f028a06da001c003024e4f2a001c02d003600040198428800300cc09380070006050c0008019008601540f584df087e015c65f84e7022244740058021075e0094093805709ce04446ab851b031a00340d94025800e049c00181430002006402a84df087e015c65f84e7022244740058021067e030c060815f229500860618007018a02dc291851b0c0e0b7c1a480c10cce017c188830d1af60a7a005c007001603c41a6400b824e001c8c390210092000400c805500ae139c088804303d6000c0a1800b098a06ca005c12700ae139c0888d570186001c0d981b70336554c005852f023617fc081401f836e06ca00cc0010006050c0598007075a291c28e85210042004c07180c5005a100c8eb84c5035e0574950809f0046056408881b28003000c09380c30166001cab98029004600045238d070a4a00841a6840323ae4a4c00889e28003030c88b9277237e00640008091011e037400f822f04b2032c05b86030a3603b200cc1270052008c0128019006d00960938f5b1f4a09840124037800e0c8c7d38f5d0492370a001c127006e00a40118003260e00ec71740038186445c93b91bf260e341c0014037824e02cc00380370112329471783ad148e14742908021013e004c0718e3701be031406584430806008c3338e33098a137c6f68166806f049c0598e850042015401b84df00ae15bc3bb813f019e0674309818f03b1008606180210c0a14840654037824e02cc01b804301d2013202bc595097e032a026c1270141000e00180008093001c28f8860808b00cc1fd805d2476131c78440118116137c0088023028e4282017c03301fe06ec06989b6804b0af48df8007064652a43ab8709014e370c6e080192b7a008c0128dc88007001c1918e25000609247074007800e01340198525005e030c024804500aa41fc0c14045809a030c024802f000e147c29281270066355c21f84df022a05a405e907f129e010c7a98031873203a40b8402f800e049c02d8d57218a4ddc01780570d661ad4066402f800e049c02d8d5702d204e408785c9005e00c400e84df0a46012407482a70212011202dc0070a4a013403880550092176c063810e80a700e40e780bf1ffa401429f8ef8809b4abc003404581e2001a021c0550266018a014c029004a032a01bc4df00a5002e26f8077016606ac005401189be408c0114007824e00441498007006e288407783990602010c2e380830216178c20780608087049c0088a45006f049c0088007008a010c01b80b30225010e0119405237e49dc0489117011e0dac98380dd01b6007c6d786bb04ae278c0458b16806f01140938007009a01f40988037013a32da01bc07d071604c401189e300fe00dc0338ddf1982339438b80650386041c02a8d250c121814000876b09560b2c0ea8707254a010c649404d808a008c0938011157a05844f1807f0136345a022c1270022001c26f81151aae10fca7081330ade024c55e80bb123e3fec3dc814509ee0132008c007024e004402d808d05d606ec0dc8023022a10fca708fad0126345c024807f0089024e041814114661d82046c4df0119016e09381bb004610fc6ab811501de00441cc94e1026607b478b80c300920324074809314021dbc4ff404581d226e201bc6b30d6a012489980668023001c09381bb0046137c059811301d20392003c127000e137c011809502320002003c127008a00dc02d80c30202048403e81191ea6001c2f092d30022008a003c07d000e3d4c68b85e1013e3e9202dc12100b500de2b78127008a030c0808119028a048403e803701d63d4c96985e10022512c02a4011828a02cc2b78d570022393427380cf01ba02c40958fe5035606dc019908a81d7040405981270376008c6ab801101d6139c2b880dd02563f942e480330a3605fc503895f0209025607781bb07ea2f72022d30729c2008c8df9405024e0dac04880451b5e036c04a89e3028e1aec850808a8217171c0419044820318e40614035806a283a04dca3905d6026a077c09709be008a046c1bb004500869b3802080b7049c505403d80fa047a00bc033002e02cc011803d00de016c011806f016600f498380850a42147403a83ad010f031419980ac810b02140bb4059866a040200bc0b3004600f4037808d0a42005c010d4010195005e21893070062008420383fb080a01d40a880870026005c07781b700b10236011806f260e02140bb85171d0a008c983806f010a05dc28b846728da0234035823d0372283a046c02300de4c1c6a8851728da119c097813502b604fc064823d0eee05d408581a700fa3e8c0b181531f7d0216046808482ef34ec7fc80811fdd016e7428717027e016a0bac02300de3daa050c1711371001e0038a86800b02840024173882e001201ac0070069013e003804e82e3001c958416f831600120b5cc910009012e025800482cb001c9cd4159800e10540024157851e00120aac17d0009052e0aa80048293301400241458f2a00120a0d4df0009))) (q (ReplayFast.packedGroup 5 0xeb407c833301890016000800d000a0084037812700ae137c27381110bc60f742e3811b02fe063c8fe400d8042006c09385df01c6396c0078011036e00340ac84df092606ca008c0e32ae20c341d7814b042a03ea006c0010042177c007800500ba00340718e5b003603f4008911700de02cc0db8017112a008c05a8015022e01141c592f3056606b40dc8124804700040358895222e01bc27d851d0a3602947b8803900a60bf404080351f71005e00080210bbe038c00d800f036e001402e800d1cb603f4008911700de005c28e851b004603140f9803900a60ce40b6802700da3efa00bc0010042177c071801b001e06dc72d80fd00ba0014008911700de049c0598323016a0054056811707160ccc19a810d25e60acc26381ad002e328c6828ca101aa278c1cd8fa2801f00040bf818d010d003605180d707fa063c0c680f6800b00040088021222e006c019806f01660c8c92e81490132172485b8c6902aa03f40a58e5b009e0014102941901ce398449f918302ce003414080e1260203d401180251106003c7708d9b0e1e3b72007c12922d21c9c38480a91b7e36b46e8800f1ba90096000806f1aa2012c6868d4719ba129c05540058002052403781550b92052c027925d216e396c00d80fd004201740598c6922ba02640089117024e0c8c0348f15098e523c91984df02fe452400281b701ea005c6468ca101aa0104054870b21ce45a4011c0471999005e000812709be01bc1cc809700f2005a008c001004200cc037807d02ca05cc0158229283202940088025004649742e4864f098e2502012d4c90b8e03da011c00100de01f4a0c80210452059409380d102e6048c88b80330166046c7f285210666000c26380d880430004037886f004201f40b9812d07160504a0c8157226d0086000806f10de02cc010838b0282506415781570b850086000806f10de008c06285210a36001c0104023800201bc43783390043284484b86aa803702cc0e54009800202cc19c86ab001201f200cc127026205cc09681b28023000408e8059000f000419c8137016d000e000806f00e60212000c001280a000406180070006006470a80b30226004401f893f01824e242ed851b0036008c24280570c9e046a00dc001016600640898c69000e0044061803f0182000c70a81270a36176c187813d076e35fc0c6800d127e4e242f0814d091a41740174011800202cc00c811318d2030c00380031c2a176c093801b09be008c03d820913c6004405c401b800e000406180030032176c8e4810f0695006600d801901e1006e00080332b02030c0038019016e08bc1a640198166001c01980010036) (q (ReplayFast.packedGroup 3 0x41fc0bf800b244e119ca0280b301d200643558a0c800b00040018033001a489c213940500de02cc28f872301d215bc0048a0c8007000401981270166000c02b815909be139c088801501c6003c00580050a36031419c8013027e06ca00ac68b000b00440038003000a049c26f8013024208b2009c001002201bc059800329c205640318005024e045426f86ab0061000e0008011003602cc00191bf06d64c1c047801d00261a2c346800723a20ebc19d852f003e05fa009c0110006023c00e930706d646fc00d800f002a031428d8013003d005600780110006023c00e930706d646fc00d83af003d004600080b30a42) (ReplayFast.packedGroup 1 0x201d40008011000a000c19c80070a360312002c0010a460cec062400380220014297800100de00cc001800d084e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41274 : (runProg 6 (evenMask 217) (s41274,get4 s41274 0) p41274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h78 h84 h90 h100 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7825,(R u1 Z4 1)⟩,⟨Z804,(R (R Z5059 u22 22) u84 84),Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5864 u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z7074,Z2642,Z2642⟩⟩,⟨⟨Z162,(R (R Z4144 u84 84) u100 100),Z162,Z162⟩,⟨(R Z1049 u53 53),(R (R Z5235 u22 22) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1922,Z6702,Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z7220,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4356 u53 53),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R Z5371 u38 38) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6807,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z626 78),Z4666,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 Z1530 126),(R Z5598 u38 38),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,Z6909,Z2429,Z2429⟩,⟨Z3570,(R Z7592 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5095 u84 84),Z864,Z864⟩,⟨Z1756,Z6094,Z1756,Z1756⟩,⟨(R u56 Z2672 56),Z7105,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4199 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5260 u22 22) u38 38),Z1105,Z1105⟩,⟨(R Z1976 u118 118),Z6735,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7258,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4447 u50 50),Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5425 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6837,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1582,(R (R Z5655 u38 38) u100 100),Z1582,Z1582⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6939,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3615,(R Z7650 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3984 u22 22) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R Z1791 u43 43),Z6358,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z7149,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4240 u22 22) u53 53),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5301 u22 22) u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z6754 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3246 127),Z7295,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z436,(R (R Z4500 u53 53) u100 100),Z436,Z436⟩,⟨Z1379,Z5468,Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z6863,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,Z7474,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5693 u50 50) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6993 u28 28),Z2507,Z2507⟩,⟨Z3653,(R Z7734 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4026 u50 50) u76 76),Z88,Z88⟩,⟨Z971,(R (R (R Z5204 u22 22) u53 53) u90 90),Z971,Z971⟩,⟨Z1871,Z6510,Z1871,Z1871⟩,⟨(R u127 Z2866 127),Z7183,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4307 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5344 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2078 u100 100),Z6780,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3319,Z7351,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),(R Z4575 u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1461,(R Z5532 u38 38),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6889,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,(R Z7528 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4851 u38 38) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R (R (R Z5739 u38 38) u50 50) u53 53),Z1650,Z1650⟩,⟨Z2602,Z7045,Z2602,Z2602⟩,⟨Z3735,(R Z7762 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7835,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R Z5065 u22 22) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5970,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7080,Z2649,Z2649⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4162 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,(R (R Z5241 u22 22) u50 50),Z1056,Z1056⟩,⟨Z1954,Z6715,Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z7238 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4379 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),(R Z5392 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6811,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4680 u50 50) u53 53),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5606 u38 38),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u127 Z2435 127),Z6914,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3589,Z7598,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5117 u84 84),Z909,Z909⟩,⟨(R Z1760 u100 100),Z6138,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2676,Z7122,Z2676,Z2676⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4210 u22 22) u38 38),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1114,(R Z5269 u22 22),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3114 108),Z7266,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4470 u38 38) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5435,Z1358,Z1358⟩,⟨(R u107 Z2228 107),(R Z6842 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3425,(R Z7450 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4769 u22 22) u76 76),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u127 Z1589 127),(R (R (R Z5659 u38 38) u53 53) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 Z2486 108),Z6952,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3620,(R Z7692 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3994 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R (R Z5181 u50 50) u84 84),Z938,Z938⟩,⟨Z1819,Z6398,Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),Z7155,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4256 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5316 u38 38) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7322 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z460,(R Z4516 u38 38),Z460,Z460⟩,⟨(R Z1390 u123 123),(R Z5484 u53 53),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2330,Z6868,Z2330,Z2330⟩,⟨Z3472,(R Z7491 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4809 u53 53) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R Z5710 u38 38),Z1634,Z1634⟩,⟨(R u121 Z2538 121),(R Z7000 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3663,(R Z7742 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z5212 u22 22),Z977,Z977⟩,⟨(R Z1897 u53 53),(R Z6538 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2884 56),Z7191,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4327 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5352 u38 38) u90 90) u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6785,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3324,(R Z7357 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z540 u76 76),Z4630,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1475,(R (R Z5538 u38 38) u53 53),Z1475,Z1475⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6893,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3521,Z7547,Z3521,Z3521⟩⟩,⟨⟨Z754,(R (R (R Z4855 u38 38) u53 53) u76 76),Z754,Z754⟩,⟨Z1655,(R Z5762 u50 50),Z1655,Z1655⟩,⟨(R Z2611 u118 118),Z7051,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3750,Z7777,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,(R Z5990 u28 28),Z1714,Z1714⟩,⟨Z2658,Z7088,Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4176 u53 53) u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1067,(R (R Z5248 u22 22) u100 100),Z1067,Z1067⟩,⟨Z1961,Z6720,Z1961,Z1961⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7245,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4391,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R (R Z5403 u50 50) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z6819 u28 28),Z2171,Z2171⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩,⟨⟨Z651,(R Z4696 u53 53),Z651,Z651⟩,⟨Z1555,Z5615,Z1555,Z1555⟩,⟨(R u107 Z2440 107),Z6920,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3596,Z7609,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3915,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5132 u50 50) u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1764 u100 100),Z6166,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2686,(R Z7130 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u78 Z288 78),(R Z4216 u22 22),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1125 u118 118),(R Z5275 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),Z7272,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5448 u50 50) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6847 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3433,Z7459,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u127 Z1594 127),(R Z5667 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2491 108),(R Z6961 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3639,Z7703,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4002 u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z956,(R (R Z5195 u22 22) u90 90),Z956,Z956⟩,⟨Z1825,Z6422,Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z7161,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5323 u53 53) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2038 56),(R Z6769 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7333 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4531 u38 38) u50 50),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1427,Z5501,Z1427,Z1427⟩,⟨Z2339,Z6876,Z2339,Z2339⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4822 u53 53) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,(R Z5725 u38 38),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z7020,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R Z7748 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R (R Z5223 u22 22) u100 100),Z986,Z986⟩,⟨Z1903,Z6602,Z1903,Z1903⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7197,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5359 u53 53) u90 90) u100 100),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6790,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3333,Z7372,Z3333,Z3333⟩⟩,⟨⟨Z557,(R Z4635 u53 53),Z557,Z557⟩,⟨Z1485,(R Z5566 u50 50),Z1485,Z1485⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,⟨Z3546,Z7579,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4879 u53 53) u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5817 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z7063,Z2620,Z2620⟩,⟨Z3757,Z7801,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6022,Z1743,Z1743⟩,⟨(R Z2664 u123 123),(R Z7097 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4192 u22 22) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R (R Z5253 u22 22) u100 100),Z1074,Z1074⟩,⟨(R Z1971 u118 118),Z6726,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4415,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,(R Z5410 u90 90),Z1296,Z1296⟩,⟨Z2187,Z6830,Z2187,Z2187⟩,⟨Z3386,Z7436,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z682 78),(R Z4716 u53 53),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1578 u63 63),(R Z5628 u53 53),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2454,Z6927,Z2454,Z2454⟩,⟨Z3610,Z7616,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z918,(R (R Z5141 u38 38) u84 84),Z918,Z918⟩,⟨(R Z1787 u43 43),Z6226,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7138,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z292,(R Z4227 u22 22),Z292,Z292⟩,⟨Z1129,(R (R Z5288 u22 22) u53 53),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6749,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),Z7278,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4490 u50 50) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5457 u38 38),Z1372,Z1372⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6857,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3443,Z7466,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1600,(R (R Z5683 u53 53) u100 100),Z1600,Z1600⟩,⟨(R u108 Z2498 108),(R Z6972 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3645,Z7713,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4010 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5200 u22 22) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,(R Z6494 u28 28),Z1834,Z1834⟩,⟨(R u127 Z2862 127),Z7170,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4294 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5336 u53 53) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),Z6774,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3303 126),Z7338,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,Z4559,Z514,Z514⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5521 u38 38) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z6885,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R Z5730 u38 38),Z1643,Z1643⟩,⟨Z2556,Z7038,Z2556,Z2556⟩,⟨Z3708,(R Z7754 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z158,(R Z4138 u84 84),Z158,Z158⟩,⟨(R Z996 u28 28),(R Z5228 u22 22),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1914,Z6646,Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z7210,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4351,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R Z5366 u38 38) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6795,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3341,Z7381,Z3341,Z3341⟩⟩,⟨⟨Z615,(R Z4651 u50 50),Z615,Z615⟩,⟨(R Z1496 u125 125),(R Z5588 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2425 u63 63),Z6902,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3564,(R Z7588 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z788 78),(R Z4896 u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u1 Z1675 1),(R Z5826 u50 50),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,Z7069,Z2633,Z2633⟩,⟨Z3763,Z7810,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7826,(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R (R (R Z5061 u22 22) u84 84) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z7075,Z2643,Z2643⟩⟩,⟨⟨Z163,(R (R Z4146 u38 38) u84 84),Z163,Z163⟩,⟨Z1051,(R Z5237 u22 22),Z1051,Z1051⟩,⟨Z1923,Z6710,Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7222,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4363,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R (R Z5376 u50 50) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z628 78),(R Z4675 u50 50),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1535 126),(R Z5600 u38 38),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2430 127),Z6910,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,(R (R Z5098 u53 53) u84 84),Z878,Z878⟩,⟨Z1757,Z6118,Z1757,Z1757⟩,⟨(R u56 Z2673 56),Z7112,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4200 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1107,Z1107⟩,⟨Z1977,Z6737,Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7260,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5427 u53 53),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6839 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3418,(R Z7445 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4762 u50 50) u76 76) u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u127 Z1583 127),(R (R Z5656 u38 38) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 Z2481 108),Z6940,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3616,Z7680,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3986 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,(R (R Z5166 u50 50) u84 84),Z930,Z930⟩,⟨(R u107 Z1805 107),Z6374,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2758,Z7150,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z305 7),(R Z4247 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5305 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3247 127),Z7301,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z440,(R Z4506 u100 100),Z440,Z440⟩,⟨Z1381,(R Z5469 u53 53),Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z6864,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4795 u53 53) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5694 u50 50) u53 53) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6994 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R Z7736 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4027 u50 50) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R (R Z5206 u22 22) u90 90),Z973,Z973⟩,⟨(R Z1893 u38 38),Z6514,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2868 127),Z7185,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4315,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5346 u50 50) u90 90),Z1182,Z1182⟩,⟨(R (R Z2079 u100 100) u120 120),Z6782,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3320,(R Z7354 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z531,Z4582,Z531,Z531⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5534 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6890,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3512,(R Z7529 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4852 u38 38) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R (R Z5741 u38 38) u50 50),Z1651,Z1651⟩,⟨(R Z2607 u118 118),Z7046,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3737,(R Z7768 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,Z7846,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5066 u22 22) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7082,Z2651,Z2651⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4168 u50 50) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1058,(R Z5242 u22 22),Z1058,Z1058⟩,⟨Z1955,Z6716,Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z7240,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4380 u38 38),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R (R Z5393 u53 53) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6813,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z635 78),(R Z4687 u50 50),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5611 u50 50),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u127 Z2437 127),Z6915,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3591,Z7603,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3895 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5119 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),Z6142,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2683 56),Z7123,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4211 u22 22) u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1116,(R Z5270 u22 22),Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z6741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3116 108),Z7267,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4472 u38 38) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1359,(R Z5439 u53 53),Z1359,Z1359⟩,⟨(R u107 Z2230 107),(R Z6843 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3427,(R Z7451 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4770 u22 22) u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1590,(R (R Z5661 u38 38) u100 100),Z1590,Z1590⟩,⟨(R u108 Z2487 108),Z6954,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3632,(R Z7694 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3995 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨Z1821,Z6402,Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),Z7156,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4263 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R Z5319 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7326,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4523 u38 38),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1391 u123 123),(R Z5494 u50 50),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2332,Z6869,Z2332,Z2332⟩,⟨Z3475,Z7494,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4815 u38 38) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R (R Z5711 u38 38) u50 50),Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z7007,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7743 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4043 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R Z5214 u22 22),Z980,Z980⟩,⟨Z1899,(R Z6542 u28 28),Z1899,Z1899⟩,⟨(R u56 Z2885 56),(R Z7192 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4331,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1200 56),(R (R Z5355 u90 90) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,⟨Z3326,(R Z7360 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z547,Z4631,Z547,Z547⟩,⟨Z1476,(R Z5540 u38 38),Z1476,Z1476⟩,⟨(R u126 Z2391 126),Z6894,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z7559,Z3522,Z3522⟩⟩,⟨⟨Z758,(R (R Z4857 u38 38) u76 76),Z758,Z758⟩,⟨Z1656,(R Z5768 u50 50),Z1656,Z1656⟩,⟨(R Z2612 u118 118),Z7056,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3752,Z7780,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5075 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u38 38),Z5998,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2660 u123 123),Z7090,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z194,(R Z4182 u84 84),Z194,Z194⟩,⟨Z1070,(R (R Z5250 u22 22) u100 100),Z1070,Z1070⟩,⟨Z1963,(R Z6721 u28 28),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4399 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2173 108),Z6822,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3382,Z7421,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z679 78),Z4703,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1564,Z5625,Z1564,Z1564⟩,⟨(R u127 Z2441 127),(R Z6922 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3606,Z7612,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R Z5133 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨Z2694,(R Z7131 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z289,(R Z4223 u22 22),Z289,Z289⟩,⟨(R Z1126 u118 118),(R Z5285 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z6746,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),Z7273,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z5449 u100 100),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6849,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3437,Z7461,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4774 u22 22) u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u127 Z1595 127),(R Z5680 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 Z2493 108),Z6964,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3641,Z7705,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4006 u38 38) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R (R Z5196 u22 22) u90 90) u100 100),Z958,Z958⟩,⟨Z1828,Z6430,Z1828,Z1828⟩,⟨Z2825,Z7164,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4283 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R Z5328 u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2047 56),Z6771,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7335,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z493,(R Z4535 u38 38),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5504 u53 53),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z6881,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3495,(R Z7512 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),(R Z4830 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5726 u38 38) u50 50),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7029,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7749 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z4130 u84 84),Z141,Z141⟩,⟨Z989,(R (R Z5224 u22 22) u38 38),Z989,Z989⟩,⟨Z1905,Z6610,Z1905,Z1905⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7199,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z5361 u90 90) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2115 121),Z6791,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3335,Z7375,Z3335,Z3335⟩⟩,⟨⟨(R Z567 u28 28),(R Z4636 u53 53),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1487,(R Z5575 u50 50),Z1487,Z1487⟩,⟨Z2403,Z6899,Z2403,Z2403⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4885 u53 53) u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),Z5818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z7065,Z2623,Z2623⟩,⟨Z3759,Z7803,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5083 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6026,Z1744,Z1744⟩,⟨(R Z2665 u123 123),Z7100,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4195 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R (R (R Z5254 u22 22) u53 53) u100 100),Z1075,Z1075⟩,⟨(R Z1973 u118 118),Z6729,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3022 57),(R Z7254 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4422 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5413 u53 53) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6831,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3388,Z7437,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1579 u63 63),(R (R Z5639 u50 50) u53 53),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2463,Z6930,Z2463,Z2463⟩,⟨Z3611,Z7625,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3978 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,(R (R (R Z5142 u38 38) u50 50) u84 84),Z919,Z919⟩,⟨Z1788,Z6322,Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u100 100),Z7143,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4231 u22 22) u50 50),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1132 7),(R Z5290 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6750,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3209 126),Z7284,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4491 u50 50) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5458 u38 38) u50 50),Z1373,Z1373⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,⟨Z3445,Z7468,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4780 u22 22) u53 53) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1606,(R Z5685 u100 100),Z1606,Z1606⟩,⟨(R u108 Z2499 108),Z6976,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3647,Z7715,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5201 u22 22) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1837,Z6498,Z1837,Z1837⟩,⟨Z2863,Z7176,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z320 71),(R Z4295 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z6776,Z2058,Z2058⟩,⟨(R u126 Z3306 126),Z7340,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4567 u50 50),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5524 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2347 u125 125),Z6886,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R Z7523 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4841 u76 76) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,(R (R Z5732 u38 38) u50 50),Z1644,Z1644⟩,⟨Z2589,Z7040,Z2589,Z2589⟩,⟨Z3710,(R Z7757 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R Z4139 u84 84),Z159,Z159⟩,⟨Z1023,(R (R Z5229 u22 22) u50 50),Z1023,Z1023⟩,⟨Z1919,Z6666,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z7212,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4352,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5367 u38 38) u50 50) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3351,Z7383,Z3351,Z3351⟩⟩,⟨⟨(R Z620 u14 14),(R Z4652 u50 50),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1497 u125 125),(R Z5590 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6904,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3566,(R Z7589 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4899 u53 53) u76 76),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1689 65),(R Z5828 u53 53),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7071,Z2634,Z2634⟩,⟨Z3784,Z7815,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z7830,(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z5062 u22 22) u38 38) u84 84),Z811,Z811⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7077,Z2645,Z2645⟩⟩,⟨⟨Z164,(R Z4150 u84 84),Z164,Z164⟩,⟨Z1053,(R Z5239 u22 22),Z1053,Z1053⟩,⟨Z1951,Z6713,Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z7224,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4371,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R (R Z5378 u53 53) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6809,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3359,Z7404,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z629 78),(R Z4676 u50 50),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5601 u38 38),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2431,Z6911,Z2431,Z2431⟩,⟨Z3574,(R Z7595 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5104 u38 38) u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1758,Z6126,Z1758,Z1758⟩,⟨Z2674,(R Z7118 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z247,(R Z4203 u22 22),Z247,Z247⟩,⟨Z1108,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z6738 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7262,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4455 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R Z5431 u100 100),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3422,(R Z7446 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4764 u53 53) u76 76) u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u127 Z1586 127),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2482,Z6941,Z2482,Z2482⟩,⟨Z3618,(R Z7689 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R (R Z5172 u50 50) u84 84),Z932,Z932⟩,⟨(R u107 Z1808 107),Z6382,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2761,Z7152,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),(R Z4248 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5308 u22 22) u53 53),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3257 127),Z7314,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z450,(R Z4508 u100 100),Z450,Z450⟩,⟨Z1384,(R Z5482 u50 50),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6866,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7486,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4802 u38 38) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5696 u50 50) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6996 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3658,(R Z7739 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R (R Z5210 u22 22) u100 100),Z974,Z974⟩,⟨(R (R Z1894 u38 38) u53 53),Z6526,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u127 Z2869 127),Z7188,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4316,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,(R Z5347 u90 90),Z1187,Z1187⟩,⟨(R Z2080 u120 120),(R Z6783 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,(R Z7355 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z535 107),Z4583,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5535 u38 38),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6891 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7532,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z5745 u38 38),Z1652,Z1652⟩,⟨(R Z2608 u118 118),Z7048,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3739,Z7769,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,Z7848,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5978,Z1706,Z1706⟩,⟨Z2652,Z7084,Z2652,Z2652⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4170 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1062,(R (R Z5243 u22 22) u53 53),Z1062,Z1062⟩,⟨Z1957,Z6718,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7241,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4383,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R (R Z5397 u50 50) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2164 108),Z6816,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3376,Z7415,Z3376,Z3376⟩⟩,⟨⟨Z641,(R Z4688 u50 50),Z641,Z641⟩,⟨Z1553,Z5612,Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6917,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3593,Z7605,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3903 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5127 u38 38) u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1762 u100 100),Z6150,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2684 56),Z7126,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R (R Z4212 u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1119,(R (R Z5271 u22 22) u50 50),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3117 108),Z7269,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4474 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R (R Z5443 u38 38) u100 100),Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R Z6845 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3428,(R Z7452 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4771 u22 22) u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1591,(R Z5664 u100 100),Z1591,Z1591⟩,⟨Z2488,Z6959,Z2488,Z2488⟩,⟨Z3633,(R Z7695 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R (R Z5188 u53 53) u84 84),Z942,Z942⟩,⟨Z1822,Z6406,Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),Z7158,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4266 u90 90) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),(R (R Z5321 u50 50) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6762,Z2030,Z2030⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7330,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4524 u38 38),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1392 u123 123),(R (R Z5495 u50 50) u53 53),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2334,Z6872,Z2334,Z2334⟩,⟨Z3488,Z7496,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4820 u50 50) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5713 u38 38) u53 53),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z7011,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,(R Z7745 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4124 u22 22) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R (R Z5216 u22 22) u50 50),Z982,Z982⟩,⟨Z1900,(R Z6562 u28 28),Z1900,Z1900⟩,⟨(R u56 Z2888 56),Z7194,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4332,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u22 22),(R (R (R Z5357 u50 50) u90 90) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u57 Z2089 57),Z6787,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,Z7364,Z3327,Z3327⟩⟩,⟨⟨Z548,Z4632,Z548,Z548⟩,⟨Z1481,(R Z5545 u50 50),Z1481,Z1481⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6895,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3524,(R Z7568 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z777,(R (R Z4864 u53 53) u76 76),Z777,Z777⟩,⟨Z1658,(R (R Z5775 u50 50) u53 53),Z1658,Z1658⟩,⟨Z2613,(R Z7058 u28 28),Z2613,Z2613⟩,⟨Z3754,Z7789,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6002,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2661 u123 123),Z7092,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R (R Z5251 u22 22) u100 100),Z1072,Z1072⟩,⟨Z1965,Z6723,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4403,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z5406 u50 50) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2175 108),Z6827,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3384,Z7427,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z680 78),Z4704,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1574,(R Z5626 u50 50),Z1574,Z1574⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6925,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3608,Z7613,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3931 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5134 u53 53) u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1768,Z6202,Z1768,Z1768⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7132 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4224 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1127 u118 118),(R (R Z5286 u22 22) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),Z6747,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),Z7275,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4486 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R (R Z5450 u53 53) u100 100),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6854,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3439,Z7463,Z3439,Z3439⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4776 u22 22) u76 76),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u127 Z1597 127),(R (R Z5681 u50 50) u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2495,Z6966,Z2495,Z2495⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4007 u38 38) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R (R Z5197 u22 22) u38 38) u90 90),Z961,Z961⟩,⟨Z1830,Z6442,Z1830,Z1830⟩,⟨(R u56 Z2831 56),Z7165,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4291 u50 50) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5329 u38 38) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2048,Z6772,Z2048,Z2048⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7336,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z496,(R (R Z4539 u38 38) u53 53),Z496,Z496⟩,⟨(R (R Z1442 u84 84) u90 90),Z5511,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z6883,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,Z7515,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4832 u50 50) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R Z5727 u38 38),Z1641,Z1641⟩,⟨(R u121 Z2550 121),Z7034,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3691,(R Z7751 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z155,(R Z4131 u84 84),Z155,Z155⟩,⟨(R Z992 u28 28),(R Z5225 u22 22),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1909,Z6622,Z1909,Z1909⟩,⟨(R u56 Z2897 56),Z7200,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z334,(R Z4347 u50 50),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5363 u38 38) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6792,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,Z7377,Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4643,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1490,Z5579,Z1490,Z1490⟩,⟨Z2405,Z6900,Z2405,Z2405⟩,⟨Z3550,Z7583,Z3550,Z3550⟩⟩,⟨⟨Z783,(R (R (R Z4890 u50 50) u53 53) u76 76),Z783,Z783⟩,⟨(R u1 Z1672 1),(R Z5819 u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z7066,Z2629,Z2629⟩,⟨Z3760,Z7806,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6030,Z1746,Z1746⟩,⟨Z2666,Z7102,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4196 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5256 u22 22) u100 100),Z1103,Z1103⟩,⟨(R Z1974 u118 118),Z6731,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3033 57),(R Z7255 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4442,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5420 u38 38),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6832,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3390,Z7439,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4754 u76 76) u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1580,Z5645,Z1580,Z1580⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6931,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z7626,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3982 u22 22) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R (R Z5144 u38 38) u53 53) u84 84),Z922,Z922⟩,⟨(R Z1789 u43 43),Z6342,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7145,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z296,(R Z4235 u22 22),Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z5292 u22 22) u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6751,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7285,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4494 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5460 u38 38) u53 53),Z1375,Z1375⟩,⟨Z2308,Z6860,Z2308,Z2308⟩,⟨Z3446,Z7469,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4782 u22 22) u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1614,(R (R Z5687 u50 50) u100 100),Z1614,Z1614⟩,⟨Z2500,Z6985,Z2500,Z2500⟩,⟨Z3649,Z7716,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4019 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5202 u22 22) u50 50) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1839 u44 44),Z6502,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2864,Z7180,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z321 71),(R Z4296 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5341 u38 38) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z6777,Z2071,Z2071⟩,⟨Z3317,Z7341,Z3317,Z3317⟩⟩,⟨⟨(R Z517 u43 43),Z4570,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5526 u50 50) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z6887,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7524 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,(R Z5733 u38 38),Z1646,Z1646⟩,⟨Z2590,Z7042,Z2590,Z2590⟩,⟨Z3713,(R Z7760 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4142 u84 84) u100 100),Z160,Z160⟩,⟨(R Z1044 u22 22),(R (R Z5231 u22 22) u53 53),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1920,Z6682,Z1920,Z1920⟩,⟨(R u57 Z2945 57),(R Z7217 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4354 u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5368 u38 38) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6801,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3352,Z7386,Z3352,Z3352⟩⟩,⟨⟨(R Z621 u14 14),Z4654,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1498 u125 125),(R (R Z5592 u50 50) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6905,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3568,(R Z7590 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1692 65),(R Z5855 u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7072 u28 28),Z2635,Z2635⟩,⟨Z3789,Z7821,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z7834,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z5063 u22 22) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5962,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z7079,Z2646,Z2646⟩⟩,⟨⟨Z166,(R Z4152 u84 84),Z166,Z166⟩,⟨Z1054,(R Z5240 u22 22),Z1054,Z1054⟩,⟨Z1952,Z6714,Z1952,Z1952⟩,⟨(R u121 Z2952 121),Z7225,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4374 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5391 u50 50) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6810,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4679 u50 50) u53 53),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1541 126),(R (R Z5604 u38 38) u53 53),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6912,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5110 u84 84),Z897,Z897⟩,⟨(R Z1759 u100 100),(R Z6130 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2675,Z7121,Z2675,Z2675⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4208 u22 22) u100 100),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1113,(R (R Z5266 u22 22) u38 38),Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z6739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7265,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4463,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨(R u107 Z2226 107),(R Z6841 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,(R Z7448 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u127 Z1588 127),(R (R Z5658 u38 38) u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2485 108),Z6947,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R Z7690 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R (R Z5178 u50 50) u84 84),Z935,Z935⟩,⟨(R Z1814 u100 100),Z6394,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z7153,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z308 7),(R Z4255 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5314 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6758,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7320,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z456,(R Z4515 u38 38),Z456,Z456⟩,⟨(R Z1389 u123 123),Z5483,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2323,Z6867,Z2323,Z2323⟩,⟨Z3471,Z7490,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4807 u50 50) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,(R Z5709 u38 38),Z1633,Z1633⟩,⟨(R u121 Z2535 121),(R Z6999 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7741 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4036 u53 53) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5211 u22 22) u38 38),Z976,Z976⟩,⟨(R (R Z1895 u38 38) u53 53),Z6530,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R Z2874 u120 120),Z7189,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4322 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1189 56),(R (R Z5348 u53 53) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6784,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3322,(R Z7356 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z538 107),(R Z4627 u50 50),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5536 u38 38) u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6892,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7541,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4854 u38 38) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,(R (R Z5748 u38 38) u53 53),Z1654,Z1654⟩,⟨Z2610,Z7050,Z2610,Z2610⟩,⟨Z3741,Z7773,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5068 u22 22) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨Z2655,(R Z7085 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4172 u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1064,(R (R (R Z5247 u22 22) u38 38) u100 100),Z1064,Z1064⟩,⟨Z1959,Z6719,Z1959,Z1959⟩,⟨(R u121 Z2963 121),Z7243,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4384,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5399 u53 53) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),Z6817,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩,⟨⟨Z644,(R Z4695 u53 53),Z644,Z644⟩,⟨Z1554,(R Z5613 u53 53),Z1554,Z1554⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6919,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3595,Z7607,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3907 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z5128 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,Z6162,Z1763,Z1763⟩,⟨(R u56 Z2685 56),(R Z7129 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4215 u22 22),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1124 u118 118),(R (R Z5273 u22 22) u53 53),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z6743,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u123 123),Z7270,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4476 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5446 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6846 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3430,Z7454,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u127 Z1592 127),(R (R Z5666 u50 50) u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2489,Z6960,Z2489,Z2489⟩,⟨Z3635,Z7698,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3998 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R (R Z5194 u22 22) u90 90),Z943,Z943⟩,⟨Z1824,(R Z6410 u28 28),Z1824,Z1824⟩,⟨(R (R Z2770 u118 118) u125 125),Z7160,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4271 u38 38) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5322 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2036 56),Z6767,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7332,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4526 u38 38),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1393 u123 123),(R Z5497 u50 50),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2336,Z6875,Z2336,Z2336⟩,⟨Z3489,Z7499,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4821 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z5715 u38 38),Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z7017,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,(R Z7746 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,(R (R Z5218 u22 22) u53 53),Z983,Z983⟩,⟨Z1902,Z6594,Z1902,Z1902⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7195,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4339,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R Z5358 u90 90) u100 100),Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z6788,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,Z7370,Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4634 u53 53),Z551,Z551⟩,⟨Z1484,(R Z5560 u50 50),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6896,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3545,(R Z7578 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4877 u50 50) u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,(R Z5777 u50 50),Z1659,Z1659⟩,⟨Z2619,Z7061,Z2619,Z2619⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6010,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2663 u123 123),Z7096,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4191 u22 22) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R (R (R Z5252 u22 22) u50 50) u100 100),Z1073,Z1073⟩,⟨Z1968,Z6724,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4408 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1282 u90 90),(R (R Z5408 u53 53) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2177 108),(R Z6829 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3385,(R Z7434 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z681 78),(R Z4715 u53 53),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1575 u63 63),Z5627,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6926,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3609,Z7615,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3947,Z35,Z35⟩,⟨Z917,(R (R Z5140 u38 38) u84 84),Z917,Z917⟩,⟨Z1771,Z6206,Z1771,Z1771⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7134 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4226 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1128 u118 118),(R Z5287 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z6748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),Z7276,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4489 u50 50) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5456 u38 38),Z1370,Z1370⟩,⟨(R u108 Z2280 108),Z6856,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3441,Z7465,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4777 u22 22) u76 76),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u127 Z1598 127),(R Z5682 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u108 Z2497 108),Z6969,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3644,Z7709,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4008 u38 38) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R (R Z5198 u22 22) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,Z6450,Z1831,Z1831⟩,⟨(R (R Z2851 u53 53) u63 63),Z7166,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4292 u50 50) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z5334 u50 50) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2049 56),Z6773,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3302 126),Z7337,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z499,(R Z4547 u38 38),Z499,Z499⟩,⟨(R (R Z1443 u76 76) u90 90),Z5513,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2345 u125 125),Z6884,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,Z7517,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4834 u53 53) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R (R Z5728 u38 38) u53 53),Z1642,Z1642⟩,⟨(R u121 Z2551 121),Z7037,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,(R Z7752 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z156,(R Z4136 u84 84),Z156,Z156⟩,⟨(R Z995 u28 28),(R Z5227 u22 22),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1911,Z6634,Z1911,Z1911⟩,⟨(R (R u56 Z2903 56) u64 64),Z7208,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4348 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5365 u38 38) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z6793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z7378,Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z4650 u50 50),Z599,Z599⟩,⟨(R Z1495 u125 125),(R (R Z5587 u38 38) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2423 u43 43),Z6901,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,Z7586,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4892 u50 50) u76 76),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u1 Z1674 1),(R (R Z5824 u50 50) u53 53),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z7068,Z2632,Z2632⟩,⟨Z3762,Z7809,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5094 u84 84),Z859,Z859⟩,⟨Z1755,Z6058,Z1755,Z1755⟩,⟨(R u56 Z2671 56),Z7104,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4197 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R Z5258 u22 22) u38 38),Z1104,Z1104⟩,⟨(R Z1975 u118 118),Z6733,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3071,(R Z7256 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z386,(R Z4446 u50 50),Z386,Z386⟩,⟨(R (R Z1312 u28 28) u58 58),Z5423,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6834,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3413,Z7442,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1581,(R (R Z5653 u38 38) u100 100),Z1581,Z1581⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6934,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3614,(R Z7647 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3983 u22 22) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z5146 u38 38) u84 84),Z924,Z924⟩,⟨(R Z1790 u43 43),Z6350,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7147,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4239 u22 22) u53 53),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6753,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3245 127),Z7290,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4498 u53 53) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5467 u50 50),Z1378,Z1378⟩,⟨Z2310,Z6861,Z2310,Z2310⟩,⟨Z3447,Z7472,Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R (R Z4788 u38 38) u76 76) u90 90),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5688 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6990,Z2504,Z2504⟩,⟨Z3651,Z7725,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R Z4022 u76 76),Z87,Z87⟩,⟨Z969,(R (R Z5203 u22 22) u90 90),Z969,Z969⟩,⟨(R Z1844 u44 44),Z6506,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 Z2865 127),Z7181,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4306 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5342 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6779,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3318,Z7347,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),Z4571,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1447,(R Z5527 u100 100),Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6888,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z7526 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4844 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z5736 u38 38),Z1649,Z1649⟩,⟨Z2596,(R Z7043 u28 28),Z2596,Z2596⟩,⟨Z3715,(R Z7761 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4143 u84 84) u100 100),Z161,Z161⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5233 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1921,Z6686,Z1921,Z1921⟩,⟨(R u57 Z2946 57),Z7219,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4355 u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6804,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩,⟨⟨Z625,Z4655,Z625,Z625⟩,⟨(R Z1499 u125 125),(R Z5593 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2428 107),Z6906,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3569,(R Z7591 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z800 78),(R (R Z5058 u22 22) u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1694 65),(R (R Z5858 u50 50) u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z7073,Z2640,Z2640⟩,⟨Z3820,Z7824,Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41274 ok41274)
