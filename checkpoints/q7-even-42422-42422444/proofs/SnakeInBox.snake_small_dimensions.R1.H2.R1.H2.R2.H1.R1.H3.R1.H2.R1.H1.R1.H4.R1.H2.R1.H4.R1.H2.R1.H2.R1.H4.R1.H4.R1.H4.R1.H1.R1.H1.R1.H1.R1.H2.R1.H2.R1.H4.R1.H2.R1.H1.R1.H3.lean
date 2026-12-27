import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 10805829789) (lf 85766739230748) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 1026926274868314176) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 828750301761896460) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 79790579942186610048679940) (lf 9060384808) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 981879282806915112) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 8486529214475047567450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 7305766418486741418004) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 139646433034251) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 94563637559340) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 134705745281094) (lf 14027432081) (lf 14027432081)) (node (lf 3326221) (lf 127555698114586) (lf 3326221) (lf 3326221))) (node (node (lf 10671595675) (lf 1144008871808172056) (lf 10671595675) (lf 10671595675)) (node (lf 9076626847213796245654) (lf 112155823800372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 7231871349203642138632) (lf 17114587295) (lf 17114587295)) (node (lf 3473729) (lf 8191237165519779430438) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597573) (lf 112159246352395) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 819740902141902876) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 112158239719496) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 7305793435686459179020) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 1144008871808172043) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 100060390408232) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1103463281693196296) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105589) (lf 5903651740395191353366) (lf 2105589) (lf 2105589))) (node (node (lf 7674638256168252833928) (lf 139646433132555) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288670225) (lf 864785694508711980) (lf 3288670225) (lf 3288670225)) (node (lf 1531270608053633044) (lf 5682263782215928414216) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 882806692772347936) (lf 3195163) (lf 3195163))) (node (node (lf 2214830093) (lf 100062672109592) (lf 2214830093) (lf 2214830093)) (node (lf 104466222563498) (lf 125352379449396) (lf 104466222563498) (lf 104466222563498)) (node (lf 140752388227232) (lf 936849886690279432) (lf 140752388227232) (lf 140752388227232)) (node (lf 3244363) (lf 7305793455477668479024) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 9060286488) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 918820091528314908) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042021381) (lf 981896874993287244) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203773452495) (lf 8191048004439824875540) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6346382602072256233604) (lf 1035927976698888203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 5637734440) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697804) (lf 134705744871444) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153061708850118846) (lf 7231862349700968775702) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14161240211) (lf 139646433312779) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1144008871808499756) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 6051207670890045292552) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413179532) (lf 126450682986520) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823216672815) (lf 918834385179476022) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474425509) (lf 8781587002582412951560) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391835) (lf 936859785516154954) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 85766739034119) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 9371927859933582409756) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 1144026463994724428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 8191093040436098662420) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 105560230330379) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1026940568519524392) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 134705745018918) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 105557411561496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 1144014369366392884) (lf 105015777091763) (lf 105015777091763)) (node (lf 745549) (lf 6125039683181291503624) (lf 745549) (lf 745549)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 85767544438812) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833759) (lf 9371972910223507357750) (lf 140200551833759) (lf 140200551833759)) (node (lf 13208400242012121219110) (lf 8781316788803793485836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457387) (lf 1044957172628963398) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 1026906483658752028) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545760) (lf 1144019866924777536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638249700) (lf 7305658327697637818380) (lf 15638249700) (lf 15638249700))) (node (node (lf 79174032212100) (lf 7113867275) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333091880732508196) (lf 94566053412904) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 1035947769116541018) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800631) (lf 8191237155624174780436) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 981896878281670732) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 134706148212846) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 6125057710773940551712) (lf 3260687) (lf 3260687))) (node (node (lf 14698127515) (lf 112155286732824) (lf 14698127515) (lf 14698127515)) (node (lf 12886417590) (lf 119852807913524) (lf 12886417590) (lf 12886417590)) (node (lf 17114587343) (lf 828755799051681800) (lf 17114587343) (lf 17114587343)) (node (lf 3227973) (lf 1044943976341749798) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 85771235328024) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8043645193033766928412) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 8053751880) (lf 15235342531) (lf 15235342531)) (node (lf 7449960551) (lf 6051207677487115059220) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 9328721972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1103473177297993736) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007229) (lf 8191048005539336503318) (lf 2007229) (lf 2007229))) (node (node (lf 5570207763) (lf 119856096428122) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 94566053642284) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827015) (lf 6493920521460625080328) (lf 1827015) (lf 1827015)) (node (lf 3391773) (lf 127555698163744) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 105558753935384) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465551409306) (lf 864791189650931766) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181459491) (lf 7305766411889671651336) (lf 7181459491) (lf 7181459491)) (node (lf 3391821) (lf 8191246178216592326704) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 119855827861528) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 918820093004709916) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 112158239785036) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407076245678) (lf 6493974571253223391252) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 1144014369366392843) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 139646433034280) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1103490770692259866) (lf 5436465227) (lf 5436465227)) (node (lf 2105599) (lf 7231871356900223533078) (lf 2105599) (lf 2105599))) (node (node (lf 46731190542357) (lf 85765396856856) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347856932) (lf 1026915281094344748) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909905995) (lf 7231799291609604079624) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522857) (lf 7231916400593078714404) (lf 3522857) (lf 3522857))) (node (node (lf 4228128799) (lf 1026940568519524376) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 9371864823832450269238) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277151) (lf 7305793463174249873470) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 85770967351324) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 1035913683316555804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503777987) (lf 119853881704532) (lf 15503777987) (lf 15503777987)) (node (lf 2007267) (lf 7674593213570546450452) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 112159246352456) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1144034160575987752) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1103490772168654896) (lf 16040714443) (lf 16040714443)) (node (lf 3383707) (lf 1044942875756363798) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488019) (lf 119852807553048) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 981890277923356724) (lf 105015777091735) (lf 105015777091735)) (node (lf 630813) (lf 7231844327605877866504) (lf 630813) (lf 630813)) (node (lf 3424565) (lf 1044931881713664038) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 85769960357916) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 981890277923422272) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 828744804203675660) (lf 135805726957799) (lf 135805726957799)) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 1144000075715215388) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 981890279936835648) (lf 4765294659) (lf 4765294659)) (node (lf 1908964) (lf 7305703363693911605260) (lf 1908964) (lf 1908964))) (node (node (lf 9664798854) (lf 139646432772107) (lf 9664798854) (lf 9664798854)) (node (lf 1400875) (lf 4832264232) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1144034160576233562) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783927) (lf 1044943975133790228) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 1144026463994478599) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 8412535047308448284716) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 5903588682303826657288) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 7231871362397781671968) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 126450682724376) (lf 1286173) (lf 1286173)) (node (lf 1573049) (lf 8053751860) (lf 1573049) (lf 1573049)) (node (lf 1826977) (lf 7231916385199915925512) (lf 1826977) (lf 1826977)) (node (lf 3227975) (lf 7674737340853250474026) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 94567060045848) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9371810766343270563868) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 119854821228616) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 7231799298206673846292) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136196747268) (lf 9328820276) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 105557948629032) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 134705744773128) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438225983) (lf 828750302432985110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 125351439925259) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 8412634126500250615852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1630359) (lf 7305577260705321746440) (lf 1630359) (lf 1630359)) (node (lf 3277089) (lf 8191237162221244547104) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 105560230330392) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 9371810780636921724982) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 8191237149027105013768) (lf 15504007363) (lf 15504007363)) (node (lf 3260753) (lf 891820490707484740) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000343173) (lf 9060565016) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 1026906483659014172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 981896876067078220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449747505) (lf 7674566191972782178324) (lf 7449747505) (lf 7449747505))) (node (node (lf 385055) (lf 105558753935367) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 112157300195368) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1103478676735262756) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 1026906483658555416) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347742228) (lf 1144008871808794668) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 8191029983444245594120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 882806693040783396) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 125351439925272) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 100063611879478) (lf 17114341567) (lf 17114341567)) (node (lf 9003056068993060733092) (lf 828743704692031500) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375461) (lf 7674737355146901635140) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 85769960259595) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 1144000075715657756) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453641) (lf 125352379449428) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 7305703368091958116372) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 119852807815179) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 126450951569448) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 134703463465030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260681) (lf 1044949472826228758) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 139646432772120) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 1144019866924613684) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913288357382577569822) (lf 8191075019440519381000) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162431) (lf 909828290939273254) (lf 3162431) (lf 3162431))) (node (node (lf 35736342732825) (lf 7527046286976412385308) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421881) (lf 1144019866924679232) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805324288167) (lf 7674521151578461880332) (lf 135805324288167) (lf 135805324288167)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 819740899725983772) (lf 6644097059) (lf 6644097059)) (node (lf 5570617411) (lf 1035933474525855808) (lf 5570617411) (lf 5570617411)) (node (lf 1630363545429098538) (lf 909828289194442764) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 221195) (lf 94563637493767) (lf 221195) (lf 221195)) (node (lf 10994736874783114616842) (lf 125351036878888) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 44535388921869) (lf 126451891126374) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 8191291198819703324692) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940553) (lf 7114227723) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 7527136367765052981292) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 7305541231908302716936) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 828759099197227040) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 864791188308672536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259563) (lf 119853881704500) (lf 12819259563) (lf 12819259563)) (node (lf 2105553) (lf 855785093397463048) (lf 2105553) (lf 2105553)) (node (lf 3457353) (lf 936849889374634032) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 100059182202891) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 1026906483658915868) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 1144039658134208584) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324327) (lf 1044917586854330388) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 864791188308672523) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1103472078591655956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1720444884026638398) (lf 7674566193072293806102) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403111059) (lf 126452897874022) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1026915279752036396) (lf 3691421747) (lf 3691421747)) (node (lf 14161600663) (lf 1044916486537379848) (lf 14161600663) (lf 14161600663)) (node (lf 3162407) (lf 1044943975939096608) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 112157300195352) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 1026920777310076982) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848542244) (lf 8191246156226359771144) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473749) (lf 1071964475802632260) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1144000075715477532) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1026932873280389196) (lf 1630279) (lf 1630279)) (node (lf 24696717360) (lf 6493992585651732906004) (lf 24696717360) (lf 24696717360))) (node (node (lf 1187979) (lf 981890280943468608) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 125351037141032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1103512761596231716) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 936849887629803542) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 1144000075715018776) (lf 85771907383428) (lf 85771907383428)) (node (lf 65424633159703) (lf 100061195714612) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489179290) (lf 7305604282303086018568) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440941) (lf 7305766427282834440228) (lf 3440941) (lf 3440941))) (node (node (lf 10805829787) (lf 819740897712603164) (lf 10805829787) (lf 10805829787)) (node (lf 17114325175) (lf 981884781439172662) (lf 17114325175) (lf 17114325175)) (node (lf 56631493189671) (lf 7453151215494289850380) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457383) (lf 7674755370644922777670) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40133852209157) (lf 9060286504) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035923583015338118) (lf 864785690750451752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477224663142137864) (lf 1144040757645852756) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1728691) (lf 891813891221798932) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 125351037042699) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 819749693805723692) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 1103490773510832196) (lf 5436448841) (lf 5436448841)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 94563637493784) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 125351037042740) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587355) (lf 7231862342004387381256) (lf 17114587355) (lf 17114587355)) (node (lf 3326271) (lf 1071957877524906022) (lf 3326271) (lf 3326271))) (node (node (lf 10625612834976808796176) (lf 774704905868115996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744801) (lf 918839884214009920) (lf 141300197744801) (lf 141300197744801)) (node (lf 127008828350631) (lf 828747003226963980) (lf 127008828350631) (lf 127008828350631)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 918820090991247388) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695665) (lf 1035933474257272896) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 7305631306099873546252) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 79791760533807327459983364) (lf 5637472267) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1026915279751708712) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1026940568922259546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 1044939577087213588) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 112159246417996) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 981879282806980652) (lf 16040452267) (lf 16040452267)) (node (lf 114912791199888) (lf 134705745313866) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162383) (lf 7305793443383040573466) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 100059182432280) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 981896874993221684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070927) (lf 7305658325498614562824) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 85763786211335) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 9371765730346996776988) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1144026463994478664) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 7674737324360576057356) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 105562444922932) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 918834384642424872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448781) (lf 1103464381204840456) (lf 5436448781) (lf 5436448781)) (node (lf 2105581) (lf 828747003898052630) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 1035947767908483083) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 9371810775139363586092) (lf 4362477585) (lf 4362477585)) (node (lf 1827027) (lf 5903624711100845686792) (lf 1827027) (lf 1827027)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315))) (node (node (lf 1946329101) (lf 1144014369366392856) (lf 1946329101) (lf 1946329101)) (node (lf 104466222563482) (lf 1144039658134208564) (lf 104466222563482) (lf 104466222563482)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 7674728336952530599984) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 112159246352408) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 8043699236229295472668) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926090784102505085681668) (lf 1026932871938080844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203773452463) (lf 1044919785877618708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 100064618692662) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 125351037042728) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 1103489670912180246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153061708849987774) (lf 7305649325995941199894) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7748434236364146507923) (lf 139646433427467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 981879283881033772) (lf 12282388627) (lf 12282388627)) (node (lf 6376087635) (lf 6124994647185017716744) (lf 6376087635) (lf 6376087635)) (node (lf 3326247) (lf 7674593222366639472676) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 7114227736) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 8043699250522946633782) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307497681061) (lf 5534689831825006821388) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162463) (lf 127556906319946) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7231862348606289805445) (lf 85770967253020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 1026906484061798428) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 1144026463994839116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 679987) (lf 6494001592850987663380) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 105561169854475) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1035947767908483112) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 134705745051690) (lf 16040730831) (lf 16040730831)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251))) (node (node (lf 10256524826167014998022) (lf 4832165912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107957927) (lf 105557948629044) (lf 101717107957927) (lf 101717107957927)) (node (lf 745501) (lf 6493974564656153624584) (lf 745501) (lf 745501)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 981870486713860124) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 100063612059702) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407277777123) (lf 5903633720499123699724) (lf 131407277777123) (lf 131407277777123)) (node (lf 3285391) (lf 8191291228506517274698) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 1035913683047710748) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595480224) (lf 8412697187890150195264) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638249700) (lf 7453232280287582666764) (lf 15638249700) (lf 15638249700))) (node (node (lf 79174032212100) (lf 9329000488) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333088032240467976) (lf 1144008871808172072) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 927853687049044106) (lf 9371981937213971415130) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798647) (lf 7453376399873705295892) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1026932871938015239) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 819749695013699628) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 5460866824533992112136) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 7305649331493499338784) (lf 3293455) (lf 3293455))) (node (node (lf 14698143899) (lf 5637570584) (lf 14698143899) (lf 14698143899)) (node (lf 12886417590) (lf 125351037141044) (lf 12886417590) (lf 12886417590)) (node (lf 17114587295) (lf 7231889363602151653384) (lf 17114587295) (lf 17114587295)) (node (lf 3342661) (lf 1044949473899970598) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 2684551175) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 8486367050803601473564) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 139646433132616) (lf 14161633475) (lf 14161633475)) (node (lf 8523735147) (lf 6124994653782087483412) (lf 8523735147) (lf 8523735147))) (node (node (lf 81000833945388945089052676) (lf 5637570567) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1035927976698888232) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1103478674856214536) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941693) (lf 6051252714582900473878) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 119854821228555) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 1144008871808401452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023647) (lf 828743704423596040) (lf 2023647) (lf 2023647)) (node (lf 3178785) (lf 7305766425083811184672) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638235) (lf 981890277923356696) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581245) (lf 8043645207327418089526) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 1044943977012838448) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 125353386082328) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 918820093944234012) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1144026463994544204) (lf 125907840311429) (lf 125907840311429)) (node (lf 139654017433774) (lf 828750302298767380) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 385041) (lf 105557948628999) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 112155823800360) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1103490771094913056) (lf 5436465223) (lf 5436465223)) (node (lf 17249067201) (lf 7305658333195195957270) (lf 17249067201) (lf 17249067201))) (node (node (lf 46732801155093) (lf 819740897712504856) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 9371972904725949218860) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7305703376888051138596) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 119854821228568) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 981884780365381686) (lf 12953575607) (lf 12953575607)) (node (lf 130307497435301) (lf 6124985642184786214924) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 8191237178713918963774) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 85771235786780) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1035913684256079900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 119854821228628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007251) (lf 8191102047635353419796) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 112159514787912) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 125351439925288) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1103496269726875696) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 125351036780568) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 1026926274868150324) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 7305631303900850290696) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 855785095410728998) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 1144000075715117084) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 1026926274868215872) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 7231799293808627335180) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 7084369465202851627036) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 9371927879724791709760) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 7674638245168773726220) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9664798852) (lf 94561490010119) (lf 9664798852) (lf 9664798852)) (node (lf 58826892337187) (lf 112155286732840) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 1035953265735155812) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 7674755343157132083220) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 119856096297044) (lf 14026940557) (lf 14026940557)) (node (lf 3288719401) (lf 819749697295401004) (lf 3288719401) (lf 3288719401)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 7305658338692754096160) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 7113965592) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341483) (lf 139646433132596) (lf 12819341483) (lf 12819341483)) (node (lf 17248805073) (lf 7305703361494888349704) (lf 17248805073) (lf 17248805073)) (node (lf 3260743) (lf 1044943976610185258) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 9060122648) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 918820090991411228) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336097181763) (lf 1144034160575987784) (lf 42336097181763) (lf 42336097181763)) (node (lf 7449927727) (lf 7305586274501646270484) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 8053489675) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 918839882200645672) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871693) (lf 1103463281961631756) (lf 130305886871693) (lf 130305886871693)) (node (lf 1720444884563640414) (lf 7010483406417541988374) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 125352379449355) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 918828890037256236) (lf 105564995960976) (lf 105564995960976)) (node (lf 2023575) (lf 7453151213295266594824) (lf 2023575) (lf 2023575)) (node (lf 3326241) (lf 1044942876427452448) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638229) (lf 1144019866924613656) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 918834384642572342) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 1044942874816839688) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 909834889216999492) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 9060679704) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 1035913683047972892) (lf 125355399856260) (lf 125355399856260)) (node (lf 125357547602052) (lf 981896877006602316) (lf 125357547602052) (lf 125357547602052)) (node (lf 24696963152) (lf 8191075026037589147668) (lf 24696963152) (lf 24696963152))) (node (node (lf 647199) (lf 105558753935371) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 112158239719464) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 7674638250666331865110) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 1035913683047514136) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 864791188308672564) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1044917586049024008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 891813892295540772) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 1144039658134208536) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117047) (lf 1144014369366638646) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074083391570215076) (lf 7010429357724455305228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 1044943978355015748) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 1144000075715018763) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1144000075715772444) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120437257) (lf 1144039658134208596) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 7453277320681902964756) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 119856096297032) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8053932072) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 134704134553680) (lf 1712209) (lf 1712209)) (node (lf 3293449) (lf 828750302701420570) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 94561490010136) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 112155286896692) (lf 100617327796375) (lf 100617327796375)) (node (lf 1576329145188204574) (lf 1044923083607244808) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3244351) (lf 936849888703545382) (lf 3244351) (lf 3244351))) (node (node (lf 35736342700049) (lf 774704903452196892) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 918839882737614912) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 8191029985643268849676) (lf 128108608413863) (lf 128108608413863)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 9059893259) (lf 1138821) (lf 1138821)) (node (lf 3422904355) (lf 8412535038512355262492) (lf 3422904355) (lf 3422904355)) (node (lf 6644359235) (lf 1144019866925072448) (lf 6644359235) (lf 6644359235)) (node (lf 1630363545428901930) (lf 936849886958714892) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 352267) (lf 94563637493771) (lf 352267) (lf 352267)) (node (lf 10994736874783047434250) (lf 8053489704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 1144040757645885542) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 1044949472692011028) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 9329000532) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 864785692092792876) (lf 4362477613) (lf 4362477613)) (node (lf 5704933445) (lf 7674476113383164837896) (lf 5704933445) (lf 5704933445)) (node (lf 3326231) (lf 7231916398394055458848) (lf 3326231) (lf 3326231))) (node (node (lf 1946378261) (lf 100061195714584) (lf 1946378261) (lf 1946378261)) (node (lf 12819259547) (lf 119854821228596) (lf 12819259547) (lf 12819259547)) (node (lf 1712289) (lf 882806691161735176) (lf 1712289) (lf 1712289)) (node (lf 3490121) (lf 127555698294832) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 105557411430407) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 85769021095964) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505183301) (lf 8053932104) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833839) (lf 828747003763834900) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 100060390408199) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 105561169854504) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 134702523645972) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310388927) (lf 8191075027137100775446) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 126451891093515) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1035922479140995116) (lf 3557187619) (lf 3557187619)) (node (lf 16577716423) (lf 8781316786604770230280) (lf 16577716423) (lf 16577716423)) (node (lf 3211559) (lf 7674755349754201849888) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 1144026463994478616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211743) (lf 100062672257078) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603336999258325028) (lf 1044943974328483848) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490133) (lf 936857586492899398) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 85770967089180) (lf 13221601413) (lf 13221601413)) (node (lf 25841275035683) (lf 8412697168098940895260) (lf 25841275035683) (lf 25841275035683)) (node (lf 56629748359235) (lf 9371972922318135263308) (lf 56629748359235) (lf 56629748359235)) (node (lf 974947) (lf 828752501322055700) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 981890277923356683) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 7114227752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 3293443) (lf 999900282413105174) (lf 3293443) (lf 3293443))) (node (node (lf 10470203524) (lf 94560953106456) (lf 10470203524) (lf 10470203524)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 7453178234893030866952) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457325) (lf 7305793448880598712356) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 864776894657396764) (lf 10805829783) (lf 10805829783)) (node (lf 17114325167) (lf 981884782378696758) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 8191264204709729747014) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40133852274697) (lf 4832165899) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 94562832187432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8053932116) (lf 1663051) (lf 1663051)) (node (lf 1108019663920054450) (lf 909828289731313684) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214731789) (lf 7114129419) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 864785690750517292) (lf 12819243183) (lf 12819243183)) (node (lf 5436416017) (lf 1103496271069052996) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 7305658335394219212826) (lf 3244301) (lf 3244301))) (node (node (lf 10404098780955983101962) (lf 1026915279751708696) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7010591510958326464662) (lf 126450682888244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070879) (lf 7674584199774221926408) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808763408) (lf 9371720694350722990108) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115557171377) (lf 918839885153534016) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 7305604284502109274124) (lf 135805726941383) (lf 135805726941383)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 85767544537116) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 105560230494272) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 7674566187574735667212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 79791760605864921497911300) (lf 9328820264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 1035922479140667432) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 1026940569861783642) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 112159514853452) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 94566053478444) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 134705745363024) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 7453376403172240179226) (lf 3211535) (lf 3211535))) (node (node (lf 10537361555) (lf 105557411659800) (lf 10537361555) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 1026932871938015284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 7674593206973476683784) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 85770966892568) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 864776895194464284) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 125351037141064) (lf 13624729795) (lf 13624729795)) (node (lf 130307430383788) (lf 1044943974596919308) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1663115) (lf 4832264199) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 100061195714600) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 1103469878763061256) (lf 5167947789) (lf 5167947789)) (node (lf 2105533) (lf 7231817313704694988822) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 119853881704455) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 981879282807144492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728711) (lf 6051198663690790535176) (lf 1728711) (lf 1728711)) (node (lf 3277083) (lf 936849888300892192) (lf 3277083) (lf 3277083))) (node (node (lf 10477894764999764770828) (lf 105557948629016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104466222497946) (lf 1144040757645852724) (lf 104466222497946) (lf 104466222497946)) (node (lf 7181475939) (lf 127555697967112) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 8191237171017337569328) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 9060384792) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8412634117704157593628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1035940071327039564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139654017630414) (lf 6051252713483388846100) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7527046280383705464964) (lf 100064887128118) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 7114129448) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 1103490770423824406) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153061708313116862) (lf 7674584207470803320854) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1220629) (lf 85764591550488) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 981879284820557868) (lf 1466531) (lf 1466531)) (node (lf 6376087627) (lf 6493929528659879837704) (lf 6376087627) (lf 6376087627)) (node (lf 3424553) (lf 1044926384021225508) (lf 3424553) (lf 3424553))) (node (node (lf 2214846491) (lf 8053751832) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 8412634131997808754742) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307766132933) (lf 5682263784414951669772) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211615) (lf 999913478834339920) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1105927) (lf 85766739034123) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 1026906485001322524) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736546106405347334) (lf 1026940568519524436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1666396739890462770) (lf 828753600833699860) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 1144019866924613643) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 119853881704488) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 134702523875376) (lf 13893198023) (lf 13893198023)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856673923078) (lf 112155286634520) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107957911) (lf 918839882200645684) (lf 101717107957911) (lf 101717107957911)) (node (lf 696397) (lf 828750301493461000) (lf 696397) (lf 696397)) (node (lf 3375413) (lf 7305703377987562766374) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 1026906483658653724) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 918839882200711232) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 6124994649384040972300) (lf 128108608643271) (lf 128108608643271)) (lf 3375473)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 85769020932124) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 8486484164185122619456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638249700) (lf 828759097855049740) (lf 15638249700) (lf 15638249700))) (node (node (lf 79174032212100) (lf 9060679720) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333091880732508168) (lf 100059182432296) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981897982156300426) (lf 119854821359706) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114783975) (lf 7674737328758622568468) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 1026932874287022156) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 819749695819005996) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586579) (lf 5534653800828964536328) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 7674584212968361459744) (lf 3326223) (lf 3326223))) (node (node (lf 14698111123) (lf 119852807651352) (lf 14698111123) (lf 14698111123)) (node (lf 1515702) (lf 126450682986548) (lf 1515702) (lf 1515702)) (node (lf 1827025) (lf 7305676339897124077576) (lf 1827025) (lf 1827025)) (node (lf 3162439) (lf 127555698245674) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 9060024344) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 864776897476165660) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1026940568519524424) (lf 15235375299) (lf 15235375299)) (node (lf 7449960527) (lf 6493929535256949604372) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017446539126980612) (lf 9060384820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 100062672109608) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 134702523547656) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753864851644) (lf 6125039690877872898070) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 3422740499) (lf 1144034160575987723) (lf 3422740499) (lf 3422740499)) (node (lf 105564995961004) (lf 918828887621337132) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826967) (lf 7010429355525432049672) (lf 1826967) (lf 1826967)) (node (lf 3211553) (lf 7305793446681575456800) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 1026926274868150296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548461) (lf 8412580088802280210486) (lf 1548461) (lf 1548461)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 891817192172601406) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 125353654517784) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 9371864809538799108124) (lf 94569074278532) (lf 94569074278532)) (node (lf 125358017388738) (lf 8412697194487219961932) (lf 125358017388738) (lf 125358017388738)) (node (lf 1144045712428351662) (lf 7231844334202947633172) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385035) (lf 105562176553024) (lf 385035) (lf 385035)) (node (lf 103915728511117) (lf 981896874993221672) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 134705744969760) (lf 6376005711) (lf 6376005711)) (node (lf 2105537) (lf 7674593214670058078230) (lf 2105537) (lf 2105537))) (node (node (lf 46732801187861) (lf 864776894657298456) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 1035922479409578028) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 7453160220494521352200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195179) (lf 7674638258362913259556) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1144034160575987736) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 1026920777310175286) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229124) (lf 6272559594774731063308) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342687) (lf 7674737351848366751806) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 1026906483658555399) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 9371981903129110954012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 1144034160575987796) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007219) (lf 1044926382947483668) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 5637734407) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 125352379449384) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 134705745100848) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 7113867288) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 1035933474257109044) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 7453205256490795139080) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 774704901304713244) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 105560230395968) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777063) (lf 7305586270103599759372) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 819740898920677404) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 1026926275271098432) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 882806691430170636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 819749693805658119) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 5637570600) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 9371981942711529554020) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 8191264177221939052564) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 125353386082388) (lf 10805715081) (lf 10805715081)) (node (lf 4362477615) (lf 9371765739143089799212) (lf 4362477615) (lf 4362477615)) (node (lf 1728659) (lf 828739306377019400) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 7674593220167616217120) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 8053489688) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341467) (lf 1026940568519524404) (lf 12819341467) (lf 12819341467)) (node (lf 14966988961) (lf 7674638242969750470664) (lf 14966988961) (lf 14966988961)) (node (lf 3293511) (lf 882806693846089776) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 9328558104) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 85767544700956) (lf 55528357404707) (lf 55528357404707)) (node (lf 46734143692867) (lf 125351439925320) (lf 46734143692867) (lf 46734143692867)) (node (lf 8523735119) (lf 7674521155976508391444) (lf 8523735119) (lf 8523735119))) (node (node (lf 112710479126669) (lf 139646432870411) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 105558753935400) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 1103490769752735756) (lf 130306155323589) (lf 130306155323589)) (node (lf 1720444884563640382) (lf 7231844335302459260950) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 1144039658134208523) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 9371864818334892130348) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005383) (lf 7674512142180183867400) (lf 14967005383) (lf 14967005383)) (node (lf 3195173) (lf 7453376406470775062560) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638221) (lf 5637734424) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 100061195862070) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 936856486981271620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221568645) (lf 139647037456408) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 85769021194268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 9371927886321861476428) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 24696963120) (lf 1044923084412551188) (lf 24696963120) (lf 24696963120))) (node (node (lf 647215) (lf 105562445086784) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 1144026463994478632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1103496268921569316) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 882806692101259286) (lf 3227907) (lf 3227907))) (node (node (lf 10470203538) (lf 85769020735512) (lf 10470203538) (lf 10470203538)) (node (lf 30239992635415) (lf 100060390408244) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489244874) (lf 5903651732698609958920) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375405) (lf 936849888569327652) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 774704900767809564) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 8412697182392592056374) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 7231790286609372577804) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424613) (lf 8191291225207982391364) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 9060122664) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 94561490010152) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477224663142154308) (lf 126450951569492) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1859795) (lf 7674638249566820237332) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 125351037042695) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 139646433312808) (lf 7449600047) (lf 7449600047)) (node (lf 44535523156041) (lf 16443572408) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326217) (lf 7305631313796454940698) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 819749693805658136) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 5637734452) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827035) (lf 8781370829800298774536) (lf 1827035) (lf 1827035)) (node (lf 3277119) (lf 999900283486847014) (lf 3277119) (lf 3277119))) (node (node (lf 87045020344130017658339344) (lf 8043555121041219354652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691389089) (lf 8043699256020504772672) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 1044917586317459468) (lf 131407143526599) (lf 131407143526599)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 981896874993221704) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 127555697999884) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 614411) (lf 94565113888779) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 139646432870440) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 1144040757646000230) (lf 5167996941) (lf 5167996941)) (node (lf 25233924214) (lf 1044957169273520148) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027071633) (lf 9060679764) (lf 14027071633) (lf 14027071633)) (node (lf 3288702993) (lf 8043645201829859950636) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 1044912088490803208) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490073) (lf 7305703374689027883040) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 981884780365135896) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819194011) (lf 1144034160575987764) (lf 12819194011) (lf 12819194011)) (node (lf 2105505) (lf 891813890416492552) (lf 2105505) (lf 2105505)) (node (lf 3162443) (lf 1071957878195994672) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 105562176487448) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 85769960620060) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 139646433312840) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 7305604288900155785236) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 100064618414134) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 1144019866924613672) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697860) (lf 1103489670777962516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773386943) (lf 1044923084546768918) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 1144040757645852683) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 94565114216492) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 5682272789415183171592) (lf 14966907031) (lf 14966907031)) (node (lf 3227943) (lf 1044949473497317408) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228684) (lf 119852807913496) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823350956087) (lf 100063611781174) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848296484) (lf 8191291192222633558024) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539285) (lf 999907981276201030) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 85771235524636) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546787) (lf 981870487788011548) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630151028807) (lf 1035940071595622476) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 7305649324896429572116) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 981890281211904064) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 8053751848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 134702523793446) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 127555698081814) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 3489988632) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 1026920777309929524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 8191047997842755108872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 85766739132444) (lf 12819112095) (lf 12819112095)) (node (lf 17114325151) (lf 9371927874227233570870) (lf 17114325151) (lf 17114325151)) (node (lf 65427854647335) (lf 8191020978444014092300) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 1044949476047454278) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40134926016521) (lf 112155286634503) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 918828887084204072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 139646433312852) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 936849887495585812) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 9060679752) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 94562832252972) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 134705745264708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 7305676349792728727578) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 8053653556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2089183) (lf 1044925282630533128) (lf 2089183) (lf 2089183)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193))) (node (node (lf 10625612834976674545680) (lf 819740897712701468) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 106115557171361) (lf 9371864829330008408128) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941351) (lf 7453178237092054122508) (lf 135805726941351) (lf 135805726941351)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933595545776) (lf 105561170018368) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 828753600296828940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 79791760605869320014209030) (lf 126453166161960) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 94565113888808) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 9371972930014716657754) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 7674728321559367811092) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 981896874993221639) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1144008871808237612) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 134705745477726) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 7674737332057157451802) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 4832264216) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886417590) (lf 1144026463994478644) (lf 12886417590) (lf 12886417590)) (node (lf 14967070879) (lf 1044926382142177288) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 8191246172719034187814) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 85763786211339) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 864776895999770652) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 7114227784) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 9060286516) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 981884780365135912) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 1103472077786349576) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007277) (lf 7305604289999667413014) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 119853881704459) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 94565114118188) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728663) (lf 6124985639985762959368) (lf 1728663) (lf 1728663)) (node (lf 3326235) (lf 999900283084193824) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397525) (lf 918839882200645656) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366039781530) (lf 864791188845625398) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181492323) (lf 1071957875511640072) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 7674737344151785357360) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 9328820248) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 8486421093999130017820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 112157300260940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139654017630382) (lf 6125039689778361270292) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7527046286980976582794) (lf 100063611633675) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 8053653544) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 134705744887830) (lf 1695823) (lf 1695823)) (node (lf 1148553160883421374) (lf 828753600967917590) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29139004497941) (lf 774704900767711256) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 9371927868729675431980) (lf 1466515) (lf 1466515)) (node (lf 6107586635) (lf 828744803935240200) (lf 6107586635) (lf 6107586635)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 139646433132568) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 918834386655871030) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 130307766132901) (lf 5903624713299868942348) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244383) (lf 127557308973136) (lf 3244383) (lf 3244383)))) (node (node (node (lf 73735) (lf 85771235688476) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 9371972895929856196636) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 1035947767908483156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 7305658332095684329492) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 112155286896647) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 119854821228584) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1103489672657010736) (lf 14966972619) (lf 14966972619)) (node (lf 3514795) (lf 8191237156723686408214) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 5637472280) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 105558753935412) (lf 105015777091751) (lf 105015777091751)) (node (lf 696349) (lf 7010483398720960593928) (lf 696349) (lf 696349)) (node (lf 3391797) (lf 7674638259462424887334) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 85769020833820) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 105558754000960) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 6493929530858903093260) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 85769960456220) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 981890278997311552) (lf 1597507) (lf 1597507)) (node (lf 1908966) (lf 7231916387398939181068) (lf 1908966) (lf 1908966))) (node (node (lf 9195012228) (lf 8053391371) (lf 9195012228) (lf 9195012228)) (node (lf 1333091880732491784) (lf 105557411659816) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981896882577490058) (lf 1144034160576118874) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2089207) (lf 8191246162823429537812) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 112157300195339) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 8043600165833586163756) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470404363979179180050) (lf 5682227753418909384712) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 125351036878872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12886417590) (lf 7114227764) (lf 12886417590) (lf 12886417590)) (node (lf 2105567) (lf 828759097586614280) (lf 2105567) (lf 2105567)) (node (lf 3211591) (lf 7305793452179133595690) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 2684551179) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 864776898415689756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 119853881704520) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960495) (lf 828744804740546580) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017453136398098442) (lf 5637570571) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 1144014369366392872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871749) (lf 1103490769484300296) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089087) (lf 6493974572352735019030) (lf 2089087) (lf 2089087))) (node (node (lf 5570224147) (lf 1144034161448697946) (lf 5570224147) (lf 5570224147)) (node (lf 97318457409680) (lf 8043699245025388494892) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023623) (lf 7231790284410349322248) (lf 2023623) (lf 2023623)) (node (lf 3244321) (lf 7674728328156437577760) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 1035933474257109016) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548445) (lf 864791191127326774) (lf 1548445) (lf 1548445)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 127556101013566) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 126452897726488) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 981870486714220572) (lf 125355869642914) (lf 125355869642914)) (node (lf 112163408068740) (lf 8486484170782192386124) (lf 112163408068740) (lf 112163408068740)) (node (lf 1144045712428351662) (lf 7305631310497920057364) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385031) (lf 105557948629003) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 1026932871938015272) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1103473179177041956) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 7231916392896497319958) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 85766739034136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 94566053920812) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 1044931881579446308) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1035953265466703896) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 100062672355382) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 1044943977952362558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 85769020735499) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 85769960898588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 125351439925332) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 828759098391920660) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 9060384840) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1144039658134208552) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 134703329247300) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 1044943975268007958) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 8053391384) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 105561169854516) (lf 135802102669479) (lf 135802102669479)) (node (lf 1576312102422429726) (lf 7674566185375712411656) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3359031) (lf 891813892429758502) (lf 3359031) (lf 3359031))) (node (node (lf 35736342749209) (lf 774704902646890524) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 105561169920064) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 7453160222693544607756) (lf 135805324288199) (lf 135805324288199)) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 7527091322972686172188) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 9371972915721065496640) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 891813890684928012) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 106507) (lf 819749693805658123) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 119852807651368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 1144039658134257764) (lf 5436448843) (lf 5436448843)) (node (lf 2023607) (lf 1044946174157078548) (lf 2023607) (lf 2023607))) (node (node (lf 11879456905) (lf 126450682986507) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 864785691287486508) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 7231754255613330292744) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 7305676353091263610912) (lf 3277079) (lf 3277079))) (node (node (lf 2214830107) (lf 139646432870424) (lf 2214830107) (lf 2214830107)) (node (lf 12684976283) (lf 1035947767908483124) (lf 12684976283) (lf 12684976283)) (node (lf 17248805025) (lf 1044931879700398088) (lf 17248805025) (lf 17248805025)) (node (lf 3342663) (lf 891813893100847152) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 100059182202887) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 981870486714122268) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 125352379449416) (lf 55531042021443) (lf 55531042021443)) (node (lf 8523735087) (lf 8191029990041315360788) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 864791188308672519) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 981890277923356712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724033677) (lf 134705744805900) (lf 114912724033677) (lf 114912724033677)) (node (lf 1720444884563509310) (lf 7305631311597431685142) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 126450951569419) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 981879282807242796) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 8191020976244990836744) (lf 14967005335) (lf 14967005335)) (node (lf 3227941) (lf 7674737335355692335136) (lf 3227941) (lf 3227941))) (node (node (lf 103914386137229) (lf 139646433034264) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 981884780365283382) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 7674737322161552801800) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391829) (lf 127556503666756) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 85771235426332) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642884) (lf 85769960718364) (lf 125355869642884) (lf 125355869642884)) (node (lf 125358017388676) (lf 1026932872340865100) (lf 125358017388676) (lf 125358017388676)) (node (lf 202317522141232) (lf 6125057704176870785044) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 81605370723245044590002182) (lf 981890277923356679) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 119852807913512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 134705745002532) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 10000416900) (lf 85769960259608) (lf 10000416900) (lf 10000416900)) (node (lf 34638307581975) (lf 918834384642424884) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 828747002958528520) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391789) (lf 127555698196516) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 85765396955164) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 8486484158687564480566) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 1044949475913236548) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122313) (lf 100059182333963) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 819749693805658152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477220814650114056) (lf 126451891093588) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1859763) (lf 882806691967041556) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 125353386082376) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 139646433427496) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 134705745215550) (lf 5436465225) (lf 5436465225)) (node (lf 3178765) (lf 7305649328194964455450) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527668744) (lf 864785690750451736) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135802505322647) (lf 119852807815220) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070927) (lf 828752500516749320) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 127555698212902) (lf 3309887) (lf 3309887))) (node (node (lf 10625473221738958618640) (lf 8412490002516081475612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115691323553) (lf 8486421113790339317824) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 6272586616372495335436) (lf 131407143526567) (lf 131407143526567)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 100064618266635) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 819740901202378780) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 112157300195400) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 7305766414088694906892) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155211) (lf 94566053412875) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 864791188308672552) (lf 11611234467) (lf 11611234467)) (node (lf 5436448837) (lf 139646433427562) (lf 5436448837) (lf 5436448837)) (node (lf 3080313) (lf 1071984264596013076) (lf 3080313) (lf 3080313))) (node (node (lf 14027202705) (lf 8053751819) (lf 14027202705) (lf 14027202705)) (node (lf 4362477609) (lf 8412580083304722071596) (lf 4362477609) (lf 4362477609)) (node (lf 5704818709) (lf 5534689829625983565832) (lf 5704818709) (lf 5704818709)) (node (lf 3162395) (lf 7674638256163890004000) (lf 3162395) (lf 3162395))) (node (node (lf 2214830101) (lf 1026920777309929496) (lf 2214830101) (lf 2214830101)) (node (lf 12013887643) (lf 1035953265466703924) (lf 12013887643) (lf 12013887643)) (node (lf 17248690337) (lf 909828288926007304) (lf 17248690337) (lf 17248690337)) (node (lf 3195211) (lf 7305766433879904206896) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 105557411430411) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 1144000075715379228) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 139646433427528) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291535) (lf 7674539170375017906196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 100060390408203) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 112155286896680) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 1103490770289606676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153061708850118878) (lf 6125057705276382412822) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12013756563) (lf 8053932043) (lf 12013756563) (lf 12013756563)) (node (lf 1499315) (lf 94566053740588) (lf 1499315) (lf 1499315)) (node (lf 1108007568218308758) (lf 5903633718300100444168) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 125351037141016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956079) (lf 1144014369366540342) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474425541) (lf 1044949471886704648) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 127556637884486) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 981870488727535644) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027628456416746422278) (lf 9371981929517390020684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 7674584206371291693076) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 1026926274868150279) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 139646433132584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 1103490771497566246) (lf 14027448519) (lf 14027448519)) (node (lf 3326211) (lf 7305766419586253045782) (lf 3326211) (lf 3326211))) (node (node (lf 30238650343447) (lf 100059182333976) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 1035927976698888244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745557) (lf 6051252706886319079432) (lf 745557) (lf 745557)) (node (lf 3211569) (lf 1044943976207532068) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 918820090991149084) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833775) (lf 1026920777712959542) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400242012121219142) (lf 1044916486805815308) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441003) (lf 8781587036667273412678) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40134926082057) (lf 112155286634507) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 94563637493800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 139646433427540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 127555698065428) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 139646433034247) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 918828887084269612) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 1103496271203270726) (lf 14027448525) (lf 14027448525)) (node (lf 3293453) (lf 891813891624452122) (lf 3293453) (lf 3293453))) (node (node (lf 10404368998033136959498) (lf 94565113888792) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925142) (lf 139646433034292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587343) (lf 828753600028393480) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 7674728331454972461094) (lf 3440961) (lf 3440961))) (node (node (lf 106113677910173) (lf 864776894657495068) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557105825) (lf 981890277923520576) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p33163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443653680ac8e2b0bf4199470780ce035c03387070ff21c548868160a287026c36b479181ae1c1c3fc8791223545063c686eaa27f019c04e86dd223944f6390878ea277064410651398926140a887c417221d423e84780d6a0c70bac8315137823e44ca89ac78f0f3f202c3cf513381460bdc07a448d814a1232898c06701ae1c0c40486eb010a001c12b512f81ae1c0c38388090ff21bac3c880830012117a248c0a5092144b603982f901e944ae23984fca24f073c04c9126a2530384079832ea0e30d5c8385127825644961ab86d6a24700ec056512181c20cca88ec4c900ce105c88e511f80ce44762388460a22b445406b511b80ce11c423251198612192a88bc3030c95445638386ef01091c3638680d6a2270a94197416380ce05cc0b1511181ba03bc197510f8c2a120a886c35304ed442e37787aea09b05cc82650fd8e06035a12bc25704d5436687e80d68fe720343f986648e8343643a0510980ce0a0c01f80808ec31bbc3b0510782e6040414282e520e144160e180dd01de1ac41e3910387ca0cca838c06721421f2c3a082690022001c83850a180ce1bcc38c90a0a11f423c136510180ce05cc0b250ff8d620f1a87ec7090eeb1f8c3ba507781ae41dc0fd50fb81ba03bc19950f9854a0caa83dc01701ae41ec36950f78f961d4a3c4c7f90f1143d610f82daa1e704c486447978ef61e5a878c3f3066529b653680d6a1df016415f90ed843e0932382c70501ad41f606b907d02f5404606b84fd20221c0a875d0c103e943a61b3840aa10b087484250cb80ba432a873c6ef0df51fae03987ea852b026c14a50e5a08e438e144874710051d9e4068766a1c30c5c1f7504d80ce04040e381f502c24254397434fa09a0d3a86fc11b066543763d9877b0e01436e3a990d98f961bfa86bc11105920caa86ac2f90665434e3ff877e932743444c98b8f02922832868d0d1028e052c52a50d1938605344aa50cf85f209da3ddc76b0e8f1fb43a346e78dce1eea3f5c2f90fd51f0640687c0a1730c7c1f447ff90021ffa385c70b01ad417685c834a8f6f20343db502982de0d2a3a5c74b20520c92827c10f20b9203e408880f209d433627180f48e73043439c50cb843a0932864c07103ce0da40b6463f80d61c2439f80d70c7e09ba863c8090e954316029808ea18708542ed826e8e7b1fe439e50c18e5e1bbe3fc86eea16b01ac14290b4a17f0d4c36b50bd80d2058a85dc17303e91b5e03486d6a173413434d50b780a2405a85ac03d01011d9e3b383488df3202c37c50b38c52323a852c09b00d60854852829721631cec857c80b0e99423e847873ca15b0824206508b80d64292536c70310121bda39cc09f009e0302370c62b14d91b763cb80d70dc21c32368c7390e821b4436e86eb0f2a422a855c70701ad422e8458084a1531fe43c850a78e821f2c3ca50a5842a09aa851c41708cd4286040800502c1427e029808ca13b02a419286f92137202c3af5099814a425e26e80f4a123424406b508da11a035a84ac7f90e29424e3158970a1231c54847c7f90e0d4236384901f02c11b5e06b87070dae1c540b347638dba1d8a845c00908c1417604f81b120b91c464048710a0eb01a483a508980d200fc0808173210f020482fc0d720be1baa842c30500e60d9c13b47258fc61c92836d06d0e71420e0e68160a103202439c472190161c823c6c8090f1941fe06b87070dae1e4422f507d8e4241ee40587048f471c943f187a2a0f31cac0fb5077a0be1caa83ac12b20e7035c38386d70e2a058a38bc7170fc61cfa838c161010241be388906d90121baa835c72d0e1f202c38750698dba1d02833c8130fbb20343ee506582220cba12bc74101ae1b74385424f849e007c12b5063842a09a2830c32501ae1d7482fc8090e05417602b80c0a0b701cc18287eb843a09da372c6e50fd541662b585a0a0af008401a824ca0ab015480250538abe2d127f9c6811fe5414611382290cf540ee1d9903a8dcf1b9c40246e98dd2203a827c6810d6d41363fe904b901a1d9a371c7ff0dc61dfc1f446e98dd21fec34e504986160fa2823c6810d3941161118036a0871a2435b476f90221dba3b2c80f10221d92820c33906951fd63fa86648e3b1b9c38e47bf90221efa81fc3a3074a0d14151476990021da281ec0b5040e06f281dc205016a06f20f9c32303e60fba81cc2ff05451e1e283850d0886005c3c388090d9d40de00e8033089d40d6110821f074d40ce1d183a70146087c18082a2a06301bc08b8088811f01bc047502f826a0542806c425201940b605284e5084a1242815c13102a140a6404875ca04f0eb41d3477190121dc2812c3b10d59408e03a869308d5022e08a808aa0431e4c80fc7e30e2d407623585e50bde19ea80dc0e701da00da111c221044619ea80cc4ef01e9405e08a808c8f8720243e1408d80de023280ac11b08020cca809c4fd0f1a404640487aaa01f0bf4326500d814a1394244459f8b3e1ab22c9c5930d59402e36686aca007029420f9002a013137c803c075083a11aa802c06f02320232801c4a909ba1222800c3b50d593ffe1d986ac9ffb1a6c2dc8ffb8ffa1f4e40687d29ff319ac7fbc6230d593fd634086070c4e3fce34d86b51fe31fec7f7c811101d3fb60a0818e9fd71a1434e4fe9863619627f3c22505fe09fa7f2c31b0561) (ReplayFast.packedGroup 6 0x489604f810f01e9488e00e824ca443016c061521f8df21e3a709c10501f2040c709521d88c24504042514583be04748a2521b80d21fe48108166a4331c4437b5217833a02a290ac2e707ce0f12909c67d04a5484617383e7241f1c2c906c7770789482e07e849b008e428a904c04108de1184903d1410105013e02780c2a40b138c324520382721f2a900c5830a2215528ffc623098547f607080df0c9546a605491a903ed47ee08b91f980aa02328fbc1d306ae05828fac5110aea15528f9c0ff008e128405651f1865e03cc28151ef8b3a1ab28f6c11f065d47ae05f81bc9fb73f6c26684d71fb13f6e7f184cb1fb517ee2fa85fb0cf547a60d8805702b5109e21484270cf5479e3cb845ea0fb026c176907ca3cb0bec1f991dca3c7108c22751e1880a0ffc35651df89be11aa8c1c2cf230541b6108910920da09a28eec11f066546ee08d91baa3b71bac8ecc4cd0f39475e03881e701e947562e48610a3a70fec35651d18d1e1b242be86c2a39f00ec23984a10106473687380aaa397076c200820ca393045c88750798e2241e28dac3e3075e46d28e3c2fd065d47161fb91c385f6437a8e0c2ef215546fe2a0817ea37b1b2c36051bb87ee0cca8dcc2cf0d5946de0e7817aa36b0cfc1d351b387e60bec19951b1879e03d28d7c2fb03d6451a80cc1eb203146b6208845ea2cf079c0389166a35707dc05591a98df21cb28d3c4ef234d0dde1bb83710cf540661849018a18343040fb51a78d7a463a86dc2ab21b5469625080aaa347114c30f84c0a3430d24825877d07d143f608790fca33f0b4c16886aca33b175c307519b8d7a19328b9d1730dd5466620e844ea32f00d422851958f3a1c343758797010a464e004845ea3231e7483c518f8612193281ad03504994636013824c8e9b040c171809b055200ec3a6518b8dde02128c4c4ed200d461e2088460a30b0fd41c35183897203128c0c68f0d7d45fe0f3917d826205b28bdc1cd025642f216cc4ed01e90b5616c86ab05a945e639e87aea2ef1eac27e51758d7a0c241f151738e22058a8b8c113096e03128b7c41d08a5455e87b8296a1b7011410980a921b60a5a3a5c09b054e084c3a551498df644fe84a90bc8847108c210867aa277016416984bb018944ae0e8879ca24f02048379082a2471b24347857d0d7d447e38890bca21f0144046509d81fa0114156909ca21b1cfc80f8166a20f05cc84150fda276140a1c1c69706f90dee1bd86730705430e8538460a14b04ac0b347518ea21dd41e2470780e61c1a381c10b0e051d2e171874aa13b025c84e50a3812e443212bc06b04ad423e035908e8c7f0bcc31f47878a161e1a80ec07520394226268913e8da301b43684811838e4222406c1052255202e04e910e90130bc4893480180da430a3fcc4d321451fde0e391568feb01d48a44163838e058a3f8c1c7220d1fb6265911e8fc7025c89147e185d642923edc05d0499021603380848103019c040408380ce020a043c067010d05ee04c817a84d301ac13440ad812e02b2058c09701610a5e04d829682fb02640be417f813205fa231c06d08c5118603684608153025c0544481813a120222fc06d08bd119e036846688cb01b4232426f80d609ba135c06b04d509b6035826c82cf01a40b3416580d205920b0c06902c111fe04e847e8157025c05540af812e02ba14dc09b0535120e04e84828533026c14c408980e202223eac8010fe91d1640087448f9f20043ea47a9901a1ea23abc80d0ead1ca640687288dab1fe436a47378ff21cda3cec80921f91b3e40486ce8f0b20243ce47838f0a1e0a3b6c7850ed91d263c287488f371f3c3cd47d98fda1f823ebc7ed0fb11e663f687988f9b1fb43eb46df90221b7a3e4c8110fb51dee3bd87cc8f671dec3d9478b8ef61e2a287c7e30a1d1ed63f187c88e631f8c39846d390161b4a39ac80b0e6919963fb86648dbf1fc4332450f8f6a143a00bc6df002d1b6e36d80168db31b6400b46d58daa005a369c6d3002d1b3e3678016a1d7040403390eaa0c701ac8315083825601a48415163838a458a867c073219d40e605190388913029424440c5813e03122e7c67d0b9d09de039827689170294245448f814a123a13fc07304fd09ee039827a84f301cc13c427d80e609f2151c0a3054511ae03a846a82db01c40b6409180de0242061c09f0185030604f80c0818f027c06345cd8cfa17322eac67d0ba9174633e85d08ba719f42e94fed81423fb20c7c0a1031d45b608c909ea2d7015480b4fe780e63f9a8b4c6c90d59459e18490cc8e971d2c14b51658c3e1ab2045c071009e022a875d0eb0101458e04c8127032605ea8b0c4b70a051d6e3b587ed0eb542d608190b4a27712e42cf47cb80e2076c0b6475f8c460b5a3a9c2e7020e0f9c192474d852e1d343a9880b0f961d7c37f832501520f9489d509ba1361d327fbc6cd07623fda8afc62309794536027810d011943662e484508e07453438188090e560c6c0fd43c9a1b20f228aec5110ab51dde3e587768f4f1dec3d3515b80a640c2044c05101111c7e404871ea2b3025c07e82ad008a02a28abc12502de05828aac2dd02220cca8a9c0a103ca451a8a8c23d1ff91c2610e825281af035c38487e30f9215ba8a7c3030c9d453608584cd01ad452e38480d6a293047c26f80f4a28f047c8a2c4e101e9)) (q (ReplayFast.packedGroup 6 0x54003921ca71701c40378d52a71301bc6b9536b875e4daa9c3c4731dc54e160378d9aa0f701d483d847108e63a1283dc07500de34c42368d2e9c9701c40378e4a82bb057c0ae907a9f6311c42398fb0a7071bac3c6845ea43f487c0555381805200642e28452a6ff442437582670f39468619c91a0a6fb0c7c1f75209882248227b3c07500e601bc6c18f41050e3d927a1c07300de36147a182871ecd2206972834890eb21d40a588809c9738bc7258d2b00e201bc9bdc16f1a8d392e0388e2f00de3592717ce4b02e605d47174e4b9c9605c4758510da21a09ba9bcc0250032055a9bbc1711db14dd60b881731ca54dce038806f1aa235c40b78d36a6e318c4359536f87ca4d8a40cc3e90f0620626cbc2811b2d4db600c80270c3e188c12a5261876a49829b5c18903754da6825834aa6cf0494839536582e605d471a536381d6036c199483390b620ca9b0c33f07094d7e039806f1afe3d8c1438f3ea6bb0a141418f46a6b7095c9acc01508cd4d5e142882ca6ab01d403985ab0c094d4e03a806f1b3a0a0c7a953518032009c129534f8de21e4c238845f0012020a90ac1c924294d368378164a6970b9412b53498da209aa9a3c6750cf208ba9a2c33f26870eb41d1534184224cfe179826aa31713f48c587aea67b015404744438992125423f84430f121e8299dd01b08d54ce6276846aa66f17cc95d533585fe0af419753338962122620f8488a663049c0cc817ca65f1a44360532d85d203f4855532ba0a209da0bfc54b02fd42960e690a4a65301a40ea870aa64f144c216867aa64b0bac137532383a6059a990c48524014c7e8c0869ea63b13a498dc42d091522b649185a08c7b0eac31e486990d222b44a8814b14a122b60a3814d137d21a64c78a0902922e2a419c825108a0534419485b915a216c0a58868915b05240a388aca63301cc13c802d01e94c5e1d586aca04b1a3435f47bd8d061a623dcc6970cf5197e36690248b7701440474457887a115c290865f0cc616ec972834a88af1ee43de87cd0eda115a98ac66106994c4e21e93118b4a16da96dc69107a64b6a987c5110aaa496c29f476b887616da1a7c76b0f9a16e432d8661069e1a6a3b5c76b10060d34986c65d0d354c2e30b90670d654c2631592598b4a496430b53078c52169c30b5305876a188c05f82daa60735fc7b6846f1edd4c067b08f710c2a3de297fc7cf0fd1468e8d184bea5fb0edc36052fb847616f297cc4f90ca54bde05280a10ab14bd60168276a5e71b2c8b252f19c9638ec0ca8dd0a5df052c82e52ed876e4742975c3b125d319f4973c6210d594b963e6876aa5c70ce40a3834aa5c3027c05081be90d70ecc04f80a110d522c605280a10af21562435c209037911f623e861690bb027c015801b0142211e0ab81be906b21744358835029a211a435c149028e22c242ec82910ba052c43552df803600b412652dd8076020296dc6cb0d854b662f1867aa5af1b9432952d585b6039406c8332a5a716ac33d52d18b4a16e2967c2cb065d457605280a122b94b3607280d9065d4b2e17f822504f14b268378160a58f0be495d52c580b60312961cad9159610ec56052c1845608b433d52bf8cf608b41d352bd81360b8c38552bb843a09e295cd255076a030a241c4d1082e119c89a84828d9f01ac10886cea56f135420b85db08cd4ad62ed8464a56748fc24852b1813a134c3ce52af85e2075c85552ad81fa041c68852ab8506084412252a98d0e1ad2953c11b254b077407a44af895e1ab2951c11b2543077c07a529f85ee0cba94ec4df0a05203e40787faa53716f494ccffb0d3524362d285ba91ef4a0407a80a1074d23a647b88e9087a243247bc43f087223da94bc499092a375294ac65525271b944015207a40e117a948c11d021e376a947c3f5070f0d4c1c3528d80761264055528b8a9611fa944c05d02ad4a1e37b80a8a50b0734095817aa50704142649072a503028c18080f4a4ff04940958dc4a4fb1b4c376507380d241ca93dc2a9042a0a5293cc06124ef1724129527580c200da939c6c90d7d49c62d886950cf549be07080df24db1af4325509b85c60c9484d8294a4d7007c046525b89ca496a848c1c721220592934c61924cf0edc14883a0a4cb0e6c8da5263859e0cd608880c4865b0cd406f832c8c7b0f2c19f83a08adb15b431e86b2a4c302fc0e0525f8b4616e20aac15b003a055292ec62b0d6924ee18083e29183230449d525b884a11aa92cc5b70f9e1f7a22bc34d0cc216ea226c44d0042115a92bc6e50cb1495608980c4a4a7016c2589251883e113a927c0970136245a926c0bf127b06240df49378d2e0dfa1aec339077a0d72460c8c1127a1a0434e87fd0fba230449e809d013624da925c5750aad24de49b861b8c56186a924c2090811491e2d78036a48b19f48b252438b5e16b401b48c18d922302920c189247f14442ab523d813a026c30d523b875a1ab28c0d0d307d5248e103820101e923062be88c0922f0c6c15948c1a302230433885551246157c48b48c1926e027404d86c30d7e189c30d87df0ffe0f644608feb127548e61848648a46f06242ab5181a30213a432483090d1e1b0a91ac3b707d548ce1d786aca463087c151522f813a026c915522d8ffe1f7a915c5a50c3948a60358795215241a4855800d04d5489e04e84d50f39) (ReplayFast.packedGroup 6 0x55c03c412d80e201bc0e581d51a7d01e624984190e06135c6908fa500e60194696812d03aa01e49c78e9b1cda3cbc25484b70b36166474b8ddf1caa1ab404e80f902e632f49d18e43072a3a0a03cc4190e06348469684d700de01e469a8d29096e166c6858d2301f608649a88d2480f3348420c87031a5a04b40ea84d71f4a01cc72e82650ff212dc2588e691cea3a4c04e841700f11fe603980651bb6372c6e784a90b3637646e3809d02e64eb2132cfa509ae124c09681d51cba0994254859b01f200ec04b81d509ae01cc03286110c1e17242eb87f91a3e01fc0b98e4708ba391268fc07300ca4eb472b828710591fe603980651cc639247398e5902e61fe48a0910884cb34dc73a412d8926135c7d280eb00e238d479784b70b3616646e18e270d5a072c09683fb1c5904b6038806f1a3e03e401d8e3900e638ac0328019004e0a14172845d214634cc714407985ca0a140818065275a42ac03c90a9025a119c00882650dad39760978e3ba6c634ee20191d29a6f03e401d80731cd2019400c8027050a0b9422e90a31cbe34ce15285c904a134b620c870309ae348403784711a7234dc0378d290b92349427d82189a53025c04e8d0b096234ca10cc06f00e6349c108821900e2347c0ea806521561c3439e877b0ae634ec12b826f05020d5c69493c51a5934ee35780ed01d601bc2eb86310c9a34ea69bc70308e201bc3088d388e07348420c80751c764de4746807500de34c474893c700e238cc0ea84cd020a01cc73380650e064ccc855873d0c22172472e8283042220441348e4f06a60d5c1c583f51d011c0e03a8e912792393c69b807500e238cc0378d3102e64f1c0ea810500e6399c03284930e06375c2588e8b25621bac9a891091cb91c0e03a80711c6601bc6988173278e0754266810500ca025c01d914b21461cc438181fb26de39c29e4c54100ea01bc69893c700e238cc0ea84cd020a019406b80db00ea006404b809d0132375c7458e3d035212c406153c780e601d473382e505e239c474093c587e64d8a999c0ed00ea025c04e8dd726663a2a373c6e70d3d4f0e03a80710cea19bc29f53c18c620ef49544e3b88324de403a8fa51e5e1664356859b005200647278e3b089d39f607480251cf70ebc0c74e3b80de01d469880711c6607540398e6700ca124c25484b71d16375c04e84d3197a38f403780751a6204040388e3300e6399c07580db00ca0eac1d6839506623a047388357242132f60b98101197934869bc8e7d0052006422784a9083239ec2cd8e4b23ea3484424854b1c7539f69e093791cf94f069e0801900de009423881571a554f0603a93791cf132f60958cbca75b040c14282e527031e7483986eb000a020267fccff08e633e29bac21504ad4d86175908a9e5f03b406d8f2ea0db0a0c8364f419faa040c03a80731e82382401f82ad0fc6439c0404fd586160a147b3480f901e411a7e6c025003206cc0a8445d85ca084415690a3015a117437d873d04d50fee1fd91dc9f970a049a54fa58052006433e84529e5f12d42814dad899601bc0328f2f1b16026c175879d0dee184407680db00de00a400c861f0c42171c062848b1af2345c6d682ab093202b2797c0eb004e0a8c3108610922b03ac06d832e9207062419f83a291d323a4481843b122910669bc84189d3b00a400c84530c3e113a74ccf2508e23c8a74acf2d08e23cba747cfd50b363cc2744cfcb23ca3e92735c5031cc3187c3084e538d2e4d82728c65d069539063fe904b208138fe1ab8fcc8833106403780751a6201c47198e8f0b22393c0b988450aea38de2af88489a6f41ec20dc0290032113a20cc41908e2106c74d858d1d39106e20c846f08e2106a690c0ed01d2036c012818f075e45840e04cbd832a4eb220dccbd00e601c403280290032106c74c8e6b1c6e3a242cd8599089e4d449c08e5326ea12a473081012212206c8fa8e95007e0844376939d082e390409586d2883732f403980710aea163471a8e691d0e4d449c085910b1e397c9ce8e511c7e04049b2812b22e6442220cc06f1a6e01bc0398d2700e2347c6508d2b0afa15d42c8858d0b1e348c69a81c7021241ec9c784cb04324e049ce86ad1a42026409588090dae34b41a9939a843301bc0398d2701d6036c17882e51a5a43c469442178432085c36f4359a15642a423380130836106436b8359277f1a6436f87faa77b1e4c854901f2156002c85e4d978b56173a6c3cd971b0d4eee34f84790f371e6c40245dd8c9a37022ecc6110c1e16ac2e9412f81d6036c3088621065d04b617280650e0a1c2c9a586d320d217742ec812d025e09a436f815d0ff61a6442953b985e241c29dbd04b06a132f601480190cfa114c65e53b59daa05cc79053b39f764ec62378fb4a6bf4d749af53518b924d429d7c5c9059209429d6c097007602ac37d86f70dde42543ce808104be058277ad3ad1dea066470153ad833a064c6fd53ab8e2205829d4c07500e23adc0b88e4ea74f20743ce53a58d021aca166c2cd06554e8e1ab82f121214e8631180bf09891b7636e8466a73f105c23f5075839a41d29cec0e9004a48cc0c7539b81d603a41f883e2a7331d9c3fe4d55a73234440cc8d54a73306740c98d0ea72f08fc2de539580de025c04e88211a2a12c46cf53939f6236729c8c06f1b494e3e0378d38a71b))) (q (q (ReplayFast.packedGroup 6 0x6be06d8019035e33e223ac475038e01c403a81cb0b1a3bb265ad095024a1fdc12e86d4995f3f5403a8f6705063d2a23ac2cd00f205d4080803d028a036c00c8d190e5e1bbc0408475195e32d495c882501d6036c03a8019004e4984197824d1a5132d6377817500ea01cc0388cb51d96049489f4cb582ea04048848d3300ea0064013921319a511d6166807902ea051423a81c1196a209223ac2cd00f205d4080803d0e5e1bbc39686f901da036c68b8475227202aa694cfd51ece44247a54d1f8032463268dc0eb01b634ec19544758d521aac03a80eb00e6385c70490b508ea384268bc17501d6036c03a8073033a382485a83ab075a345a68cc2cd00f205d408080eb01b601d40fb81fb033a0f946578ef5196a0eb41ca8e1f07ce345e1958e10996b01d403c8caf033a32d4712858d1a3d32d603a8cb5199316643564caf8326064407480db004a006406184ad1a2e32bc8fa818e995f01d46648d32859b01d4037807901d6036c0388caf1b3a352c0928d4f1ad605bc0e390bd212a1cbc6ac8db71a3603ec0838d191b2634cc6948d3b0599346e037807500e2352c0e3816f195e07dc68d819d1a6634626acc06f00ea01c46a581c7024a05bc85e90950e5e1c6c3bd8caf01d2036c0128019021207dc68d8191033a064c68c8d59018603040c786230a821ab42c78db9099a15ba6b4c19d1ad1360e04d82150da535a607d80aa9a9f01d403780711a9604946a782090721353e039807500de360c0388d4b01d2036c2c8820d1b7210041fa859b03aa364c6d48db705ca042c1ab84cd0dae394c40f4d319d3a34be3568d2387fa0ebc1064d1b80de01d40388d4b038e04940398d831a3607dc397872d212a1c848fb8da9072a458c6ac4d1b80ea01bc0ce8d191a2f036c00c819119f30eb40604cbf833a46aa3cdc019004e467c12644778d321e6c23b4ca180ea01bc6b48d6f08da35aa2eec07500de36ec6d9846d1b7d10662368d848583346c2368d16843336442368d9480f3086403c841901d601d4038806f00ca009c1608cbf1a9e17746d58d6b1a9634c42cd81d51b6e47a42668d19008e03fc25090151b260b9485182a505520a8c6c645dd994201c403785dd1a5e35246b481d50b3633e46d791e91b66345c07f8dad008a35e42e386108bbb01bc2ee859b26f2348a692c56b1a3d1776208846d09ae03b4075806f00ca34946938d6f03aa47a468d90151b2a355c3cb877b08ce15cc2eb85db0d5e17726abc09705ca03f43864d4f997e086403c807500de36746cd8d651a5b11b42cd8da0997f0b0410c8079083201d403781cb197e32b46958d9d1b36135c23684111b4234d46a78d151a6606dc6964d4f8e0203b406d806f00ca025c07d80470e1a0bc417585031b32362424980ab032a34de1ce8d569a6b01bc03a8d9d09ae03b407587970ef6119c2b985d70bb61abc3268da69a6716643568d2981da036c25c8502997f10642b581ed043232fc03793791a3e34e2693c07100de35242368d4e997f01e410c8ca1197e1ab42cc93791a4b01bc83d8d34994301bc012801902ae328268fc6a31a3e16821f8c07100de328c6a4846d1a9e354c2cc83f0997f32fc35486ab0032009c126865f072132fe35585d900de4de469c44759a764772160c21900e601bc9bc8d26843301d4039821905824de473343f19a3e1ab2160c4750082086420c8075058234942cd85991a52072c1f88e7919e21ab465f8d2d804a00640ac4cbf80e201d476b81010032009c0c883b50fb609349a943f182021664075807500e24de465f8e330d5a0eb41f891dd1ce20a143ed81911a590fc665f8d3b07e239c46908e809a5b01d406d80190182375c0388e3302e64f1c08080eb23ba39c414287db20e2065474083951c7934a603a93791c9d349623a8473043201d49bc8e8c9a430d5c3f84cf99f9a47ba3edc17321820202284c6930a7d0b0623a8473043201d40138cf90a12085410882c11a3e3e443ed8f5c858303ac03a80271f263d7c16082a299f301d47468d1f1d21142623a8473043201d403885091dde3f742cd8f3902e603ac06d8075105a0a141418fab259e3d7a284c47508e6086420c856b01da01d40388029025e347c7758fa719f2075408182850a12207430885d72696187c269848b1fb5347e07680db1cd533e635190588e9b0ab4056450981da03ac07480db00ea00a400c80270c12187c31085030916192415180c51fb23f7c7c8874d1c4511d610c8079083201d40388e8519f23b8c0ea84751fa204142668fd30a123cb47e6859d0d5a348403a80731efa04bc7d0828505ca347c8ce826a9a4301d40398f7d004e08541088f8f1eb61f6e16087da9a3f01d40398f7d05ca019439e906921564af404b8f8f1c420b14827474d8c2a1d32284c0751fa213340388ee302e6142223ac079043201d40388ee30b363cb40b984f308ea1e64429870390061a7a10cc47108de01e4381821908de01e4038859b26f238c40b98e4c8e074de47434219883201e4237847104321c0c26b850983aa214c422869f0ffa1edc29085090a0e32f685e87f98ade1dec38d470380e601c4012801919863b947188ec90b36166475a8101039605440c881f70e5e0ebc37786ad22124db476042658b363c8210cc47108de01e49bc80ed01b6140c74340798052006422780250032) (ReplayFast.packedGroup 6 0x1e20fec6eb0e2201ec238846f00f201c47da8ed5024a166c0b18f2080f701d416681fd00f60cc47d884f4866301d403d83311f7d13d62cd8fba866301e4038807500f63b5c166817100e63dbc0fe8019004e166c7dd810506621bac88492771ea50cc603d82cd00f201c403a8ed702e204940fe859b1f7604142c88fbd03aa133427a859d19e2036c00c871f0dfe3e5c1fb83310d5a0e541d783ad1dfe030494281991c2d1bfe03a80731ede019414282e5274d13d603880751dae01cc7b7806506f63eb41788357103e423223acfa501da036c00c90fd096e4ae203dc4751f4a01e416681fd086600f403a80710b361bfc9a88caf09ea05c403d8eeb1da23b0c4108edf122a37b441e88310352049c753491580e201d403981711d9600f40328097055a21440a3859125563bb439b84cd255d214610882e5213a1f6c1f286fb0e7a0e1e1c38268906301c403a80731d960b947d2859b1dd6019441e81a910623a9c3928099039e13dc8a5483d81d2036c00c820d0182030c25d865e906301c403a8191035246dc753482180e201d40398ecb26a23b0c10882e51f4a03a406d802900320fd48c2820d06a60644134873b0df21f6c6f682d10b8a12ec22847db855a02a227ac2cd00f207f4219807508ea166c37f9351195e00f403887db020a0204375871109ea4d5c768812523ee3e7c8c2859106a63ea40ea816089eb01d42cd86ff26a210cc01e807300e23b2c7b2812500e201d40398ecb020a206c0328caf01021bac38888211ef60b9c0e9879d09ea13244218f4109623e0a410c07100ea01cc765918506a616440b081d51f0d1f6e16681fd00ea166c21980731f0a4d5c7d346ff88661bfc0b8881b0b2205c403a807300ca3e247ee8fab1fc20b9408290b503aa476a37fc07500e23bba23ac1fd059a01d423a859b086911d6166807500f207f42cd847502e233fc219803d01d2036c2ce86ff0d5a0ff410682d119f206ac70984c50716210c1a991271e0e128c6fd46ff859a01e40fe859b08ea05c442984330032009c3ed83f5108a474442a882d208e32bc3fe85c70fa61bfc12847db83fa0b3403c859b08ea05c442981ed107a211434f87fd100e1f4c3c186ff10621c3e18d83ee8dff1884425931310a111d603a8071270e3baa21acfd308e63f72198c0eb01b600a400c83310c461884228443388024d8a168c0e901b608342ce81b50d5907f6166807900ea07f479182d11e3a10cc48a82cf00ea332c71d443380ea01c475b812500e63c4c0a293a9007a019401480191c06025c07c843508ea1bec05480ab054a124c68f8f0b2212084437686d30866113c796447580ea380c07c80711d6e04940398f13028a4ea43779095221247dc7858f2b1e724d448f28f2d08e63cda21ac0751c0603e40388eb7024a01cc7898145275200f407580db1dea11d479581d305e20d5c8fb90710e320a0c3bb8f0b078a0f9419582a5057210d478b447581d6036c03a83f3073a3c5c87c843580e601d4789821505d603e404b80650052006414a874f21ee1bbc36a86ff22121f8c785849308663ce486c8f2c85a301e403a807103fa3adc09280731e26051416693a9216a0b9437590c70e2247dc79582d1086a380c77a839d24f63c5a21ac079059a07f403a82d1032205149d480731e2642d437586ed0e6a42041728285007a036c00c80c11e7201cc03a8f13086a3c2c15f8f17233a422a21ac2a50422091c13585b50bae1822168c07500e23adc0928145275201cc78990b50dd61c448fb8f2b0dda1cd438786f9020600f4032814f05a23cdc23a8f2d087210d40558d831c063c5c8778f0b0d9e027441084ad1e6911d603a80290032113c24984b70156380a168c07300ea3c4c142810301b600a400c84f308e63a5479c9351089e114c78584930b6a084405582471c060a9415380c11e2e0e741d781ba83fb01e4166803d00ea01cc038810102ea11d468c82d10fb6071c7658eeb1da211cc85a82851dc63bbc37686f10e6a1cc40fe807100ea01cc765802900324d442298ec30b6a084418d82468fb70b3403c817500ea01cc03887db1f0a3bac7d38cc5824a34a23edc2cd00f205d4080803d00ea01cc23981f70e5e1bbc0408caf0fb642d47be93511f111f6e03a8fa126a23eaa168cd1905a20b340808079007a01d40a280eb01b601cc0388d4f1ab233146788f6f1dae3ec40e387db03824d4c89d900b21ad33161668d1900f205d40808065198a071c66f83f303ee1cbc84a83870fed337e03c82cd1a3235642398cdf198a04949b78d6a99bf01d40398cdf1cba3e22662c07500e2331472e8eee9ad705d401e8075038e4134875835705063f247e793511eb1356668c8475059a01e403a807300e23eec7c28eeb024a4d8c1f283f31c7e41326a7cd19059a01e40ba88249a9704948b94d1983223462694d1732169346641980789a2f42d4172905e85a311d4166807900ea036c039807100321aac35286a90b42345c69481910326352c2398d191dea3bec78180c3018212c416182d11e0a3bfc71d8efd1dee02742648ea7195e0bac4084d4b80ea388c0d78f069a530b3403c817508ea1a942d08825020200f403a80711a3233e404086f10e6207dc0e381c51d4d33e61d983b501d6036c67c4d198aea39f268bc2cd00f205d40ce83af104933e61958d1f195d)) (q (ReplayFast.packedGroup 6 0x1bc23c8d851af61e6440190150d3e3654140888c88b707f47d2845b01d2036c2ce8d3088b707f43748017086201ec03c80290032332c429884f0d061a64401879908f2113c22d8845095247d471b4ccb9f4a04940a2806f02e235bc797825b025e34446b18cb5a55a01bc0398d6105ca025c0328cc90b1a4dcc0ea84d71aae1b5c3bd835306ae15cc6b386af273532be0378dbf0b3635ca374cfa51d3a1ba400b883d19921ab42ce8f3c907b01e41d788328dd301e40b781c7024a01ec014801910a6114c42290bd0e361dec41e86e909ae216e2af856e907b19fc3419355109d1ba603c816f10a62114014801908a6206c0e380170862049403d869d10061fec3cc8fef0dd2215435b86b309b20bd4839810108f11ba6038868f0afa4d549878e3688371ba4359425f808632fa00bc079002e05bc08481c7024a42f484a872f03ee0644419415d84223f2a00bc25f00f611c47d281fd00f201bc00b859d0836057468e883d09760824168415d9f4a05742e2861082bb03a406d8d2e802f00a400c844f08e201bc9c48017009232ba00bc06f08e234442588d6d082e02740398d611f4a4e2472e8d6305ca042c265812500ca18442e48d5f04220a0400b86d302ba1cec134425f80f601e412f81fc88bb34ec1c8425f81fe010c053847109e63e94092807300de01940148019089e3a742498cb519964d4466f8d611abe097c2c78e5d1ae2358c0ea828108b9097e0a285a10aea4e740dc885b04bd337e24980e901b601bc2ce8591095e0ff41068191035602ac1c586fb06a64254852816703aa3572665cfa508e200a40538cb50032113c07480db2712167469184ae996b13cc0148019089e3a7426040179d3a132c7d2812501da03ac03780651ada4e2404e841726a238ec6af8d630092084408582e5002e41cc3cb81d503a64adc2338d711ace35d42eb919a995f4d446af4cad8aa2063a335c66b0cce14fa12ec1c704b90e5e04c8097013601bc6568d0f072e344a656c099013a036c0378019035e4ae42568d5a922b1c643bb9214904b0a5487b92bc904337042368db4883301cc03784191b0104be07580db23ba04bc308832f0cfa197a40fc0eb00de32946b991dd025e34ea367c1c7024a1b3c84a872f03ee07ec0ce83e523ba383a3fbc1c7020203ac06d801904b61b3c84a901f0e5e1bc40fb81fb221206441f280c10666339c8cf8f488d9f0cc48fb8e8888eb025c04e8e0a88b711bc23882cd007a049403a80731d2a3c5479e84751c0a4d4422d8f0c88eb11d49a88f0c88eb01cc78a803d00ca084420d84bb096238ec79d8f1f013a105c93e90b488b70844141809701f24424375871121021b3c85e845b01a209aa202c2831e990b367d28cfa84cb0c2c03982851f163d0c9a88f7e84bf05140378d550372209212ec10720e507f603c814503fa392c037807b00e209746a384710b364dda12ec07903fa05c412e806f00f205140fe8e4b00f634b49c2425d80de07f403c8171195a051472580e901b60974106859d075e3a74356425d80de07f403c8171028a392c656859d1d3a4c5a0fec07b00f201c40378019004e07f46a3812504ba368423684cb2722366c13281d5080a363c12f8043009234549d78d7684bf1fdc249847500de07f403c80711a8e049412e8da100f6132c2368d9b04ca07542028d8f059a1c4c37c825f272201cc6bf8cad01d6036c0328e9d26a235dc10886d3082e367c25891e11a2a03fc87c80ac8fef01bc0fe825d1b4201ec236841b1b3511d60fe806f00f609746d0846d1b364e54249841a880b01bc0388d4700e635fc014801905ca042c839939507ff124c227426584be07f40378264859b097c0fe806f00f201c46a38125066209962c88da284bf07f4037825d1b4201ec265807900e2351c0928d651036071c084913f00de01c46a381c700e635fc032872f215607dc17882eb0326366469b8d8884bb01bc03881fd1a8e01cc6bf807b04ba366c208825f0e36166c6b281c70b1a34d46d1425f8b3601bc0fe807900e2351c0928d65038e42f212ec41b092601e403781fd04b6345402180711a8e04942cd8d65038e45246b4425b81da036c8b041fd83fa040408180f900f611c4237825b1f323e5470684751e31096e0fe810101f201ec23780ed01b6096c281825d096e099212ec59b1c01096e03a807b08e207f407c8e1b02023a6467980eb01b60ccc197840507fe46e20fec07b08e201d403981fd04b64ecc7b98fc72212208212dc07903fa01ec23780eb01b601cc12d8cef1eda442485a8f511f2a0cbc8ee82cb0cbd096e03c803d03fa020412d825d26a24d7a12ecf2f1f4a03ac06d91dd0cbe0cba12dc0290032096c7e184a9089d096e03d81fd00f201cc7bb90b51f3644247ab80711dba049401e808100ca0274268841704b61c4c2cd8f290fee071c65a825f2155096e0388edd00e63ddc07580db00ca1b4c6c1825d04b63e3484682b9038e074c1958f2907ee3eba0fec6eb0e2201ec238807900e207f4166881f1db204942c883311f8920c61fc931690434d447aa481f83fa166c166c2cd00f201c4375871100f611c47928ed90dff071c27ac12521790b367d28f2f0de21cc403c80710b32163435682cd1d623b6c0e581f7033a064c6f481af1d450b3603c86eb0e2204941668f270663075485e42cd9a96) (q (ReplayFast.packedGroup 6 0x202e268880a90030bbc4004737844e1cda1acc06106b10b3626482cc848b0be41224ca383ca32b2650c0431ad1290e17e901492730ef482148e983d645d2446c113257121d6089918290b7046c8e547e381f21f8a40dc6cb103506be2f381ae90ab12cc16288539092031400f8021054603cc24548518bb616f2427c1890ab1212e0c485570cf20e9a424c0df01c20a8c01a848a908b19cc1d048438616102a41ec89d0c4224c2419c2090b4120b610e827690430cfc1be481f847a16e23fbc68d0fed206e1e9932e8fef0f4436047db8476497a3d1c2f904f91e6e018801d04a51d4e8978003001e481a3a0c68f23791cde1b1827a8e6b087413d46e98f3a1b3e007845e8d6f48b434e466b8cee181232bc6590c974a4c34f4647820616f2322d06f0105182615387528bbb13a418186488b7b4e349a44599842a4c9228ec6c90d85117602e8158886b157c2b38565148510ce238843488370e9c15c903288332de4612814d1471101621f843d157d0ff62de83f1a5fe19521cbc21105e209a2027c10d009d0d6615c85c904a3087c12843558b6600da168c68108350b36209849508fd0b062f5933884cb089481c425b822a0242122c5ed04f9086609c90c883fb19140798646835f19bc334867520a20be413c412f8e6a1cea096c411099647cc37d80eba152117a03dc65f041901e608b809080cb176c99f4029833a1f6a00bc01703fa01ec03c80eb025a11bc03286ab00510196032803d0b1a16642cd807101da036c3568d331e5e3ad47738deb020205d40e59139197d01960388fa5198500a62c6859b00e200a403281c50392072c75483951dc101960388ebb03a2075c75083951d6500a6237803d0b1a166c038807300ca00a475a8ead1d7a3aec12d812f09ae378c757809701f20a1417287050f3a1be439a86eb01024d447558211055a1f6c0a38244805311bc2c6807300e201940808175043200a41328ee71d923ba46f584d7025e06bc7678ea505ca42d404c905e84cb01c4039806504b612a46fa8de51be637bc09784d7013a345c6f3402981b601c401480192572113c6f5421982ea0404354803d00e201cc0ce8cbf03ee46a4249872f054a1bbc0408d1b1a3e086414282871d7d08662378071005200642278ece825b03ac2c6859b00e201bc00b807b00f2328c69f8d51025a086466482c1072e099468642c189ae01c403780db0032096c95c81af1a92124c2568d3d0822353409381930a9611fc3d1817c84cb01c4037801701d601ec2cd858d1aa204b426b8d3f00f2010c07d819d1aa601bc03880731a8601940978d4505ca1c1437c87db015235041528d1e84331aac79783f0842f1bec39b824681d7005c10b807100de4e2c03d80eb04324d446a0421980e2005c037821703fa01ec0758fa5271601e472e8d4500e6350c14088751059085e03d801701d601c40fe8079028a00f42388ef1042e3ae49b2801700f601c42388ef101d63e940fe82191cba3b4a10cc01700e201ec238807326ae3b3210bc07100e63b347d2802900324d442ce8ec5050608442198ed302060b9410b85c508a2182424984bb0bae37c413587410e99085e081807100e63b3414180e901b61ab41fe820d05a206444288df081d701c4693846f08e23b9200bc07b00ea005c10b846f08e203ac10c8e950b223a3c0ea8264843307f403d821708de11c400b80eb1fae0b340398f7f00f205c46628e5d1f4503ae2cd8079042e05c440d807b08de005c09281fd01d601cc2cc858d0432071c08082651f0233143fb86ce84cb01e410b817100f6049426b83310e3621143bd885a843301cc0328f311e223ccc0ea84d7025e4eb478d4217802e01e409281fd00f60514037821702de0864279859b0b3216346b88ca5103e4f0c6b18caf1a4a0994308879b0ba50996037859b194a099210cc079002e085c0b7807500e232842c8866b00de01ec00b8079042e05bc6508591043236c42368dbc843301e403d81fd002e085c202816f19421674092821906aa1a5c41982090715086626b81d5083201bc356845d07fa086416882e505820e2c04b80fd217d0d5603d84d703aa01e410b816f002e328420c81fd01d601bc032901504320b9428e82c1012e03f46ab877b0ae61abc2ee807b002e10640ea8079024a135c10b816f0dae0d546508591278601bc03a807300ca208430385db06b224e22eec0ed01d6192a28ec5dd01b601bc00c80c50c420b1416988e90c1236bc6c58d790bae042c04d815c880b05bc65084050bb9116e0d480c2880b39842ce86ad098a0ff41684265996a344210bc853002e01e4092807b108a085c23684cb0abe01bc42485751b62075465e42178d3e200c3cc87fb00f2211440d812500f601cc037806508f2104402584390a3a10f4421884b0cfa187c13288550d02085c6c2883d1991085e7f782170db2407c19891f70d6d09964228439108610f4425861f0cfa1b2441e86ac802f01e4218801704ca05bc42993bb04ca040403c81fd02de071c09290bd212a1cbc0fd83e5072109960fe86e9002e10c403d807900ea01cc014801908b60994665885308a64d442d586930c0e20b434f862710061e6437284790cae0a141438f0884cb07f4374801700f2166c9a8884f02e210c4075882d202a09942028f42909f07f437493510b36005c21880eb00e6) (ReplayFast.packedGroup 6 0x161c2c183d5003e009c01a848b016a23da486c3af03123b5c92048819102243276bc5870fc93b5613283849cc72d1c2838e62879f0ebc72f83ce9cc72c1c6de8b148fab0ce434487d4879f06241d390331bf609941d78189074e08b401a83a3079e490428885830ab6398c81d848a9da718ac30c477d8eae1df26b4c5130b6235a2768c62b1d16419c30c4ecfa1ba13f2766c7850ded1c0e3e687029d8b3b1434f482585c620926dec6851b793b2e14886270c313b2634c8ec59ff64b42719ce3301e920661de862b10313b0e18c807f051d0fc618f83f125a1392e1d780311c95356619c8d589b6308fc6d84df5847a37d26d8cdb1160d3b0618f86548ecb24e43b28d8a9d7f169430c4eb5847a3ad275dd2bf1bf53ae625981bc9d6f08ec4ae4eb59b164b949684eb3847e22049684eb186363fa4753cea707d10fb632a8ea707d93abe08a81c08d17169c345862904c6178222bc14b047e115a756c43d16e53aae0dd81bd1d53015c0ab4ea78dca1e02752c31f0cad3a8e34686c09d430c6c18c8ab4962f0c7c58b4ab786360c6455b4e9d8632195274dc5130cf53a6618c86569d2f18ac7124e9588f610c425e4e91863e2a02747c31b166d3a3602d81be927718ac6aa47e5874e24ec1d146b986361952359c7e70fca1f747f786b30d72196c9344e138fce1f943ee8fef0c36499c7094e8b8c561a2435943e387c640fa744c4e709153a1e40187d70bc13a1610986d50e9e0a52741c23915c93a0610f8e429cfb16ac2e84e75837606fc08780c49c630f2c7184da3803e00d42274d198cfa368a2c2c585248102ee30f80bb1a3139ce30f80210176112c6b14e71863238926f4c3191bd139b618c82b08dcf1b9c290435b86721a141ad4e6b862e0fa2710c0e31c41210600b8840804702840118e4e9cd3198c82e4e67868a0e82731c027045e0a8407a4e618d32495c4014e5f814200b46fd4e5d8b4e18a430c4e5983ba06ea72bc3a108160bdc8324e4f87460e9405183449c9b028405183a49c9706146fd4345868a0d1c01b4e49813a4a0a723c5af045d358e6b184c29c8b0c6c1f44e4385ee0a8a720c3030d81053e0a7906b03ed38fe36583d10d8538f633c867107b20dfa71dc41f091538de340905c9c6b18ac9d246398b4e18e493492a89c6708142054e318d2e2082716c80309f24b5a715c239069138a631587fd0ff61f747f7861b0a8a4e92713c62b0ca5389694a90469c4718c43294e2181de07ac81f4e1f8cfa187c91945a9854e19522b6c62b0d12411c7f987fd10061fec1e083c30fba1b947f7861b0c2e1954329856d0b52042c4124e138c56185c32d86b49c230cfc1ec83a29c1f0a44706c33f07b20e82704c23f1c12147c1a74d998472362a687c63d079636623b3c23f0d021d9a247c41f091d21161d58d0f0d962112705c31b047e46823b3d0471ffa1ff433087669c1308fc94d93970cba220269acd350d3d38165ed8c11077a3242701c23f047a2a226fdc3a707460c041514df5847e2a026f9c65d1a8d37c619f83d5074137be083815c9bdb2e142b48a0898cf319c2b08c449b1318e46c49067255137ae6368561189537a611c82b09a4707b469146e38dc61a6a6f3c33f0751379694c93109b2b0c2c6ca46879b12419c3434a79847e08f453c4c4d8abe15946264de38296359a62ac55f0aca31526e0c06108a51a1e31c86870d6536f619c93be9b7308ec7fe4db7821e03026dac149132d21161e888449b6308f45454daf83da48d26d6c5d50b9e112c9234dab876e412240cc8191aa936a634a83808aa7154c33d4da38d2e4b4a6cfc0ef0419253e0a5894e9ad708fc423cd6b1fd502d605a88469b3309944104d9583da0fba6c9d2670d69364631386169b1b08fc6c5c3390691212e1d7884a9b13169c31c86169b0b0eac19f83cb0745360e52b85691891360626e85a09af70edc1f44d798a3206342ab4d7589ba122a6b8c3d90d221b0a6b7c33f24e135b621284e50915211642286c29ad70ce49cc4d698d2619ea6b3cd350d39358e24884dd0989358607883e29abf1a3c33d48fd802e23f2466c01711993576019802102ad356e0a5834d86720d326acc14b0695355e0f683ea9aab1a241de86b48d8f0f643634d518d9240926a7c4f30ca5353634986069a7b169c34193be8d8f1a4436346b78d061adc9834d1d9a7a347440a4d4b8c623fca6a4c1e10272063a6a3d3990d3d343e1e88d0e9a8b1ffc34f4d438ffa1a7a6a0c7dd1a7f1f9c3294d3d8d0e4dc269bc5a5103d31d63188c7492b305340a589589a6b4edc3fe4d33806e0d1c698c5150cf5050e28a81429a5f00841294d0f8d96343a63cc62918f134b631582d09a5318ac7f94d279c823faa692c61b0c561f6440b86b49a4746047f54d1f8896092c2e94d1d8ffe411a68dc1d901e9346622584c49a2f01a484848a7802e229a689c2f70665218e00b88629a2348b430d48ef802e23ba687c6c50d861a342ee4d0d843e094a67fc6810d0a2d8267dd0471fd62d8267cc105231533ce0e7907c99e313a49594029820e00a212fc0fb04bd33be082934e8887104c2214ce7812e4cb266fc1d52435332e0829088886713cc219474d808a1d320bfc1d102fd331626c92b4998703fc8d24cbf823e4a7265ec2fb254d32d60219216995f0ebc9264cad81fe473a652c2ed0529))))) (q (q (q (ReplayFast.packedGroup 6 0x122c0c3901a8307060c2ab4879802e1d4c43c4d478d2a22bc33d4cfb807a020a3a9c7531aee4d7479f4c5584720a22617c6971a6122be1a088ae9787016c8b84b5b86ca19ea587c5331133149c33d464f81be0384327475391321d4a457c343006d22ae03593ac91330a1c1408d7e908736947cd87f3850a3dda3c3c6970a2a0d0c33d476d817e13023b5c6970cf20df23a9cf6326ba363a362c06d0ea5199602f81568c4b04d409b867a8b5302cc0de45878a32155a2c1c1870a32492a1e6c3cd236115b662a8dea8a87145c245452b876e4972285cc1f0ac230ba283cb6309f716943b543e385220f8a217c1890ab50f8e23d861c879f10bc1a242358b4a185a05ac23509ee0f8c11a86cd041202d41d785a9079e19e433686ad0c4a1b1427d43cf8b520f3c27dc55f0ed913de19f852a87c708d436683af0a1619b4356833f066e19e42d28209016a189436283fd07c613dc73184fb0d02141a285c235079e1b3410480b5075e142c29583e30a86157c27d4543879e14ac1f184f78d9a08241d7855f09ee35ac286c45717390f8e2d283e3166e22645808b0d0ada398a1f1c3e30a1914ae72586cd04120ebc31e83cb08160bdc1518e57003e055c0e043e387c62d642c38bd287c71a146b58b9307c633ea286cb890b0e31b2285c3fd046913ee22b8b4689ef2f7422bcd291d2e0edc42143e39d2e150c7644235816a14ac19f823507da1db41f1855f0b050f8e2af8b8e8483157c2b28bc2846b08d4295833f066e02d41f683e30abe09021f1ceb30abe169458786851b7a146c6f242418b4a2d6c3428feb1bca1ff428d87f2846b02d42958235067e351c33683af0c4a1ab436483e30cc908d633c8337067e08d46a383ed0cc908d62498d470b4a115c11a8b3716022c347f58dbd0ffa151c3ee8d91224508d66bd8eb30b4a22bc4558b5906361a147f58ec91bca195c3fe8803100e090411a87f30dca1e0c285850d0f0e19541f486d309ee13ec31783bb0e0937ce2af856518a135ee5c48d6b1795351e5b38b1b1ad62ea25ccc56115951db676b8b988b532e3c2c1cb3d1ad62f3a295c3ed0a5602d41d785a90eda160c6a34c218abe2e622c1c3af0b061a7c2af87fd168e1f743158d2924ce3afa2c1c5a50b060c6c74b87d58abe2e723b6c665171e2cf43b38c7c8ccb19943b68b408ccb16943b68583172516a6332855f180a16a458d452b87da02d43ea852b1842351e2af8b991c122d0a69fc3d923a130862af8c210d3e1ff43e99313164930862d285830abe1b242be8d7116ee2d6c21e86851bc914ae2958b8f167a247611f88819a8e1984381452b8d9216942958b3716021a7c3fe87dd0afa448c6b88627161a185c2a38dbc8a570c6c89186270a55204e3468d7b0d811f5605a83ed1026157c5b48c0f0faa2c72409cb67180a2c6c3eac23f1d891db682388030dca1ff43ee85a51a5a18ac32a86170a8a3a3a3b2c3bd07d119966098c0f0c563fcc82383b70ffa37cc1d045a997fe302470986810c56411c76486550a870a9c714452b8c96195216cc43f184102d605a866d075e0b6431286ad18a60f8e36686c9067e19e41d78189246e156c2bd85770b2e029424581bd07c6008406f80c485b30cfc1f682d907fa14ac48e83ed07fa157c2d4452b98f62e445e88c6b18fe1694344862b0a56151c2a1930a8a5718ac3ea87df102a185c2a28e8a85b30fb419f86650eca0b642af8c11168a2f6c7028e0a85b30cfc1a386730cf20ebc2be912323a20f6c1ee839b207a14ac0b6853f11fa0b623b2c55f1735199659f8c7b17222f446038c6b047e169418d866523424bb463f46c5875e062475c855a8a57006c0ab92e088af15e491b40b5816a0fb462943fd87a247421f6c575248102d605a83cf07da247463d43ed816a0fb41fe83cf0abe2d145cd89cb08ae30c21fec3cf075e31fc63583fd09e618ac44043fd8d9a0f3c419852b0a5a0ff431e83cb1da916a66488bdb0c5616a42798c3126261ace3e98d3e8b531b34419856b1d1630c440987d326250ff61d78b3f18fe31ac5e8862b07fa13cc44043fd8c56169436683af106615ac7688e8b0d66204c3e985a925a102d61f680b50d8a24741f686c5016a414c1f680b50d8a1d942af86c5016a32445cd823f063618ac618843d07f91d962af8c108d8b31fc6038b3f18f618ac3628adc8ccb08fc3448d8d0eca0ce43b685430cc9397e2af8b1c9103384c32946c584760fc21f6c3af1cbe1b242be91230b0a3b648e886c50c4e0edc1e883ed110224762af8c8c91030ebc72f857d1db21b2436291230c4e47441db83d11ae20fb42c2855f168a2e6c5ed8c31047e0ce421e888087db1b2459f891d180e13fc2d0831b03da0fb2710c3af03023882709c62b0d6615147094edf8f3e1eb276dc3d507ae0ebc72f81891bf640f401380f5090a15dc4274c5398a6157c2b08c4898a731ac2b28c529db30ebc1ee81810745308621e8c209c8310ec97d46c587b60e8418186c48a030f6c72083a089ff140427f80f48adb16946de8d2d0a9215b276bcbd91ad62d0a2c3c6810b0d398e7318b408a0f141c9df45b18d2619ec1aac5b106a924360c483a2816b02d44864df385221f7475f4db98b4a36e2381c7030b7123de173810b20c1161e11f8ec88b0708fc6f98ffc816b392c1d781890a2249041d18dfb0ab6) (ReplayFast.packedGroup 6 0xa148c1c47110a13e0e2548f82a303154481651759b8645ce29e8ddca2e345046e85163850e37228b0d0a908c945263288de0a28338146e281c5039e44fe6e391851ba544f62ed841109b2119a897c2c9178544662f492d8a22b0ed405981c09bf337e4978453b8a5e149433d45358a6a14ec82850bb9fd62f824e3c101217525e64ac89c6928f251c4bc89f3029627b24bcc14702922c024a3c979128e05344b95105a76a366a749d1051d26126c6ed5105894212546ec47098cfa1c220acc05f02b143f696592c705b93f5e02d8fd6a1d741cc7848db58026117a4a9c95314a6052c505495992b236d450850d98232443a86bca8f14f22ae2622c47108da36ca489c5670ad23112484c0a1014a156404f802f003616548d149059212244c2b08904a1870eac72550c187a64742800c623200142fe33e90bd8c42197a85ad0a91e75429e19f8e4aa14b028c050833f204d19ae339866aa13b06540fb4de78142379a84bc0a30142425a84dc0a301420eb41d2509787560e92848d13d02fd36b630f8daca11b18ac738508b8c3e1732719c3b51c65422626284c1086211ec9844e67875a422414f8e66a11300dc0c68e4ea0fb12142bb8554a0f70e7c33d5077887e4c42835ccb120d63412838d0e70fc540fe2388473207e3402835c4711a01419e0c88ffaa0cb19f43088cf4a0bf299c11e89eaa0a719841a4504f8cfa1842826c1891b0938ce5f18e32a093450479d5043895a044c26e8502a07f33f40308fd6a077084481cc2e504d5409600a826aa03712dc9104ffb81fe3cec24c921e9fc31be40554fdf83a613d27edc1051e093f6610f8f509faf19f48b74fd594ae052c5074fd38d2a0e1278ec30b1e393f461f4862725f93f3e14f90269f9b189c40d4fcb803e465a7b4c23d11013d1631085ce9ddb13e432c4c2f985e00da705c4ef1dd9361e347858b0d8507960f28e0a9afb3d146c38d7c9e8b3d1414282831e9d3d167a282871ed13f2618f8a7e9f8b019c08182e322953f0e293932a804f00d40168027003e0ebc733414f824a071c0a74fab80b249522a9c553074d3bce27791189bf33eac7798df89f7b15a43a64faf8c3e17527d6c133026e155a7d5c19d1bf1214626c88509f5303e40424fa7839204243864e0183fa192427786c29bf338040c98df89de706647794a9b95da2a6c11f8a88974308e411d8ba0842f011415682170e993e9697a80f49f1300fc7c44fa3807e020a7d0c2850e7d3e7e13e827906de41427c9c03b01513e46095817c9f1f139c2a884889f1b08942f6827884ab172412a47618ec20c927c5c2e720ed3e2614380809f0f00ec0414f8581ba03c42814f8389ba38ea7c0c09b013237da7bfc213054e426a3a5cdcf1b921d2c6e64f7d82de37427bdc09b05c60a9c8304f67832a0114055478b8f161c027b2c11901213d7e11282ff04ed3d7602881569eb7003c00a82568947128c15b4f5980d201ac1af4f558af2155a12ac06104a93c6633a85570ab610b47444d3d8ade05f439087c491ef3fcc71283b71e311d460eb85e1899a483a2efc4cd03ae23da131c62b0d02169c8238ff305a2389473887fd1006075c18f831306421f743eb86e5247a4c1c30c85df0bc2388c269806d082e098c386821b0f4e34f42a4849708fd086e10d875105293d4e08584cd20c13c762d287cd0fb23c742dc4d419a82185a7a8c0611b21191e17286469e9b0764050811d212d3d2e0d6818e9e93019c88a4f438be6401a7a0c1d509e93cf605182ff01e93cee268841708bd3ce609381c502f9328e09c8ca29e6f07540b34f3582060212798c1890cf20e8a797c1891e5b0ebc1d14f2b89b208447834f27829a4102792c46f1fad35ce0b8816f1ae53c7e93e80849e3b3afc118829105ad3c6e11e87029e330c2c2034029808600a2677c4cb19dd1bfe0b786fe9e2f02fc8ff48338d9a20ca68fc6231a3d1d3607e874c996b03ec65a45af8c4216ba789c06b26fd3c4617a91049e1b01a48464f0b83924842784c069277909b62ed92b7214e09b2783c5db21860192782c4730082020a39fc73f0de20204003826a9dff05cc6778471203e058c0098005240d3bae04c907497c70ca419380f491872f8c4618e8f8d9215f42d048c58d923baa0a9c05f206e054a461ceff178e231446191d122460c245e784ff03c63a3c781c55f17b13bfe2b28bce9dfb1a3432186c09df7017c2274be397c61a3c2be851d07fa0edc5d78ef783da4c7a77ac29d07493bc636083030a020e9409f818e9ddf051c82e4eed85fa4a8a775c5790b413b9e31e83cb0572102a772c09f014a130a745c0a1014a156a617c8af185d008e1d780a10146038c07291b500452fd67458bf50aca2ffa484c55f0aca2422771c5d50b9e16b42274ee18e421bb276bc5fd0cf53b561d9820903813b4634a86048b5f16bc12485ce9d7307040de813325113ace01b81851c9d3a6e34b8e9a9d1f15d491f4e8b8abe15845f94e639c5e35949bd8d2a9caf15945494d318d2634c2725c0a101460e9a709c6a5038136460528d909c1707ac1d14e0987220df22c3c8af0f71061e0c385868f7314443dc4cc3808e330a702c1e1027205b26f5c0312445364620f80369af7185414b43cf8cf219dc1e74d77860a09e21aec68906b912f624384bc9ad714640c38d6b1d12156a6b5c5550aae)) (q (ReplayFast.packedGroup 6 0x3bc1fd91c70c4633221cbc397201f05cc31fc59b1b8d0e5e03e8dcb06ae070c0b2807d1b960d5c17881c301e203bc38c901f0eee41a41cb8283050a37246e78dd123da477480a82b907ca371c6e683c70202026c10a85990d5e18fc2eb900f1bc10e5e03e8dcb06ae070c07793b9072e418c0818dc9222737346e79107857247b2841d06f010d40962988dc29f8707740f38dc702e6370a3b1c4a90a051bce8df84908c13134c92d8dd88bfb041c08184039b8e096c685416982063e22074c1dd03ce078c6e391071b8501f6201807d1a1646ac8d1407d880603bc659807d0a6a37846e8836d04fa17f47e1407d81d2100c0ed8dc70202079c6e9807d01ba03bc04086eb0de6431c3b1816904ee3d7c107821d1b9a37243048ca52226373a0b4d1ab080503a620180ef01d2038c659803f008237246ea821d04f209dc34a837302d247ba201c5f1080520468d08dd28e0f472c2f98278880720446f08dc31a1614d4201870690234b5c06e801f011a40942018dc28e0f371c0ee8dd303be37740ec8dc501de409413b92d706a6378484184db05ea1c64383877702062042812cdc703ba076411382250751100e8128d0b02e649f4201803f257e3722201c17300fa100c08081c32412020400592c8a41314d4033807d038604042019127210e371417a81e31ba5468e077827701ba49aa03ec5f11a1601f429a9025a04a37822f8c0dd012108a626c8de080fb070c0778d0b00fa4aec13c92cb04fa37248128dcd06a60a1c9038de101360bbc6e78dc31ba2468c1b391dd0452376c6e39257020a076493f8f0c80fb377c68580670386037407785d70bda17cc2f88de11bae136403e8dc303ce07840ed8dd31b8a371c17a8099020248243828dd5215e4b6413b8f5f041e373465282a506320cbc6e752d981d2038c6598275240e0dcc0b491ef1b9101f66ef85ed1bc217cc6eb84d91a1601f468580dd01de09dc10e8dc9050e373c19991a39a1637441438dcf08020fcc1148dc680fb375c6f085d703860d4c0b2871b0f2e1194233807d001e004c78682f505de468c6e952d781de48cc13c5025a5ae377a29ad0250a6a371a812cddf01de32cc0b98dc31ba240946e5836d04fa09dc2f8852720a1409693e81731b8614c46eb81010386019c0f38dd305ea07846e2809921561cf485492d9198a119c03f9024a5b3176c788453583b614d46e152d39bae3fe62948ddc9e2314c46eb48119e22373a29ac1731b8e374407790151b9e19442cd8dda88070d4c7af8dcd05de026c0778277043a372400f827d01ba023468588111bbe13642f98dd68453377c68581011ba6070c06e80ef00ce32cc29a8353105a09dc7af827d1ba2372400f80350452089c6e685d70be617c42f682870cf6375c6f08dcf09b2483c90486ef1baa3e8c2388ddb23ba0fec22784031ff20cba29acddf1a1604046e980ef19664b5c6f082f525a6375c2f982792596373429a809b1bba136c68b52d781e203bc2f68648a5a7070c17a84d91e12345c04d92cf801e373423385d725954afe6ef8d0b020203bc10e93372576375c2eb85ed1bc2136490492791ba9441e8838dc4a57b3e246e452b99ebe026c6e652b585720cba383c12b0132070c0778706a5670d4c13b52af820a3d22926c2ef1bc20b8c6e792332499468e8d18dcca55b0b9c17a8dcf1bc2047c271912ca557175c88d52a99ebe3732953c2f9258e09f49038dc8a53313242098480a527002c0b0528583a601a41ab910d21561b5c39e801104dd4436005800d2219057604d821502ba4d2c6e48285213e342a941cde124fb136426d84d51bae37746ec8575205949ee16a82a7050e29ea93bc70b0eee0d4c90a5275838e0724934cdc306ea374a8b9c11f1bb6132c26691731bad493608b8d0b0236371c08f8ddb01ee037c9268dcb24d2495c13c5271a0de4402934c0f7022e342c08f8ddb0236371c9268dcb01be49c46eb926904f149c608d8dc7022e342c08f8ddb01ee3bfa934c0f7022e342c08f8ddb0236371c92691cb1b95495e65984cb099a375c29a8ddca49b026c0b981c705d60a0c836881127720d4c26684cf1ba2374c6ee8de107e623a2925c173248f05b46e1524185c60a9c14a520383aa07440e58dc31b8a480c6e35235a3423f9c919c5ed1bbd488e008826aa43701bc08b80f4a42f11c42c68ddaa4230724173879ca41f026c17690aaa26f0b941758dcf226e3732903c28323ff37441b68dcaa3df108c93a51db80e632cc7c480811b9200e410e8041006e108c6ea51d39ba20db46e15103a20607ea7c6c2e105c60b941748dcd1b963e346f051bb88da409e99e8dd49f9719446e7474f822a4a4468591b1050e00fc8da424584e6089c112821d05aa0eb41d091bb044a08741d682dd0c46089c81382d504e609d401a803100e607040c782451bb6047c6ba92011f49091611283ad043a0b743108623054a37342eb820f099609146f082ef0e9e11b47e58dd4848b089410e82d504ea09146ef51cf87e637423a7c29522c21d3a8e5ccb30452089c29d51bd8ca2376a8dcc0791b9d46de2008dd0a02f007480b51b5820a02128d8c47108da342c8b58dd4a3570db46e851a989b211928d2c82d1b91468e7af91a186ce37428cec09b26e9466e6e69197873a37128c6c281050a3724685865122da376a8c5c10b05e6) (q (ReplayFast.packedGroup 6 0x32f408f8d0b1b8e376c0e2914b19961c943798dd8a28304ec09e80931966377c88c86488127024c1338ddb2282342c8dfc1010c7d450613391379eca376a0bfd1e51ba1024e76b8dd3012637441b491408127131c0708ed71ba60e4c6e5806b0272371404c80cd003a452c38590ab0e4a41a485491371bc205fc27284dd1bae376c2ed8093002a01948c68dcf239e0cca049c0e10fda024c685417f8272371404c80cd098e0e4c6e5806b22961c940918dd902fe46ee2968ddca26f048c27784e91bba05fc6ec5109804a00ac03e80f704ce03d42718dda9daf04e41db813b00620ea4300d34305450e4e8d583928bf317e4300867a902332cc349867b0bef179c6ef4393806209da066c0cd05c200c413b80cd0726378417a8810883711c48dd8d0a872700ac1708025019a00cc00e803119660d1428a82790bee3b5a067d34304ca0ea2066c0cb05c2048c019801d004a00ac03e8dcb05e60bc417282eb1bc2374c6e78dcd019a32f407a921b1b8e342c1a2839d0726371420d8dc924de19246ee80cf027a14646e1849102e637648848ee102fd033e65991191bbd03366e582f31bc213a46ec84ed1bae105c2778ddd004a44dc6ed82eb1b9a0b946e782f11ba6033c0668123006600740158345073a0e4c6e2854b02fe1c8c39387a7059a375420d8dc904221b5401f91fb1a1544de1798de100fa138c89b50918ad608648648dc5024614c46eb8471237e37648488f3aa37f43240198369043246fc6e791c387e60e3a8dfc2e919e237828d1c1d722820da46e947f5899e136426a8ddb1bae376405287f4a2db0bf407a833309de4b6a1e3c6af1b8e071c1a980f701b2373c183807d00ee05cc0908dd106ce374c95683e7078e377c3b985ed0dde4aec95e513183a61bbc0348267241e3734375800b0f3a0bc46e592332595444e0e98173220e49c40d7c2671966020c2388dd71bbe06bc29d510783a601a413380030012001401f81611b921c6c84a92c70f2e175c3f68dd70bfe378487ec4cf05ea42aa878c06b1b9a026c375879d1ba2216e6e981d31b86073c6e281c91b8e450442d836503560e82866c2f7220d3cd61428f34a10713f42498fc320193a4e13384f31bb23a4c26484fc9f8715042b74f098bae35ee3078dde94870c2408b90f090130bf48664791850245b46e445358a6a075c0e58dd31b8e473c8e1453588e2099c26c806d05de026c8a5879d0e1a407c37587970a6a1e442ed8dcb258e1e8c6e48353007e02149538dc31b6a3cda3c8c09b05de136403682670f2114d603682670e1a1e5c955429985f20cbc152833309ce14d46ec911d0f1e42bc4048dcd05de185414c480989ce376488e87970dea11c413382b91ebe372401f83cb010a374c90382f51b86074c665473f9b9a083c322c2ef1af514d62eb85351b960be4199832f076243f4310860a8a6b175c2ed8de109de0e5e17e864883d30bc40388dc303a60d5c6e88a4326c6371c1f28173078e1dcc3ba90952526452a0cbcf0908bd03a6834859880fb0e5c07481971bb6099c0f48dd700fa372c07884731baa377c80385290bae17ac2988ddd1bc2370c304853505e64a147758dd303c63712074c1971bb603a42668ddd03d2100e2948dd681d30e5c0748dc7032e376c133807d1b96100c04c8003001637140f081e31b86374c0b9864523ed100e2018dde8be31ecc27e440383d2375c2018de10bd6183a201c1971bb6099c0f48dd700fa372c03581c30a6a0bcc85586ef01060014839902481d3065c6ed826701d201f46e581c304b6076c0ec81dd1a16370c6e2927f1ba60264178835722623c341428dd10a6a373c5218de084cf0414084840281d3175c0748d0b03d2375c07880dd08d6008404640e98bae07a46eb81971bb601f46e5806b038603c4074846b24b6103c20e8dd91baa027494b804121561e242228ddf04c316d430840e980fa372c178826704c2374c7e1908301d107a603e8dcb0e7e370c0f38dd305e2070c0f08dc50132065c6ed81db1b8e04240f48ddd00d617c468584710996452c3da90ab215203c407788090ae541d623691ac9013119466286af0bae19346f0473f832e376c39f8dc70996042477f83968e7f065c6ed84cb00fa372c12d81d903ba342c6e28dd3020a2022304c4d70c12375a0cbc197072f17c46854197832e374c0ee81e703c6371c6e1927f072e0fee80f8162872f377c0cb8dd303d637747e181e303ba371c08083971bae18246e2809900fa372c03581c30de244246e483fb2295182626d84d31bc21cfc6ec43fb80fa372c07782eb05ca444a1cbc1971ba6078c6e2809903ba371c08081eb1bba079c6e1927f1f8601f46e581c301de135c19888ab20ea407c6e782eb0de2373488491071b91065e6ef807d1b96070c07782f1072e370c0f081e903b637146ee8dc7013204040cb83fb1b9e18248d1872b03f5468e03e8dcb00d6070c958879d1bb2136c26b8de11bae1cfe21282c08c130f948ee43fb832e0e5c6e181db1b8e040403e8dcb03860a141f381fb032e0e5c6e181db1b8e04040f08dc5013207a46ee807d1b960bc403581c30e561cc43ce873f09ae175c3048dd6832f0e5c6e181db1b8e04040f08dc5013207a46ee807d1b960bc403581c3196614d46f08dd10a62375c26b914b0e620fec6e783e7032e07e21fdcf8501ba) (ReplayFast.packedGroup 6 0x34ec311832e82cf0d4c1ba91dd1ba60f9487f4143a36e371a0a0c2f90bdd04f60e592b081d3047c40440cd80d600b400d802f014a37646ef84d11bae17ac99d4093860e0c246e58d211ba501ae019813d1bae050c6e2806b098e135c2688ddd1bb21544248406b828637140358dc3019a048c012802b00fa09ec6ee80e9028237840c684ef01ea024c6ed929122a604646e38dcf1a1605cc12e40938126059c6e34093827a375c0498dcb236200ac01281411bc209ec6ee8e0b1b9e0c0412d8d0b0c8e175c0358dc3019a01a4074827f031a46540e991a71ba50c060a08de10126372c13d8ddd004a00ac0b38dc704b6382c68582851b9d059e074827b1bba09fc09e8dd700d6370c00e8eff23f5050613d8ddd01d209fc0a18dc5027a375c0358dc3003a00940a08dcf22a6376c0b38dc71dfe40c4685416781d209ec6ee81411b9e01ac6e180931b9609fc066813d1bae176c7be4141827a375c0498dcb0bb609ec6ee80e904fe01ac6e180cd004a00ac8c68f5b038e371c12d91451a16462c6ed40e98126372c09e8dd700d6370c066814101d2120c6f085db250a374c17d83011b9e37348c6865126c2376c3a18797256e44f46ec90031ba903a607980931b9609ec6ee813d1bae01ac6e181230192099c2fe8ddb1b9e46bc17e82f702ce37846e687190bb603a2241c0931b9601ac6e180cd02460c241818dd31b9a074c1ab91428283024c6e5827b1bba050c6e2806b1b86033409185511bb202740a084831bc20c246e981d32249120e0a081431b8a09ec6ee85511bb215040498dcb027a375c0358dc3019a176c94284831ba618541808dcc828303cc13d8ddd00d6370c09180c904ce17f46ed8dcf235e0bf417b81671bc23734389879f0a11024e04981431b8a050409f88108a13050c6e2813d1bae15042a8880b1bb1024e28482f91b9e17f40358dc3060a374c0e982ff1b9a026c0494509828637140a08033003a00940158031196609dc13c85f71a8d09fe012802b00fa03dc13380f509c2376a13dc0310de6372c13d830525661bcc6e5827b060a01ac6e181d502863714066812304fe1b5c04d8eea84ff00c4284427b8de6372c018827b04fe17f46e782f90a13337c2eb827884ff374c284813d1bae048c0358dc304f63cdc38d8797212a1bcc6e581d50286371409f8069019a00c436b920f001e373423382ff0bae24dc13f4509827a375c091806b1b8609ec79b871b0f2e42543798dcb03aa01a406685090dae483c9674509828637140a08cb30bfa373c17c8f9f0bae337a13dc6f31b960d4c035813d0ad6050c6e281410062142413d46f380d6370c37983572212374a379d13f1b9e04f46eb8a431bc2176c379806b1b860754066812319be443436b5109a27e373c1a991c31ba11bce0358dc302460bdc17d8dcd1ba60d5c3798f369efb4a146e98dd107e6437a521d13f1b9e01ac6e181d502863714066812300fa0bf4884818d0dae290c1ab8dc71ba60fdc08d8185041906360a18dc500660632521d13f1b9e0bf4884806b1b860754066812320e61b5c0b98f7d06ae342c5218dd2a27f007489f91fb811e342a8fbc5db231a3d6a89fc5fd00d6370c0ea813d1bae050c6e280cd00660a147ad85db1bc244fc0c6c09d1bb213a40c68490a27f01ac6e180cd03aa374409190730dae05cc1a98357227d3d6e9148f5b08cd050e015802500d605e4019801d068a050a66fc13d1bae01ac6e18123004a00ac03e80f704ce03d46ed84e109ba377466f8dd88bdf468413b413d9bbe04f42f785e500660074012802b006232cc69951e58be6377a8e5cdd3250237328d7c06b1b860094015807d235d04f6019813d08d546be8d7811f1ba644b41ab8dcaa00b19448d38de09dd70e746e6413d827a0d4c0358dc3019a048c00e803101e6038426384eb09ca137c13f8ddd1bb2376c6e581d5013a099c1ab8dd31ba241cc04691851a1605cc6e3413d80d6370c0668123027a131c27584e509be37746ec8ddb03aa027413386d6827b00748e58ddb027a4014685413d827a373c8e58ddb00661454235806b1b86048c2948ddd03aa059c80f900f0bfa175c0358dc3019a32cc7d08dcb0bf217fc09f8de11b8a136c775413da396376c012802b00fa04f408f88092505472e7fc8267006611ac2eb851500d6370c06681231966075426686d7013244346e28dcb027e17e28a0cf431bbd1c5e38b80849daf0a1479a8717800e09a209ec06b1b86048c019813d05f20bec17b8dcb1ba6373423585d726461bce38b8598827b01ac6e180cd024600cc012802b00fa32cc07a921b01ee046c6858dc702e6071c78680991b8a04fc0a0901d1bbd024e066812300621b5c1a9827a80d7024c0358de1060604e4184813c80d7024c0358dcf02720bec17b813d82760ea2035c06b1b96374409d813d00620db4408827a80d746342fe852d1bba136c379806b0272371404c80cd215642a438590690a62375c2ed935900c91bce09c83939b8a07448dd40939e2245046f086f30056009403e809301ea03dc1c98dcb0272371404c80cd0bb6136476b8dc7038a48a49ad4ed781ee096c94891b110a2342a379c093027a04ec0198cb31bbe1bcc80e8dd68de700ac012807d012603d407b8ed71ba60e4c6e5806b0272371404c80cd024600cc8a08de10bb6463426c8dcf2436)))) (q (q (ReplayFast.packedGroup 6 0x44cc0a184c709d613942768dc91bba37646f08211013a4d041799069048a095a0c6cdd101da376c1338dcf00ca01d47848ddf06ca342c033807d1b9a026c17593610e7a41a40f4818d01ea131c275870b1bba09168d193291b8506366e680a5110e06346ec41e99b9a026c13383651a16019c17e82fb1bc2374c42d90fc831b17ac0b3cde10c2a222a0a1c7191b9d03b66e7807d1bbe019426f81431b9603b403a91331b9a08547848333065a0bec1528dd302ce1cec8578ca482cf16641a983891ba1050e17c85f3263103b603284df04f6378403e8075226637341778cbf0926085407684ab096a37646ea84d50c2a104c24087a521ee0a6a032cf091966375c032814304f637840b3850303d2063424984d906ca342c17b8dcd01da12ac25a8dd91baa18542378481226a11820f4c417082237643b18dd482ff3fdc281416784c2050c0328dd706ca342c0b38dd90ec637542378dd700ca050c0b38dd90ec63754208827b1bc2136478483651a16019c23081e9215205fc12283331ba6371c17b8101092109160a183651a1632cc141832d1b920b2c163859e82cf050c1b28d0b237e059a0f4c4d91e0e3cac10a8dc9219a37320b3c09d028609ec6f082f31bae13641b28d0b00ce05fc199832d1ba20bdc152885b1b9a1c2c30a821522ad050e0328dd71e1201f46ed81431bb209146e680a3226644b46e581e900e2370c1b28d0b048e332c1788166848f071c0e98770848b375c78483651a16376c0a18dd9223a1e5483482470532372c1758599048a332c278c35322e2370a14cc2470522019403e807305f218f47d24247828637646eb8ddb048e098686a8dca848f0a4478483651a1644743c790af042a0bac66587151ba2378442d864505f643e20a1cdd71bb6132c1b28d0b08e2099c0328f0900ce050c0f48dcd0666374417d8dd310b6458490741e980fa4d8c899414380ca01f4052912d1b96375c26582671e120d9468580670286378417e80f500e2370c1228dcd222e1abc1e881e91ba5091626583651a16099c03382911ba20fcc6e9885b06ae483c39e85988287132c1b28d0b08e2099c784806700d601f41798143050637246e8840107e6371c6e981c90e323734878920f21521cf4230880100120d4c925808282cf473c6e9414386ca342c1339182825f17dc6e340659bae03cc032832f01e60d94685807d025e0ccc15e82cb1b9a37241418dcb1ba240541f98dc71ba603343d18245219d04be079833301db32cc0a140659e12375c1b28d0b196603b46ed8065238e1c542748dd9223a1e5c37a87f5007e3724165814280cb131c6eb83651a163c240768ddb04ce11c4368938d01e632cc6f080651b9604bc6ec84e71bba14d46e693350666050e69d8dd0825f131c6eb8f0906ca342c0768ddb08e2099c9c686d11bc201946e58ddf08f60a6427840ed9e12131c07980ed01ce377c1b28d0b00fa09ec8a384dd1bc20cbc6ee8dd9025e010401f8dd523aa3722097c2a50286372c0978dc9219a373430a87e0825f4d0409782468287105c8ee83651a16119c3c78793215e407c3ba826106a617bc0b38dc32202050a130d0cf1ebe1cfa0b3c5ef02ce0dd417a8dd2848f0a941088261048d1fd623891b48ee31dc46e94791a496371a3b9c62915e90de617c83788ee30fdc6e3471b9b9e372438cc2f725691c5e19782a50c890d966ef87171bc20d946eb82c10042023a1b2c7171bc201e46e78f8d1eca376c133825b1b8e0d946e181c700d2132c99e90c51baa37242368719215642a478485e28e33026c43d8dcd0502372c2f692ca8e2f01e46e78f6523790d9689b91b900d601f465987171bae3744048816d011e038429c83650042407238bd027099611b42088dd104b6371c035807d02da43241a98dd308be1e4c3ba92148bc7132c23691868837375c6e582e500da099c26386511bc213a42778dd91bba027420b841b20fe01ac03e81cb03aa371c6e1825b1a163cec3ca879720d21bd42f187168de7072c6e346099bc213a46ec84ef1bba106c20b809d00da099c26382251b9a0b8c83f92030bdf07540eb926886f31c1c6ef40cd9ba20de46e782ed01361b5c080835306da17bc6e18ddb1a2e047c17c807d098e1fd489680cd1bc10de6176829101361b5c93a810106a601cc033806b06160de41438ddf1b9249dc10e84c70de61c6c04186091baa018438c471b898e01cc03580390082375438ccd911e8637642688dd68de71bac3b892148c1311bc30492d286f3373c8d08dd31bce1b5c93a83530bfa01ac19f92150ee61ddc37790a123b60de46e146d782e6474a326c7a30236371c08f8ddb0bef37442f7c35306da0d9c1b18dc32226374a2f1c35302d914266ef85eb1bc112466e681c9241d0f1e2f58648860305b4293853316b509ee18081191a1609ec6e78ddf09c637442cd83c71b960a141728dc70bfa01ac03e8cb31af6175c2f585e30bd2375c30884910b7a11bc6ea85c91b92084413590810dd63e240b9924b1b860d9444c44918c12120e2c68ddc878f037c2f6827d0c9a0db41e38dc28603138c6ef807d090609ec6e782e51bbe0c042cd8dc70bfa183c2c685d70bd637746eb860903963d6a180c4e300fa0c046e582850f22342a241cdcb06030c1c2f6931884ff1074160427b89c632cc08f82fd0a0606366e8811f23ba) (ReplayFast.packedGroup 6 0x4c6c749407580ca005408d8dc7023e376c1b28d0b0a6214b46eb8ddd0996072c04982f11ba242446e940159e22373c0668dcb05ca0d94685828501da1bac3c6908100ea0574122826b002a118a0aec0ed0dd61e3403a8dcf019a372c17283651a160194142908100d6376c09084cb08be005413483530f9501d607686eb1b9e03346e582e506ca342c2388ddb048a14b403a8ddc81db01ac03e816d1b9e03346e5835323760b941b28d0b050a019426b80930396371c94891b10fea3b5c00491e70e85024e03280f706ca342c0338f5b048a376c2388092819b01ac03e91ab02d9024e8ca80030fe901d626b878d00ca03dc1b28d0b00ce11942338471001e4a44379879c80cb03b46eb853101da375c0b380931b9a028c0ae8ddb01da375c03a806500fa033407a83032291033603280ed1bae05746ed84ed2291024e0ae8ddb012603b46eb8065019a372c17283651a160a142fe80670136467485585d70dde091c6ea841d26724522123c04108e646d20aec27b01da375c26f807506ca342c03280cd1b960a142fe807d048e099c9408dcd04da175c8048dd5008205743d086ef0e7a02040af906282bb03b46eb84df04da175c235840f02ba37646f0807d00ea091c13392811b9a18540499139090109ce0e38dc684db05746ec8de101da375c26f807d00ea091c13392811b9a18540668dcb042a019417283651a160a149b0873b215e0a6a123c15d1bb202740768dd709be024c03a8065019a372c17283651a160a142fe807d04da467412391ca84db01940668dcb05ca17f40ae8dd9013a0d946858067012603b46eb82850bae40246ea80410a62421c8078dc2848f024c03280cd1b960b941b28d0b050a17f4035807d211e0d4c12342679ba6074c0eb917482bb03b46eb925b0bae03340768dd700ca05746e980931b960b942fe9285204905760768dd709be024c03a8065019a372c2fe807d2502373492d85d702ba07a629881678a52370c0ea8ddc8127059c6e180ed1bae01d403283651a1601f493e8de103d2377426684d31bb6376484c80930c7d07a6076840282cf3c44076c1e900d601f41338353248e059c1b28d0b00ca03346e5828505ca03b46ed82450bfa16f40ea92171bb9057e1a9806b00fa057c923426781da376c1b28d0b00ca17f40668dcb05ca0a14122827b1bc216f42378dd504da3764130c4dd0ec509162ed818c83d3135c6ee83651a16485c0768ddb00ca03346e582e506ca342c14285fd10a2063613d8de082cf01940668dcb05ca17f40b38de109b247da0b3c0ed04f6376a076c45900ca03346e582e506ca342c14285fd00fa462c20d8471099637842de85d701da3734051830301ea01c46e1818d103a059a0c6c1d303d2374a076c0cd1b960d946858065050a0b9426585fd08e216f42eb918b1bc2116420d80ed1ba60c240c681e91b86475c050839283d307548d38ddc831b03346e5809b09960d94685847100ca0b9414285fd02cf019c8ca40ed819a372c10a809b09960d94685847100ca0b9414285fd00ce465426583651a1611c403280cd1b960b9414280ed04d21d0c84086eb1e6a00248f340ed83a613c2066c06501da0c1c6f091bd1bbe03b417f8dcd060e37840328cb3019a375c2f991df24b610a46ec861502ce1cd474d87371ba1059e6e6830b06ca342c6e482d5050e0632066c0cd02ce3e0c6ec416781da0bfc6e683071bc2185406683051ba601942fe830b03d2059c3a583e70c7d07a61b28d0b050e37240b3c21d24f103361b28d0b1baa11bc0b380ed05fe3734032830b019a1cd493d8dc8819b0d9468580ed05fe37341828dd3019a18fa0b3c0ed060e378426c82ff1b9a026c1828dd305c203cc03285fd06ca342c2eb85e704e607a46ec87631baa0104208846f02ce48720f4cde11b9a026c18583651a16185420b8167158a11bc6ea92791b920b540c6c2a7150d059e2eb84d90bfa0d94685806700d601f465982871b92374493c8dd508de118485483012156074c6e140ed80e601942fe83651a16019c03e80ed1bb642646ec809d031a375c0b384d1082e0a1c13d8dc91ba2378495d9085105a0db417485d71ba6370c0e986dc831b03b46ed807300fa137c07a802f1bbe17cc8ef416781da376c039807d031a37742708f3d01ea373413d8166831b03b46ed806500d601f413d8de1031a17bc0ea9246831b0ba420b84d1013a17f41b28d0b00ce42ac854846705d217f41b28d0b00ce489c375806b00fa175c95d8dc91f12166c6e386d7249503b66ef806501da050e2f6914881db1c1c6eb8065061601f47e582790c124c62032cdcf00ca03b41bc8dca81db03b46ed8dcf00ca01d403e818d0286133c2648de11bb20bf405280f4828706346e88dcf00ca01d403e81431bc20bf438a80f507e6425a0a1cdcf1e12050c6e682eb01da376c13383651a16019c0f4809b21561cf42cc8353031a019403a806b00fa09146ec80a501ea0bec6e9824786ae491a122c1431b9a0bac0768ddb04ce0d94685806703d2026c38590f7042a185414d41e9828637446e791b310b506360a18dcd042a0bac1b28d0b1ba203b46ed82671b9e019403380f3098e13ac27284ed1bba37646f0818d234607546e1418d81361c2c87b871682870d94685814305061c6a0a1c0ed1bb6099c6e7806500ea3c2403e8dd1031a)) (q (ReplayFast.packedGroup 6 0x50c00a8dc300ca0d946858ddb2522047c6e387f11b9d05761a980d3002a370c03280f706ca342c0058dc90286376c948811f1b8e373c0b9934d1f11050e0068dd701b713347fc400d8996135c2418dda8017087403280df04f2377c99b85ed0452375a003c00b000e372c0068093a34200546e1806501ee037c1b28d0b04fa416c6e482871b9e377c08f811b0be6376c6e38eff1bad00360038dcb001600546e183651a1600340b98dd11b8e0d9c8c2400d802a370c0068273001a00546e181d51bba002c04981431b9e019494880650ca249bc6f0406b84264902006c00b000e372c04980151b86019407b83651a16019c8438005007e3c346e4835302b9001e1b28d0b000e3724108806501ee002c006806b0dd6420413480db218e05846e792411b9a09ac00a8dc301260e7478981cd1b89036e0038dc90422003403586eb210209a4005806501ee0d94685806702be024c3ce406b800e372410883651a1600fc006800b002a370c03280f701c202040b98dd11b8e4a4408d82470fea373c6ea8dd703d2401c2eb934b251e4432003c00d002a370c03280db06ca342c035816702e6371c94881af0dd6091c6ea80070e8641a43cb8227013602746e68fd91bb1089e1b28d0b00ca00546e181731b8e4a4407b93291bba14a46eb847123261fd2003c00d00ca00546e183651a16059c0b98dc7252206bc37582471baa0184003800b1ba20fd41c3400786ca342c1238dd500ca036c06c806b041e001c01b87f5083a375a0d7c00b06ca342c00a8dc302ce003403280f700ce4204049879d02be0734831919a82cf002c00a8dc300ca03dc11383e502ce1bc412287311b8e071c0fd4167801a019407b83651a1602040d7800302cd09161fa8dd0844f05846e7800d001600546e1806506ca342c0498167039a07540e38dc51bba371c94881af0dd642041138dd723163784474835320c63baa113c065002a370c0e38dc7252207546ee800b0ca2142480241af80ca00546e181c71b8e4a440ea8ddd01ee0d9468580872362100a0b3c1611b9e00546e183651156342a0b0c00d0016024c0a1c0151b86019408d8dc7038e03dc1b28d0b00ce4e02006c00b002a370c03280f706ca342c03382850506373c6ef8dc9023e046c6ed8dc702e6071c049879d0dd6003400290728127026c04c919a801b019407b83651a163c140418dd508e21724030916f1bad002e00a8dc300ca03dc07083651a16019c6e981d3001a373c08f811b1bb6371c0b9800b1b960d5c8368ddf01263722005c00d1b9e002c6e980cd86ca342c3f58dc9007e019400a8dc30236371c0b9811f1bb6074c07b8067219e3d7c1138dcd241e1bbc0d7400d80160d94685800d050e0a140a18dc9043a372a006c06501ee0d946858067002a370c6e981d3001a42ac39e9095019a372c1ab816100224c8a066c00b06ca342c066803f1b92057610e806501be09da066c00b002a370c6e981d306ca342c033806501ee00343ce86eb00ea375406f806b00fa421c9258dc7105a05746e4407586ca342c02080cc801b002c6e980151b86019406f80db00d6026c04e8003001a37346ec80751b92087c7a88dd502860334375908102c220b46e5416186ae09a20a1c06501be0d94685828504ee372a066c06501ee0d94685806b00fa091c04092910f2101d600580151b86374c1b28d0b050e01d46e5835710ed01d695c800b802a370c6e981d300ca03dc06d83651a1601ac1a980751b96059c04d809d001637346ec8225028637547a88dc9019a376c948811f1b8e373c0b98160819b01ac04d8dcd044a02746ec806501b63d446e4800b06a600546e1836509e603346e7812102ba1bac388932282bb0194070815c82c305848378f888287059c005800306a600546e181d300ca03dc1b28d0b0286373c08f811b1bb6371c23981732592020a0a1c167013637340058353002a370c0e9806506ca342c0a192911b8e05cc48a81608287377c0a192ca82cf0d4c00a8dc303a6019407b80df06ca342c033879d21561bac8548245019a059c6e78dd5048e0a1c6ef8dc9266e4aec6eb85d70bc5091603280f706ca342c0338ddb2522047c6e38f0b1b9d059e00a8dc303a60d94685806700ca03dc3ce86eb01c2036c06c806b196613cc0668dcf024237441b1836f025e37240aec74f2282375a097c21d23dd033603283651a16046c097409381261e748558f0d0dd61cf400280111e0a020c1378dd508e2175c8038dd68127019408f8ddb002a370c07b83651a16026c0058dcd02c20d6480f8dd50de23c1203ac01504b2394a00ac06501ee0d94685806700d601f400a811f0236376c6e380750f1a0574049924b0dae37446e583690a62374c6eb81c905e211c43744093812603346e5415d80ca45cc00a40ed85720cb2049d1ab002a01941b28d0b019a372c32686930125033678880750f1a019400a811b1b8e047c6ed80f706ca342c23884cb198a3cec2328de11bb2175c2ee8dcd05d61b140e591ba812701d43c68065002a047c6ed80df06ca342c659864d0bae4cac29c8dd722e6446a03ac065002a0d946858cb300ea372c32686930a4e414486791ff00eb1eac37583651a1601d41418ddf1b9237440328015023e376c07b80e106ca342c035807d196614c429385330602375c1118471099649e427e8dd50926) (q (ReplayFast.packedGroup 6 0x1b747708080831b06341d449c7813244aa4e0c4c9021204f48bb464788e2191a4dec4950c2d26361d583a092f33fac7f88d5492b31ef49168e5c92a7072c0ea8ebc926f36c454e8915847608f458348dd8ad2159451a48d99b06159c2b28a4a91570d143f248998aee1562040c03d020205d404044e181360b8c85544c789c2131a3ddc7bb051d222e34885790a39221e274848a90f707c49be48778cba4da242dcf6915691f2e07f87ca8f2b1e5450848518ace286a416caa50ace276240ec3eb21a6411a3eac7d5172520464f4856715b9202e4ac897914b2051c5c948098ace2522400c55f14bd1e8e3d189488ff328a42b38bfe8f4b1e942b3856317fd1fc603085c922dd1f8607c92dc82bb05744de814d13191f2e24c84c921451e9e503855f14091e96514855f144d1e8e2b3898a8f2b159c5c947918f223f540a4814717211e464e28957029a26523b8caf7063e306a3b6c62b15e51d8e72a8d731d791d6e604856714611d3e56d856713cd1d2e4eb856715291d0e8a6933d1eca131239fc2f105da3d8239ed31d0aa91cde639856714cd182675a8ae68687071430442278686089a39ac1c7138d1c9e04d8fc48e3703ec7b346b380621aca05ac5b501691c66268939e8e2f125494c4715899641d2383c0f91f0d1bce01d8fa88dd313a488b46dd83263ce2011c02f00450e1e364838684d7069c13546d7812e3e02368c11320351b161ed8ef0825b11b409646bd875e3aca359c01d1ad519fe1d88ee68047006c011464d8ff213d2325c3ab1c9d1916087922088b7043c22d463f80ba4112304c0fb213917f61548f9286070c0c91845f7a7263eea2f7c30b0b7b13cc32c422f84ea08ba29ad2950d35142633e86ac89d713ac5c744f18c4648ea275c567141a0fb461044e7a3a201ac89144e18c5618c464c44c7993a18a464f44918c3e121c22484c289071cec37c8fbd22b111fe1c1816c88cf072c0e4880e88c718ac359931088c3017c229442980be40dc0ab441b9e1e3b1c0b98d7e88130c7c7cd437986f238fa202c78b0155100e11f87d32096414c2dc43fb89963bfa1fac1c703ed0f8635e8ef28727051c0a58a26870f1a342bf86410d7d0de63658409080e382c36042ff85fe0c04567436f80be3574229436781fe00ec90f911c86cb037c6cf4363806200d46d18dad08a50d665b98357887e2dd2180d2c305fe10e456142ff880a4b0a179c95305e605240a6899085e727040a38b8c818f043c06342d58d9a4c5a165c62b1d7d0b1e34686c28537134c94542998fea132c9c1427d837a015c0dd427b80ba01640df427380ce0a14172908684df453c8c783a084db04cc0c7426b826607640c740c380ae030a134c31b056d060e2bd818284cf199c7fb42659b1e3e642398f94848b490c2e842298fa6412c98a85b8844f361431e83cb02724b2c1c242258d360c7c8714163844a448c0b182258d022e74340869f0ffa412c6368e51029627320f4c07f1b49059e753865482c7058c32086430d0a059c0f483fd175507a68e8857d0d924b6c1f088dd11b22ffc0f488ad0ace28a20f4c8d911ba13fc5fa41af84ca3f4a0c6ce7b0741059e313816709e6192c32941678afa1b2433f851d0b420edc77b41638d061a145eb86c90afa474496d83b70612303432484e31dee16820b0c565189d057e019802102a105760ae8a4f028e2e220aec1490296281a0a1c0a509ce4a820a0c6cd07664922097c6230a050486039812e81db0ce477740db855e1d6c1a440d58c42174a066c3232695024e218847b1e2d01f6311876c80eb13340eb879c80d70c24952406582663d2a00ac3b30815002626680ff0932152c0be87270e4a1e9c37e847f001202aa006c10923b1002e08882bb253d001e25892c4800b002c1a9800d1b9600546e1800500ca001c3f58dc9249a4aa2003c365000e0014035806480170d94003800500ca002c035cdcf02420ba40c6400b801a372c00280151b8601940358dd3001637349268dc9043a0502005c06b1ba600346e5800b002a370c1b28d0b000e371c0b9806501ee08941ce8dc5224e00e401f8dc905720932035c065023e376c0068dcb001600546e183651a16001c6e38173000a035406880f705ea441c6f080810dd644c49d5400d9ba200546e183651a16001c6e3817300ca03dc0068dc9007e00141788dd305ca373c1f982eb1b9a002c1c48353224e465a006c00505e2374c1728dcf07e60bac0768dcc801700141b28d0b0016372c17282f105d60a0c6e78dd31b9a37246e883f301d9002e0038dc7000a035403280d906ca342c03e800b1ba60b9c9568dcf1bb617dc066400b800a03540494007800a019408d8dcf05ce374c1718dcd05d2378417292351b9500160328007001a375c005800501b64a42005c1431b9e0d9468582850016372a002c00706ca050c032812100ea37646e3800d1bae00546e18d0b00d6372c00286eb0e22420492d85d72446058a03ac4d3090500166e3806b1b9600546e183651a1605cc0a180650242373c0ae8007001a375c07b808100ea00146ea90090bae0fec7d0406b82ba019406f91a5002a370c1b28d0b02e6050c6e7806501ee3e2437590c702be01ac6e6415f82ba001c0068dd723ca3f9a005c1431b9e001c1b28d0b0016458a0a1c00700ca047c0a18dda82bb001c1a9815d1b96) (ReplayFast.packedGroup 6 0x240a20cc6430c8203d21aec1310701053e28985b0804b00941ae814f029a370c3fe88030fa61f7437280b50832159c2218b270ece13aa20cca010ece27ba1e1c1a1056d0ef66228a33146d009620c814d029e370c3fd8fef10061b943fe87dd0fa60a941ae802507560f941de83c30c4637143a8ca3b0ace309a1e1c3c3183e15a451d43c38d0218ac6968de525a20b2c92e82350caa194c26682130786042c24a88e7104910660a7835d08320092221c6810c5634b46f292d10ca608d4026844288330eac10486cd08ae13ac7b48ac4877b22ec45f8dcb0caa3fcc168865305ce042c3a8435d829e00945bc814d1b862ee419c868120ba10643fd8fef10061b943408c350c56497432a8243876e0c2c00a414f829a371c61c4025961600940a790470ffa412c1218a2516c63c9c5f34243a08e201c3c187fb0ede3fbc3fe904b0d0a0ef46aa89392782497440e83e909b613ac0e5884720820d6c0cf88651bdd053e0a680cd947e159c615402597762ed40c88b0b0d0a053412180cd119e232c5b1884b07860f045f68767208e200c37287fd0fa618ac6968d37004a2d6a066d0470ff63fbc49c8d5509b60ef43b78685278249742758847029e0d74371835b1ed208dc47881d50199090e0c483af0d0a411c3fe87dd0486212c1db8c2f074a11ec148922b17d9212e82387fb1fde49745f642438ff63fbc3fe87dd209606241d789390ad648dc425884f0cf20a4423d890d0fca48ac55d8145208213aa0a7d0470ff60ef43b787fd20961a1444086e320820d7440e82430646157c0b7814e977730942af83ed18592ed6585814d1872370c3fe904b18562dfc48e90410aca157c5958145184632bc6194b0b829a2efc5dc8bb5142a2d548238767100615a45858bb3075a372c3118c9d17752ed65dc814d177e2ed46e68b0b0ece2d526e6cbbf0d02372c5aa88810a6a1594118830b117a2eca6e5c62b177537261da91ea9b8f2dfc7b48ac8802b1b3410480149b7708c46dd4dc58c5632726e1c69b208e1a145df4dbf9a920e12213c42720391f463e887c91d7d36ee218929a946715845194db18d4a1b02078c0e101e208324ecc69113b116262c480f49b3f367c6d6cdad0932125470a4dad9f66128470c4d9f9c363f0424d8fb4941b283454845ef8bde4e826cacd8b208208c40a28d94941b08fc53d43df87be28326cad2611b2a22f26c8cec509d5327e1da8c9e9b07455416b4545855a29ea221c54508852aee0f18e58929f05244a7414d87fa0532422c5791089005e00b8aba93d3005c4f44519802e1462514c017145118fe00b863e8c97005c32548ab802e22aa273c01709cd0de600b8378848b005c1224143802e050a1b1c01706c50d5600b83548b63005c2d84d7b802e42626b5c0171ea103a600b80e89a9f005c8b6406b802e01aa6a3c0171c6534ee00b8e669a67005c6a34d23802e490a690c0171a652f8e00b8be29a37005c70546bd802e1af21e7c017079d345e00b8d908b0f005c2c343cd802e0f3227fc01709fd22be00b88ae868b005c1a24d0b802e393a665c0171b5932f600b91329953005c9514c1d802e4a025f4c0171979261e00b92249247005c4914867802e406207ac01701e900de00b8036829b219c6544149829a05244c348f383e20fba433c8f310ce159c512486797d247441ee83db076e15f44798ccb0d9235c400b856710ce345c50a4be99a1623ce00b85850d9215f48e88d71076e0f6c1ee855f183a23cc5f48c31176e345e27f8d230b41344e27880b4983b157c2b28c1c8a8715e47aa85430ab1342e2b385651465337e00b80bf24c24e8478b8f4d037d332e2b38a3c998b11ec8fa4cb38ace28e2654cc2518522dd47b48ac0993f188c05f82dc993b1b9478e86549933157c6164c4f8afa22b600b868d0d9235441c3851d0c4e0c246a788ac988b15a42b18c1c985f0ebc798842e984307b49b542d998520b6461b493d875e24f260dc31b14f530362bc9272908b38fc33888450aa923be00b884b246e0a7c28c43c9839214d473082f5099e04241e4486383b2069c10640738236344a038ce2d0d3101be08f912c804b3d4c32940198d9a0ecc856401791de01c400b802500320e340ab856700de082443140718d2e005c0398071067e0f2c1c24bff850232a25ebc5a51e35005e1c88016975718a435c4903875e240a5c7c337076e3cba5c6c4cb08bd2dce2ba930e919b1a0c46648fd8fa6412c829881e919b18a429a48bd876a02fc453c62305bd21e6064808290831b24751437b839607da00bc01726f201ba00bc8fd119a07b400b837b108222f21bdc07300e20dec1db931e9083229c7f588070f06211c1f78231061621e2037c07100de398c420487980e601bc43c4b5b8d0a14d2583c5a31d0d16a62d185b6840b08142d44af580be3a32219c4331b7e3c947ee4433886631146dd49bd937a194a579c4990fc52aee0508d1a8aa338740ce8f28832f133c26d84d51fc5003e875800f032d06362a8818c94cf025c04e8dfc831b0cfc0c64a4b875a0e82521c6150e2d28c6264849909fa437405649d5863e0c6c4ea4a299d3630ba506c6c91df927a633d85198a32145c01b445d95120c6c55d415988ba05642e949d98d561a8c1ec8e0d1d961b02175c69b0ffa1f7429a82a70c310a5e02c8252842b0854175829693af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f4342869910061b943eb87fd20960ed431091690a0e0c7c3458ea50caa189c28784f30d0a1a643fe904b0a0e0c7c3fd8fef10061d1c5d285ab0d262dfc03f84f9051a2e1c12c93a10c0e10c422c84768a1f1a1434c88070f061ff48258d9520824df42b681451841141e56f8d5915390e4e342869910061b943eb85070726143c34588a315f62db48468c4f16e1143e2838a8f07271a1434c87fd20960ce41c98e2b1ab22c6a283c04d0cfa0ed431091690a0e1a1434c87fb1fde200c3eb87fd20962a3c5b38b710d1638d45b6856b0b56143c2b285fd1a3e2d92283c04d0cfa1884342869910061b943fe904b1ab20ed48b48be7181218ac74b92f9061648ec5f9859d017e3ae445e43938d0a1a643fe904b198904a693080f1917a01cc64f404d809a03c44a886850d32201c3c187fd209604a46ef8869063e41044798a0881e3013434286990ffa412c3e992d101e21b6c3d140f1809a0e4c34286990ffa412c3e992d10db64c44403878310061b941c7874b063e23cc32a8dcb0c4e1b243428699100e1e0c07888130c150e4e34286990ffa1f4c968804d20960e4c5b393130049013634286990ff63fbc40186e50fae0134283884d12d624ec4df868b139e376c2af89c88a0f013428386850d32201c3c188030dca1f5c3fe904b1bbe0c7c34586550c4e37846f38b5d173e1b244094de79ab236646ca8b389bc3141c3428699009a201c3c183af07de29440f686b38d6606247554ddf95b2356454c4ddd8c5e37563169190809b1a1434c87fd0fa64b4428388030dca1f740268f69063e25e432a86271bbe37546ee4ddf8d0a1a6440186e5063e195431391231229377689186d9972615945c3404d8a0e013436c80b4809b1a1434c87fd0fba1f4c98892d10ff61dbc825804d14f1376e2bc88ac935b02448a685bb1d5d1b663428699100e1e0c3fe87dd209636546ea8a988a0f1a1434c87fd20961f4c1c786d90a0e26b4012861100fe369404885bb022a44524d6c9ad1a6e2612094c1291801141e34286990ffa1f4c82586d90fba2ae46ea85069bb3159c5b34dbda09636bc4a28f2712cd36be9718d5913c1331655a89611ab22a3a559d3a11a2e01f253cce5715291b6e11e841512ce4b8c4f0404d9b1a10540264393847a41041c989608a0f1a142d286db22a2141c5b246db956613ec55846d98db22ae458f8d9916d51b6696886b794f2435c11d8afa8bdf17bc45e45df8bbe194a2c5c97f1ab22cf22a3ccc50d6d143e2af8b691ab226aa20acfeb0ff61a1419c8dae82531a1434c87fd209626b46ac8b6a809b013491785a50d0a0ce482082371b7a3d6420a81290db61b6487b850f0a8e08d491582ef052916262c585889baf11bc6d2494f988e158463441498292253c5004dd59d9216946f28dd3846210c40cd499183362d5a4bec99112fa349c0cf870e9ba32e94477c6c9247522fe33988be8bfb4bdc4774205876208121b1c0f90bf900b6016836285db133417641f9821207e21fdc10107f5332e51f8cca977719cc5dd46b380661aca61cc14d187128fe2d68a3e94cf02645334dcf80ce421a6e6c0671e3d09ce08182729a7b13b41e346c581de1b1269dc1d11a790a6623882988603124c18040ed8d0a03b21b3c49906cd0d8e00f83628ae7041c908400d83960032176c1cb0ae500260e8800883f3072c0fc421b85da086a1f1d09b1a750d961db88408337327c1f18f1681e3055473f851f140a067c0d1819b1e523874780836501e207644c34dcb93fe25e45084b5d97462d744bc8b6a918713ac69388c29b8f3edc7df846d1f8d370e01080bd00be358a5ddc67917763d52211c4231df536be2d28de50a361b7a585d15d16150f261e483e89aab201c3c188030dca0c6c7e886b89a8f3c0c5e74c9d993a29742b08a48993b158c4e8c56918a124ee4e889ad1276274a4a8c9bf0ace25424bcc62b12f12e962758b6d12762e9264ac56512ca2afc5494c4d8d461a9416b41578266055a19ac2c906692b3653f831b1569294e53f870f1569277e2b18c409227244c4ef856113c5244e2b48563159923c6529891311e1280e6268a050aca280a626c5670ad22e02622cc4514aa15945244c458ace15a46234a1b978a15a450d4c43a3a248e48914c2f98de159c5314c278c563252611c3ad0fc9307e0c280368abb062c2ae4abb8316156a528cc4d188615846324a4595762f32473ca4511ce2942529c91314a52f565e4856517a529365ea8a590aca29325eac5670ad2312a522c5670aca29125e0c05d006d285e50b8bc10ad2286250bc5670aca285a39ec66f0e792eee2bc839b0a391ad634086b4976b016c76a4b79828a4daa5adcbcb0ac22f02585c5110b612afe342833925dd2aee2af8bd48e7b19d42bc873d1819291e2b28561166d28fe224908a84f34b2c13c4a3b97c6082c1d8840a946f016402e81c094671b347ff4a258a32155209bc1370cc927be4f78acb0ad227824f7c5670aca277a486cac10aca2afa13cc27905f20b5a478c565148d212e42589028abb14642ae48e78ad2310a0c1c5110305233e2af85651599232e6fa8a96835f0cfc1e58d850c7a35240d743d787aa0f5c07a48bf8cf20dcc29f429785ae0a5c16d48bb8ad2158452748658aca2b52427c6750a723b42425cdaf26d520761ec89028c8313bc6a34443876e) (ReplayFast.packedGroup 6 0x204e7b784711ee50aae79f8e0705563d82400cf971f2a11bc6c747eb8fd6416c20342b985723a02002c03d007600123ebc10103f51e9e08f91f08e073f1c6d284731f6d17de2fb8703276236823d1cda51f8e11c47df476f8c4601ea3b2c56710011b8631486e08e073ec42368d9a8db70c7c18d8a7c8d1722ec4ef8a408be327cc2b48b2c885f06241d7842f11321464491827c8bdf1e9c2b38563171117864f1855f13c117661ec888a8b171f4c3ee93111d2a08d21e1d0e1062e08e41e1450f829a2dfa03ec8bd260a4e8403e821f0146018420f86bc8a0f02fc0c481bc897b2f4c2b38a22848309045ad4477863e389222ccdf3129d1026051809f25a90f2603889e68783062463443bb83123c621dcd14d1afd0e4e2d28de51ba64b421b2d22f046a48ac1778e8486bf0a444ac435b8c564be20f7c5791aa105de30f85d91f5d01360268177155a2ebc4d0835b162607bc275435b809a05dc4d08aad175e1a7c4038783100a1c743fe904b06b6287c0f888f302ae13aa1adc3ad009a05dc4d0869f0ffa412c2758bcf0aca052c6a38bc711860d2c0c480bf066e308c10081bc82ef013434286990ffa412c0bb896d06be0d6c4bf435f809a05dc4d8835f12aa1a1434c87fd2096270c79384ea86bf13ac4e186850d32201c3c187fd209636542b289b882ef1a1434c87fd209601340bb84eb132641020bbc1770d0a1a643fe904b009a13ac6ac858b1b322b6a0bbc04d09d60ed40bb86850d32201c3c187fd209601346ac835f0cfa188456d831f22d21d9463e435f8d0a1a643fe904b009a3564637807115b50d6e6cc84ea8343187c22484bc82ef013434286990ffa412c2758d59180901c611e8d8a809b0134038899912be1a7c3fe88070eae1e0c0bb8975062e43841ad894b03420adc11c898286b70134038899912be1a7c403878302ee25d473590e10392200c3728839106e064475286b9021237720bbc04d00e2266434f88070f06257c18f8ea51d2e13cc4d1817712960fbc2b181ed118a26720bbc31f1d2e268c1da8177133e0bce33e862122d105de5eb898282af051c0bb835080e301c402681570d3e201c3c187fd06b60bcc0f78897112a2c3418f937d1d2e052c43b83c885e70d6c34f88070f06200c3728af905e639ac35c8bab076e189c4208b5e83df1a7c403878310061d1c0f7435b8d3e201c3c188030dca29dc18d86b917563a5c1f4862715560d9455741ef862e438411c828f02ea34d20abca9f16a62c2411c869f10061d1c7618ba680e3055c34f88070f0601c4026882d10f61a7c403878310061b9418f88cd1d2e19541f48a1d06b6288a0bbc28702ed055e038804d1426159c5d4407183de188433e8071076a01348b482f30d3e201c3c183b506be0e4c05f83b91d4a4df427981ed017649840ab81bc87731a7c3fe904b154a2abc0a5855f1a520d2c5c78aa687272a8c0f98bc886bf124c2b28bd503e62a92179ca8d16c207ce18f8e9683df013417981ef03e50d6e313836485e71a7c40186e50ffa1f4c55485a50e064c4411884310bde2a8c27d8aa083e70fb452241ef8d3e1ff43ee87d30b4a2f5c381931116b208c42188565132101c60268a9f00e22eb4310867d0d3e1fec7f788030dca22e445b83b522d22ec4694862b1d2e38d417381d70ca60c842f04071953e2f5c5a9404d80e207bc02682f312f21a1434c88070f061fec3b788030dca1f5c3fe904b03e60d6c18f868b0caa25f4313835e86b7256c4ae870f033e4102179c6850d32200c37287d7129a25844bb868b211a0c644d789b30caa158c3468627181a26aa026c1ef00e2013417989790c4219f43428699100e1e0c3fd876f1fde200c37287d70ffa412c0f9835b063e1a2c32a83e907de189c1db819f2082265c4208dd086b736f44ae41f39292209c4a2882326fa07cc18f8ea502120eec1dc8dd50ca90bce4a68567135108ce6cc89fa83df07bc03889790d0a1a6440387830ff61dbc40186e50fae1ff48258233063e1a2c47986550c4e0bcc1ad91231b950d6e6ac81f306ca2962179ca0b05e64102119d04b1b5e1d2a0f7c0710d0a1a643fe904b03de4b8c6ec41ef944e35644ff4071809a1a1434c88070f061fec3b788030dca1ff4825838f03de01c44bc8233065a0d6c18f84090caa189c307835f86be0edc42089811b32265a1afce6b03e625ca1adc1910d0a1a64403878310061b94417882b12b61c3c18d86b91fd20fa4084862f0c5a0eec8c8423392f219f43428699100e1e0c3fe904b076a18841198ea522d226dc27c89bb1b2a265a119c621076a25e433e916912e101c60f786850d321ff4825896100e225dc6cc898480e307bc34286991006258441f883b0322013433e87fb1fde1b941c783b50c4245a44d98d290c563a5c71a81d70782194c1858321247613cc26691910466269403889a7117a17249d042338b3a3ca20f9c6851b161b8c140835a83df1a1434c88030dca1f5c3fe904b072625e422c81ef063e1a2c32a862703e608ca12bc8ff18563e9c2b285f0846725e48918b930abe0fb45ce41f38d0a35646cc86e316820d9459d41ef88b20e4c02686850d32201c3c187fb0ede200c37287fd209607bc4bc8a95153a1b2470f8c9483df0ce46c58d5903e6220c5298a7f03de40a435c823317560d7c317862d04ad11661c98979009a)) (q (ReplayFast.packedGroup 6 0x824359850d0aca3da42b08ad68a1b00c4120844f04120ec43598a5088b3411c3fd8fef10061b943408ad110fe21f492e8e971a5a18ac2ef436b8b4a0dac6f2444f86660f04210c03111cd0f067b489ee86c31a145e9433386661b6215ec3cb057a18f2199c2410666411c3fe87dd076213ac1b0895e86d718ac4de436189d618f414882ca8667090419983b106af1b34104845709d50cce0188dec84f3115c63742418482108436c891d04f10906120842100620ccc3b383570ece0daa199c36106a60ccc82387fd0fa608ec3ed92fb10061d1c3ab83c1063239c47368e9921ca0a3c31a880d22f2166221fc65d0fce412c7154421848200c447380310841108e11c863d052239b2210d04d14a1101e31892f887a7219456f4279966a15945a0424184f200c41998adf15162bbc56a8aaf153a10fc12092e5272d0cce19983570ece29e21abca7d0aca29fa199cacf0aca2b6213cc27900620f4c48a840706664bec1ab843f123a2e1a203cb15166a2d0434283df887e4a6a1e9cba317c223cc5a54357923a2e4a199c7cd10061a6c48e8cfe84f300c482387fd0fa60ccc13c876706ae4bea1e0c23b0eae129418c82b686af0d5c7568b8086af39041ab4279a08e1ff482582790aca225c6cc8b8a86670ccc1b5cf6906c32c042b28afe86672ce42b28b3085bb3da45014279970a36645e242278766089a120ca8b15de363454e4227871a101a0dcc4eb047a2bc2018c2790b56089c06a86211e8a090434a80310cfa0cfc1d691e30846016c16e82df053a0c2c039833301ba0d8470887b907b20cfc68c86951fda384c0dc85ed07090d8634a833f23c6016c0e08360844f0dac13c83c11cfa09e434f88030dca090434a85ab0cfa0f7c2be912323a234f4113868b120a22b2113c7b90a22089a1e0c03104f20dac2d582410cfa1a5436483c10842228a1b5c03104f216ac120867d065a0e441b5844f1cfa1ee48fa85751ada0f4c6a691fd09d2140c04885f70ea62432227c03104f2090433e85ab06d610863dc91f50aea10846b688bf0cd510868fa85751ada107c24583d309d235321e9c5f3117d0f0634f86950d920f045fa8d55148e222a1e0c69f10061b944588dda86d715b45fa84591d2e0c6c52386da86d3345c51243418d921afc90285a084f307940188c43105e47448918e8f076e13a40f69201263e2fd2138c27104f1091607f8a3083cb07941f683af04820cfc2b6869f0ff63fbc3fe87dd02c218e422c422786e214fa0f2cc4511e2151c34540638c6229c2018c1e512ea018c0f287a7048200c434a85ab0cfa0824366833f068219ea018c24100c64b3430780311c8618f20f2c0630482089c2d582450c420ec419480d524420b74051836910364b6c6a7833f03c90916122822686d3018c1858361988a3a5c52642278cfa42f4031824122520e5c40d85fa80c7089c12080630b5619f41b0862107620b7c06a805b089e10846b7436180c6091633e82410b5609121a0c5230b4108be1a0822e848b0cfc3dc81ae844f09041e580148063007c0188da30489018e1208063003200541b5836916e6090400a83d3076e15b46a58160841705ac5b9406384820d841e081550d56188436683cb214e102c063820b0c1e1744048866f00c6089c12243c186c2183c2ea4361848219f481b83c1003200541b0836b0cca2ed48f143c1848243042fd4241878225f412043c18d0a1a6440186e5129a0134104886b078215f474788ad105d0f064a6804d04121b34342869912fa14341d987fd209641040a2856d0376115c6f98c470ac20f02286c3b309d6143422b8561170d25f64a6804d04120ecc359488b91162cb24bac62112e925e622b8b7e92eb19f4519494d942e0134501868506721a6c3fe904b0d9a25d44a6856913de38ac9758b2c929b25d402686cd0d0a1a6c3fe904b0cfa27844a683b125cd25d6342869b0ffa412c5018339009a3c9c33e856513de38ac85e89f092bf1b3431588f7871a23da4aad0710fc125463498d20929f2b542b08ae8929b28144f98d99143123ce11c884684e34b2c1388d82916f36fc9a1476ba11a30122e8c60f0ba119360ea864c8bf723c452689ef04c63112219d1190bf610cc0a6445d91e611721c2c6910ed622dc1c24215a0c642c410a4949873a1b0a0dcce1303720e7436042bd857a0052479c31f11e51df6158877d1cd51f463e892d0927711240bb48ff84f639d219ac059066923ce18c8b208bc317842b1856715ad230e18c8534905337e441448bb8a22357a21ccc7b0ace29ba16cc43905b122e627486be916f145429b90c90d851a2e21a868a8feb00fc3fa416198ce157c0b0458b8ca613cc2c548a38d3e1e946aa8895912a159c2b18b36912f2f342b28bc4912b27cc2af89f49117157c597488381de0a8c44145a9886216a2441c3a103c60e9a413c43b10551d8e3b188271a7121ee0af8460906f359441b8f20909b03cc6b0483b907618ac63a483f804200d405289e9091920ee63c8c7c907318ac63f4439907210e463847658eca31ac2b18a56887310e421e8c58907310ec21e8c48906f11bc79145e58c52309a1aac69306aa181a29dc5e50a751d8e3b1817502e638e2417d12309c6310a416c53b0c09053e698814f006d20ae7998db302e63ba2413cd731aa5204e4098d7e90474abc7a480f91c35) (ReplayFast.packedGroup 6 0x1be41aa8dcf0102106c1fc8e6502d619921aac1191afe044c703811d1e1e047c7b180d90fe61d4c2e480610a0e00cc1aa860c8a0f11442308493092332847324449823e3d8c17481191afe044c703803b012e047478780f701c2036466e841d204614a429885251eea3b1c20d84db0396373c12e87530246088c2fd44159afe3dcc4098473200e3db21fccf0f1afe106c0ba917d1cc90e0e66086ac8127169405f908909e6024a0bfc31704721ff44038757209605fc15b432986a6013212fc0b905bd05fe1a883170f061d240bf418184720c5c3f387e90fde1d5c82587450f060adc1a8817f851e39ac87081750392097a0a4c149136a28d40a38b74826719f4310923a81d322bc1c140d580ea45da037c17f01aa4c1464f80f3076a0ca48f580a121f6092c930813304922acc03781811a460c942248f17017e1244074902d0c0e183c51f40d583020ca493083b523d604cc050867d01aa0c942248f17073e4c9a06ac32924c20ed48f5813301420fe47398d230b5e03521fcc3b50652141a0c0c32924c20ed48f58133014219f433886730cde347c0c08ccb0b62183a0c0c32924c20ed48f5813301420c9405f849107f2060444943f98cde347c339832924c20ed48f5813302fe327c982824915661b648ee43298cfa0ed42ce916482ff082420a886b049609241fc85c90b8219f478b83b523d64e8426e860f02fe4c141cf814e82ff0ca40bf4415917a142420a45af889214fe14f8036882b49841da91eb026602fc310818908291426310867d23c10fe643583b50c4216bc51f8641106200742ea85090d7a0fe429f4831947e0ed4320883124c204cc8f54831947e092c2d786210cfa20c435e48e791ce23c2479c29f0169239e1f688e691e329ac2b38c7691cf32242af8c7688c704048c8423f847e4c4c231437986f2093a465c5c908990c1e2f6830725750a6e209849b05363b3405547bd8d062c1c3de463b813647022edc63b090111968d684651f72176c7b648c38a9634ea45fc24f19ae22b64568a9a917328dc12648ad915a2e847018b04915b2bb45d08b48914724ec0184899876619f4979489783d63072449c29d053e39cc27f8ab2911b08c4113488b809a383c4ac4883867e292a21fc8c3087e3a72345ce0d07b236c233dc68b15720c6458f448384960f8a192c24b049200da002c005010504fe33d8223027e35aa043c101010d0a06036809d09a242aa083c107055a45640f88324842308442418281207121fe0e081bd02663d722bac57521ae2dac11c8b1e88c7118c506487d8d9a4912432c7cd1dbe0b32169c059111a3eac16985928bc7128480985e2905f03f427047db8c4a4a223e6c4c9092a203226bc7110f1a135c6da83308f4f01040418fdb02023c523bed19f11fd1d0618c831f12ed1b6e18b877c81e703cc89046d985f6292a362c9450ace259a35bc883031e37ea1aece171a2a11bc70a415f9cf234ac2378e7682a3057c0a888af06b91ace7b784d71ee91a2e18f831b150519ae4ad831b12c108be14f822e8cbb4b2c6bb83a08c8f22bc51446418b5e00dc1258cca8bf7018401b45f18b9a173c0308a288bbf18c464b45d1865a18447a74463847a08ec57e409388c6024c6a045b38c561f4211fc4eb047a08fa2ccc8cb1bea08ec581423f89d608fc543457f8afe16621bbc52706ed16664ad823d12e5162e3158c3a8b1310f45c045818aee360444c457f847e3ada2bac5b50d6d157631584ea805f18ac2c5401b803600bc2298ee48a8f3a2c83e80f48a7f02fc1da926108b206f2291c3c9009914360c283a68a03050c45c44bd8d960ecc1e88ed90a0238fc32086c088b304cc332444f879e18fa20acd5d0cca358a1e4c071079216d420a86cd0c224004210c38d19e9105605a80708793089c118888107910f3e01a8d2e8793089c1188d90878338140b683471e590de68cf8eb886670f3c1d34219a1e608640dd4267849e089a038c04d07560f04366807107a22114726826706f201c620a8333079201c45e98eb515bd105636683ab078210541e888451c9a099c20a8379908a0de4199441586660f24038841509790cce0388421172621142f7426784ce38fc36285810afe0cca210c0710ace0ff450843c989d63da43a74071a08e0f2403883b110060f043118dc487bf0a7407a43c989d60f242b38f6915b50f2650f84eb208e1ff482583c880e3411c3fd8fef10061b943fe87dd0fa61a041f283df00e21694968862b1a5a3a5c92e8ed30ca6042c0eb8213099a3dfc4128d37112501c61ef90470ffa412c2758b1300e22a1a1efd0470ffa1f4c3b384eb0b4a4b44175c6810c560baa1e9c10b20210f061e083d316ae1a1416e82311ffa169427543d38ad20f044fe868505ba08c41ef8a0486cb11ec1b243978be215942b389f086f3247444a4327876a337a114c285045108be2d9822e8483038c2ae42298996191a0aec19102b9089e11490c104520f4411482dd04821b2c1138329064e425c1bc8589058d0de611482dd04821b2c113832706f21a3c70043798e8208a2120c22905ba09041e883b30d96089c9669129072e1a341c6837885bb27bc16e8420866728ec07a4241a24608a611483d306663da42864229a08e1ff43e9833304820a941f2850d089e116411e92d1045226e40a58c46889f0ccc22782410762))) (q (q (ReplayFast.packedGroup 6 0x1e343d982c309fa19442078493110e3de2137c10f1e1e072c0888f6300da02147b984cd020e03dc0708cdd04de13f432884931eee3de41bb8f6109c20c0c85482c286ef4c7444385dd0bd220fa181c0e108220b3671d8f6c8587041c0428f73099a117a137c10f1e1e01b40428f73099a041c3d787ab215209bc367800c84df04447b1810d1afe02147b980e119ba0b9c17482e31ed63de47b082cd0916212498e840f107e0b0c3f686bb0bae09ba166c1111ec60b8c7b082e91ef204346bf808506063dca001c0851ee63dd42668003059a3dc421283771c0e04340888d7f1ec60ba417184751ef23d843d788870dde0c0e05b84b106063db43a9824686ef3dd400182cd1ee202147b984cd08921bec38086ef0f6611d47b1811b022e0ddc6bf44499eea000c1668f71084a03642248d7f022e04547b18f0f05d20b8c7bc8f61110e124c816874d19423cfc7328fad043e2f02224c2cd1ee202147b984cd09223d8c08d84488923109408382e908ea3de43d788870dde124c379830d0fc511261668f7101a202147b984cd020e03dc1bb86eb0dea1f0c3d990828827065477c437780ee041c1bb42cd810a3dcc266810708921ebc3d686ef0f121e7c37c82cd1ec6044408d81171c0e35fc1bbc5af0e0d0b3608380851ee6337417382e905c63dac7bc8f610826381c24c874d1e7e087c1668f6d04fe018429d8d7f022a15cc2488f0e859b0b342a583768ae7038406c841d006e11ac81185f50c4914ee3f986f2882704346bf8f771ef2041c0428f7304fe3db40208495048e104c38b8445050e1f42224c107010a3dcc07b84fd093212547038f6d02223d8c1748448800702147b98f75099a0474703810d0222043c6bf8f630006194423a8f791eee3dc413f87cd1ed9000e6bf8f0f010a3dcc08380f70b5e000a23ac107010a3dcc07b84fd092611d2001c0670f5e1eac377800d0006020a23ad00d010a3dcc66e86511ef23ddc2f5931d1176193a08ec0851ee63dd4266810701ee025c2988ec700d2075408e44499ef209fc7bb44159afe00ec0338f63012e02147b984cd020e03dc24c824509fa0aa43d58f61138e01d477c839d1ed504763ce80d70f56150427e8493093204721e3c27f05db3d8c3288f78820f041c7bb411da01a3dc2083c3c7010a3dcc070811d04fe17ac2988529082a496c7638f75022e043408a8dad08ea01a47b18e071e1e041c37b87c3001a0bb417186af229e3d8208ec3c701ee038466e8f7908923dd42b98f6d200e107429d85311d8e01a40ea811d0baa3d8c088811b1c0e3c3c20d86411cca017c2fd4641833a41e437f45fb81b20d122eacf790b6302143288f72823b02147b984cf01ee045c0868f631c0e0ba404b8a6d023915ce0428f7308e635fc08b85078ca23d8a224c529078f021418bcf7310263dbc236825da67a3db209ec0851ee6038424984991c763dc208ec055020e124c24c92511ee1041e3a690c51e7d021607b811f022604647b18e071afe00ec042811d02d2020c3f08f3f0fe6041c8ea9302820f041c7bc811f1ec604646bf81131c0e021408e87e10fe6038406f83c6823b02140838f790232047478781131c0e047c7b180f701c2037c37586ed0dde1be409e844904ba39942c68317078e3dda18bcd7f00ce00ec04b93030d66017c2b9882f1eee3dac7b083171e7e141c8ac4317919617242498251054a02b2116c3031ec104f611683171ee204f40914317823e04640838f79010a08b421282c11086258a09ec11d1e1e112407b811f1ec6044c70381191afe021437887310dd6019c09e82e705c63dac7b0831703ea141e0ca8377873a3be218bc11f062a3d8a12ec6f10e6206740fb422d9ede041c7bc822d0b1a1aca116c6eb0f1a117c8d68f3b081e3db47b884a9110d021608c8d7f00ce044c703803b012e0474787811f1ec6037406c8cdd083605d41fc8e65026214c429685270a663dbc3598f750396097404286eb0dde1e342b9882f235a117c7b58f611eda103c1bb822d00be00da12ec1191afe0474787841b02ea3994298813102d71994981408580ce046408f80f701b202143a9863f081e0c4c83f4107823235fc0898e070076047407b816b020e3dd412e9303062e020c26cc52d08350c5e12e8f6f09b2041c7ba811f1ec60ba408c8d7f00ce044c7038097023a3c3c07b86eb0a0e1e740e28ef884bb041c091c5291ee9041e0b5811f1ec60ba431381191afe019c0898e070076025c08e8f0f01ee136c0e58ce70e0a1e7485486ef0df21cac23293030b62373c0838e65033a32d418b81f4820f047478781cb0226381c04b81191afe136c07b811f1ec60ba40b58f6d00ce339c37786272152119498185b1020e036466e805d0a623b1c292852f04ba088c0918037084a3dc490582a520ad16c608c811d0b5f14c420d44659afe1c1c20d853108ca3dba283c6ed0df21bac0b58f6d023e3d8c17481191afe019c0898e070076025c08e8f0f01ee141c2b9879d1ed6071c76385af09363dc4651819106c614222d7c0ad055214261ce8f608a0f136426a8f6f23023dc2083c0971afe019c3ce875d0e0a1be401d8f630ea63cfc0838dce82d70474787816b0893072c0e38f7506ab14b4763416b88923dbc26c811f1ec60ba431381191afe019c0898e070076025c08e8f0f01ee037467387050dde) (ReplayFast.packedGroup 6 0x4f47b6410f810a3dcc0078f75015a3c3c266810701ee010c0ce84131eda04f476780aa815b003c7ba80e101ba037c4c3811b1c0e3d8c0878e65023a1c8c05682991df207440cc812702f502b608e86fb01ba037c07089871c0e04546bf803b00a202147b980f723e62bcc0568f6d1ee2124c244411d821e399406e80df01c2261c70381151afe003c7ba810721521bbc38381711d8e14c47b78f3b04dd043e06e80df01c2261c70381151afe00ec08d8051001e3dd400186730cf2041c0428f7301b2337409a826b1df20744087811d044218fc207813b1086094c12685b50b920a947b684a123e61e2c222413b8006037406f80e1130e381c04b81151afe00ec08d8f63010a3dcc0078f75099a041c41182e705c63dac1cc8f60823b037406f80e1130e381c04b81151afe00ec08d8f63010a3dcc0078f75099a041c07b87531e7e1bcc41182ad0dda0ba437c8f7915e602b423a8f70821f046c7b180dd01be03844c38e07022a35fc08380851ee6017402f87531e7e3db437982ad21ce47ca028c00f000619e42a08557010a3dcc0078f75099a000c06e839b1ed60e7c19f81d71ec20144703810d0222043c6bf8f631e1e1c9c1f3873107f21f5a028c00307363dac1cf873f1ec2003c7ba81d7010a3dcc26680f700a23d8c08d81171e1e35fc033811d241e11247b74051800604ec0c8839f1ec2026c1cd8f6b0e7e003c7ba81d706160aa409f8d7f022a3c3c0ce8e6500a240ba09fc0851ee6003c7ba84cd000619dc3398679020e03dc66e807700ce00ec95787cb21461d4c7b884a1027e3db2166c5311d8d04ee09d8f0f023604541668e07001e3dd418680d1023a10547b7826f84de3dc2186c0f7010a3dcc083800f1eea13341668e0702763c3c08a8d7f02363d8c2b7803b0f8e1f1437786f90de60c64054413b810a3dcc0078f75099a000c07b80dd03da072c1868f6b02763b1c2b787c70ef6425439986ff03ee39942dd841a882712847678cc2861b003c7ba81cb010a3dcc0f682cd1c0e03dc18681f703f20f9c7b181171afe106c29884651edd0c360078f75039602147b984cd0e561f0c2b886af0d6247f47bc42cd810a3dcc0078f75099a000c06e8111021e3d8c78781cb038e04ec7b583e703f21cac3e1856e827704ec1b8816c838f02147b9800f1eea043c78781111ec604346bf810701ee0384763841b07ea1cbc39586ef09ae1e9c0e38f6f0ca23db480385eb1ef10a6600186770ce619e466e82a90599003e0428f73001e3db414c84131afe3f6c375878d0e2a0c3214cc29908270c340078f6d021a104c70342998a5a003c7b680851ee635fc2948f6f0e2a1e3c37c804108220a6407080dd01be106c4c38e07094215ca007c0851ee6003c265830d8a523dba166d07b1ec1071e6bf81070e0e021c70381111085003e00180851ee60b34294852d1ede3b1c186800f1afe33bc80f917b07363be2007c30d1ede041c07b80e101be045c08a8f631e1e071c00782e924da3de2186d33d000635fc0b88e65026a1992166cf6b01b2038406f82cd1e1e32a47b182e7061a381c08a8d7f0076019c04b8003020e03dc294852d1ede3b1c0e9800f0e1a3d240b887970ea6399479d8221026a35ac7b842cd859a149699e8d7e859b02141668f72861b02147b9810d021e35fc78782cd8a520b347b7426d89923dc2122c26d1df1000e1228f6f061a381c0018f6d082702147b984cb0942041c07b852509f9000e99e82451ede000c20985af8b223c3a248c4910df515ce06c80e101be32a47b183190fc514963d78491a1521c52213cf631e7e0c0c873874c882735fc04282cd1ee50dde77c8f8f1ee10c360428f73000609147b7810d1afe043c78782cd8a5a0fec76342458a52000a075c52f0a4a109a001c0851ee63dd4266810700063dbc0758e0706ee3c3c08a811b1afe3d8c01d826f1ee2126420a8245061a33e2137c1151afe00ec08d8f6304de02147b984cd020e03dc16684fd19f21eb43a986f90fc60a94154822c859b02147b980e1092612841664377812e01b40428f73099a041c07b80e106ee00343d584fd0926126425082cd1ee10dde13780851ee6133408384651afe045c7b182e705c63dac7b083770f5e1eb485486f908263cec7b84413810a3dcc07b80df08ea1d3479f9231054a0e7420980ae88eb124c2508887083e3db21bbc107010a3dcc07b80e119ba13f424984991eee0ddc7b84465839602147b984cd020e03dc07084490f5e1f1c27e8493093212847b88f6d1f861222224c07703da041c0428f7321521bbc383841b02ea39940988715058719947b6426f80da02147b984cd020e03dc7bc85b11ec6046c787826f1ee2105c24c84fd13821ebc3d682c30f3e176a137cf790b623d8c08b811b00da09bc2d88f6302363c3c0e580851ee6133408380f701c218cc31b85e31eda0b0c3d787c709fa15c4249854109110b0e08390a9235109be6bf8f0f0396025c0428f73099a041c07b800d21561bac3d590a90e0e13f40ba84931cca119402f925081d7000c7b78f7504de3dd47b88417021e3c3c0e581111ec601b40428f73099a041c07b82c31ec203ac27042c39ee2044408680851ee6037c1618303057e48c2181cd7f0ea61fd479f42c3882e02147b984cd020e4e0a137c1111ec602147b984cd020e03dc13786eb0dea)) (q (ReplayFast.packedGroup 6 0x39940b882cc8013381c0018f0f0012076477c8033003a3b1c6bf81711cca04ac0ee8f6b0152038c007806901fe05540c881ff19e601cc7b04033815a0972004c0ad1eda02a400e8ec71c0e000c7878001267a35fc0b88e6500be4714019820d10c606440d985911df23dd409580091ee2107c685403380063c3c0568f6d01520074763933d1afe05c473291c500be05040ad401d8a62381c0018f0f03b6035c8be8e650086381477c8199015205b400e84f300023dbc0198f711ff60234409403380063c3c0ed8e0502da00cc00e800101ba0f04325820c81bb076c0b6802b05f60fdc5f4884d0d1e1b2428040d79c0e02b47b680a901ae03740c88e65008603fc04b84f300063c3c00091f91afe019c298852d1ede204c7ba86b31ff63dc4052841f01de47147b580e903ae1cfc030879d05564a1a077c69701de0e7441040ef875e06fa06ec0031e1e076c0008e31041903666bf803b00be13cc20f841d1ee23dbc40990672055035e05680c31ed902a600080ad1eda47e427980d91d8e02a4057c531102502a606b81911c0e00040568f6d23f235fc01d8f6301523cfc3a9915921ce46d2054c0d70322381c00080ad1eda47e46bf803b1ec603fc03080af1ee2107c077853b0dda1be41b180dd015103be03085c9049e11446869304815f035c0c88e07000202b47b691f91afe3d8c07f849909924a3405786fb0ca2210c8548f790b9209fc3068f6f0bae447206cc0d7032200040568f6d23f235fc0018f0f02e239940d980d91eed03767b082a521d903661e38d7f1c0e13cc7b7881301b21184306841f0bae0d9c7b840d99ec6381c2e485c51e7e1d4c16f854481af00040568f6d23f235fc7b18e0709e619447bc8f7704fe3dbc40980d71d8e05c4732815310f6124c2e4842681af030c0a48e64818704c433240af807633e2056c001015a11cc0488d7e815b381c0018f0f010a02b405780e5238a425c86f40af80063c3c0078d7f094202bc15291f30e021ecc40640af80063c3c8e28f6b001e35fc03380ff012e0004057819119861bdc3c2832f22220b8417b82fd0f3a01d47b08f7903a6073c7ba8a431d8e3be47b88139031a3812057c0031e1e47147b5800f1afe019c25080ff012e000440687ad0f561e7c19782e105ee0bf43ce80751ec23de40e981cf1eea290c7638ef919463dc2056c0851afe381c7b180af0f1202146bf8f631c0e02bc250843109e602b405284bf11d502be25086fb0fc61d3432882a505523cfc1168f78815b3d8c6bf84a1008e42a437786f30a761d4c0568e65015e1c547b78cdd0ca23de4160840f0a2614bc22285b5089d02be01986511ef20b0438a8f6e815b05c476387150a623dba042c0010121003e26784cd1ef2346c7ba40038002000c6bf800f1d8e05bc8878e6480cb0004046400f800635fc0078f7300a300048fc8f6d0a62431403c8f6f229a3cfc7b18e07055a04b2007c0031eca35fa006d14d1c0d000e0f68077083614c4006807703da13640ba8e6508360194028815503ce06440778f75039604c4080866500ee4c0c7b68f6b1df21acc7b7806719ba149c299800f1c0e000c960860080a3019403b81ed09b205d4732841b026201447548e0680a33be43598f6f1eea072c0808195007604c404c8067000219940088f6d235a0a6c3c790a900a23dc2032c07703da1364359800d1eea072c0ba8e65083604c40808067000202840f08e0508fe01947038097010a06446a4839d0a820f5c7b080d70ade0bbc3da8f790f62459c2748f7310263dc424c84fc80cb02840d6806507ae4c8406140859ede04c401d80851ee219940088f6d1e76126c90f4085812e07840988067000219940088f6d235a1e3c85480518df242ac66182e11af63dca006c33f0019011685491ac802304c433280770a624c0a006c00d1c0e01dc0f684d91eea072c0ba8e65083604c408083f922fe381429880ef1df23dbc359819502d60b0c007cf6b0076025c0338001235a1e3c85486f9215602a417382a5065e3d8a006c07703da13647ba81cb02ea399420d81310202019c02b804503ce078477c8531205e1acc7b780991ed603bc02b809f0322000c1158037081e003422f90a921560b9c7b182bb054500364099303096e3e12001cf6f01323d8439f8cf3241e1c2c0098011215243dc652845f054a204c5e193028003036406e80030ce602b478780011c0e04346bf800d0322003c0ba83f91cca015c0a8400f8002381c0868d7f02223d8c0078f75015a3c3c0428f73020e03dc05780511ec102be03381cb099a1c9c27087310dde07ec18f808680a30004703810d1afe019c0888f63001e3dd40568f0f039602147b984cd000619dc339867901ee337483d83991df23dac04c83e71f1500360008e0702223d8c0868d7f001e3dd40568f0f039602147b984cd020e03dc006872f0e621bbc3938f611eee01443d38fa301063db479f80390b920afc128405180060004703810d015a0374022c33f07f100360008e07038e04447b1810d001e3dd40568f0f039602147b9800301ee03740fc81f707ce3dac1b883f88003003c7ba80ad1e1e02147b984cd020e03dc04b811b09fa1eb43d587b10df21cc402881f901560004022803b001a3cfc6bf915b1ec60c3c0574051821e39940568f0f00a203740c881950489046e0428f730942) (q (ReplayFast.packedGroup 6 0x1bac7ed83b8809f01047b980051e1e004c7b6800f1cca013c294852d1ede3b1c265846d235a015681086fe809f001478780411ee604240098f6d00063dd40e5805503ee06440278d7f1fb6005c3754055802e1caa002c59b1ee6004c7b68003002e1bac7ed80051afd005e0098f6d0f1a1c4438a80551edd00160068085014e025c0078e65000600046bf80f900be066477c800509ca10942948531002e3dd476382e1024a075483984db1ef20b047bb40059afe004c7b6800f1cca000c7b79303000a1bac3c68711235a034c35984f506a9017e2cd803a8027494c0098e06808f4124041403b9ee603fc0078e650086000c0238d7f00763dc424c928d011a1bec409909500ab14a40198f748077004c01d4047a67a00ee7b98f6d000632b46bf804700763dba023c491198500ee07f800f1cca010c2948f7500661c4c37c8cc301563db42498055233100ce0078e65000614c40194013801e39940018013008e14a42988f751d8e075427a901f0de21c1c292401380263dcc25480408027149407f805f1ede132c0078e650086000c67780830e4a1bac376878d0df2117c00980651d8e14b47ba803b1e1e01ac77c81d103324cc405585410926123a01dc00f1cca067401d406b9ede017c07f8003001e3994021808309961bac3c6845f0026019476381e10a5a3dd40368097014a000403984e901ea01ac17080751ed501ce7b78003001e399402180ff01061bac03680971ef201cc7b582f500e901ce8e2850680cb000c677901f014a003c732800107f63f7c1988f0f1ed63dd40a1886705f60bb202fc4f3267a204a023c52900023dd402f91f9008d017e000805f201a150403282611ee501960078e6500061334298864d1d8d017e2728001092612a42588f731c0e03fc26680571d8e47e40574057812e003c7328003000204940ea907309ea0b8438980170df2328478740479afe14a40078e65007a000c77c8047092612a42588f73015e381c07f8ec7033201cc0554047a47e4032022c00f1cca1bfc38986f9093a3282020c4dd0002140a019cf411d8d00467ed910b0f99003e0aa80030322003c7038057036206b47878ef9038a00447b680331ee604240fb872f0dde3f6c0328d7e806700447b6800f1c0e06c478781ad1df207140db81910006000466e90d91afe010408081f70e5e1bbc041930309be140c25c8cc88023003c70381b11e1e06b477c81c5036e015c0c88001002212dc94e803320aa35fa019c00319ba04040fb872f0e621bbc0198f3f02d23d8c43a8cc880672f0c25b8cdd225e0afc1698f631ec21acc3934011801e381c0d88f0f035a3be40e280990322000c7b9810903ee1cbc39986ef0f6600447b7806d099646442dd8d7f1026021c7d1803306263cfc19a8f628023000400891f91afd00460078e0703623c3c0d68ef9038a000c0c88f73021207dc39987b30e5e1bbc03b8011010e3e8c79f8033066a47544214033892612c413684fc802301dc20e800f1c0e06c478781ad1df2071400181911ee604240fb8731036e015c04f80471eee163c2308efb0fe201148f58033006d003e0078f6d0022116477c403b81f2000c383807b0de23dd4398837a8023004478785bb1afe00ec07c800f1eda064400183430e5a1be405584930851011e2d08529102500462dd8d7f0076003c7b6805f0322000c0d38ef900223b1c2cd8f7301b202bc1ff808c8023000c0e680110b2a3dd48bd87130e423e442a0854b20063dc2008c12b039a000c88f8f731afe00ec07c86f7251a02ac7b8849324a1003e00880f901f6003c6bf401180020044763910f008e10c40c88003000235fc6568f730b363c3c1fa872f0e5a1bbc37c870701564c0c249929c8023064400180010a5a3dd40448d7f195a3dcc2cd8f0f039607dc39786ef00221c1a046c70701f2473203dc109000600ec38386ed0de21be439880ab251a0d0c249837680e748648bd404599ba16fc297862480671bc437e810100ce0264249800300023cfc016871b02d209fc7038f631ef212dc929832f032e0b848a54009855a2552001c0031e1e002400ec59b1ee5003e85b8f0e801300740078f6f0996002427980031e1e000466e808d041a01cc019881301920114000801d00063c3c046820d0066032406886cd07ca33740048073001e3dbc152807b233e0b3c7b187530ec20c0a046c009229a000c78781db1d8e00746bf817102aa3992019c01d001e3dbc265800909e6000c787800119ba080c0398d7f102604140198045818e36dc249805b09fa3db402287ae8067337400080031e1e002400e820300e635fc08286cd07ca003c7b784cb00da467c03d8f3f058a0b3c0194073809e1dbc39c40339ec61d4c7bd8f60803b00240018f0f003a35fc08281a91df206d40078f6f099601b40008cdd0b2216747ba86ad03a200cc7b6805b227612ec93180c506063d8c16286ef09c23d82019c00900063c3c0d48ef90362399400e8d7f0b223dd40e8859d02e23b1c0ed803d001e13cc409812701323dbc01980731ee2152c432407380063c3c0048cdd036a1ab400e8d7f020a06c473281a91df2049c0c8800f1ede132c03684b310aa1df47b0875319e647147b54033882204142658f4919f237341708495271a261c7b884e90c663de200ed14d0011003e004914d1afe00240018f0f23d2) (ReplayFast.packedGroup 6 0x1b2c98b4049932a012c34f88070f062614024895c8097262c02585651311012e4c58997132a0044340898f0d32200c37284eb0c56012c404404f809e2622009cd550d3d00464ca8523002234fc4cb4011932a13ac2d285230026411c3fe87fb0fba3fbc315801080272654340801312e5013e2b2898a809701bc4b986b9130a0ecc44c8357132d012697690b8808f0f341eb804c808b0cfc45b40438d2e382200bc57f002d01061d682df189a02f429f403d8c56188c049403b837a09f4089804a8067453443f401d8c3e19f40378a33009a0cfc76d8902802713ac6dc895c80231ad430c83b70522220a007c24f001e004c008801d123a174418d8319151d0076007801300220074127832d07223d1c18f888115f500764408a748023004c007857500220c6c34f87fd0fa608fc7e4401792f6263c11c896a802719ec008c32d072218447cd400f88ba093c45685d0801b15e460683090a39001672d8e6f050e34aa001c6310c562bc2000c0471eea00047b680851afe00440068f0f000600cc80f86f11fb60072000c00f1cca02146bf80670022003478780051ee2027400180011eee09fc7bc84d500263dcc08285290a623dd47638033024a075438990951c9243f431d86f905c20ba47b58f611ec60fdc19582a505762bcc70340138022000426f850319ba000400880131c0e00147b88f7704fe3de426a800d1e1e003c7328493096a005c763853d0a723dd42aa859f00763be40d58d488077049c0cc88c2802f000400880131c0e137c0028f711eee09fc7bc84d5009e02146bf80f9001e399401e800303aa015c27a8ef90e2606647f04013896e4a72008c017062e00440068f0f032200ec7038f730026010c0828040808700147b88f6f1e761e5c37a8011001a3c3c0c8803b1c0e004c0078e65000633ec020c08b1afd004600b8f730026014400b8f73000a3dc47b784d11afe204c0068f0f000a3dc40078e65000600f4082801101063db437a87b309fa124c24c86451c0d004e0208013001e39947638125000a3dc47b7841709a201b40068f0f013a0114389879f0df21c642408541008e3dd42a58ef9009206440d48e07008602ac07e80b10da63d8c152820f0526390c7b04049801a3c3c0ec9017031d011e00685ae808b00147b88f6f1d8e004c20b84d10082003c732812500da02740018001066245ec7ef8f751df23dac84f8f3f0092011424087a10daa084c2844045800202844338005073a4c02020cec71ede00147b8800f1cca000c6bf803d008a010479d4045801a3c3c2cd881280831e4c3cb901f0dea21e427a40139d8e004c7b98017801a166c7874013892600147b8800d1e1e000424c84951c0e3db402d8645258a116c0c88ef9002604148b58d7e802707340078e65024a3dbc0068f0f000a3dc40098713212a1c84140817d05c2152c7ba81df130e13bc7bc82e905de3d8c15d8f60802707340078e65000613d2006c00d0082381c00980670771004e009800d1ee604240028f7109a6072c04e800f1cca000c02290ab0e0a4644857819103263be402a800d002e3db47b98109000a3dc400984d3039602740078e650006107402393671d8d011e000800d0082381c00b8f6d00b60304152809f0272352401b83e3073a083c14a8f60808b011476380470a62015600680411c0e3dbc02a914d102501560028f71082e42a40068b8d1ee5011e00680411c0e005c7b6805b013e004c7b98109039615ac002800f1cca000c000872f03ee07ec0c88193062a030477c8f6305760b2409c8d4906d24d1c2aa404585c200340098f730212072c0018001008a3d8c02390950e5e440a023c00f0dfe3992022c00f1cca0494009800d1ee604240e58003062a07ec39790950661005e00680411c0e3dcc0028f71000600441dc400d80aa3db400980051ee2003c732800d1c0e126c65086fb0df2425402380331edd003602a800d1ede005c8a69302801b00340028f710026134c0e5809d0a6200cc763901f00d201148a54017801a004c0e580051ee2005c85a8280809712e40979254808f00340028f710026134c0e5809d00da005c382404582020ee2006c0cb001e399402a8f6d009600147b88003001a3b1c0228d7f0a623dbc9818046808b0034763804500f23d8a022c00105ce0b8c1748f6b1ec23de40519166801b00147b8800f1cca1bfc02f8d7f008a003202fd01f0de2425439780cb05c2003c73280130396000c040806503f5015600981cb001e3994001805500d63b1c37f9095203e1cbc378807b05c2032c0fa83e520aa35fc02f808080d741540358ef900e601ee0028f7120aa35fc03380550026134c0e5809d0006118a039c1e10142000417080f509c63de417a82ef0a123daa035cd7f0202003c732806700aa00147b8801309a6072c04e80030a96275c36e87250e3e452c39582e103ea01961f2805f862247747b14055801e39940c8819d0da2381a009cf750a52004c0278041001a204a027c58d1ee9004e0098f748083003c732819d0075005e07d81010772381a009c5291ede00147b8800f1cca14b479d80551d8d0016002804f0245001600b8e07000a3c3c0078e65033a00ec0098f6d0096000c02084931eca35fc981808c809f001478781cb002e381c0078e6501f6000c29886411d8d005e02784ad1ee6004c7b68003002e))))) (q (q (q (ReplayFast.packedGroup 6 0x24408a81191f8e453470e8fbf099616ec99e8e7f1f6e371c2a8804e812f137c075409594de18ac539408d811a272c2af89c4811b0fb44ab85671389021e06c87fd0f52021c0468095121e027404b88fb087613e42534095810e025406a408d810e03540468095813248ba046c0d501ae0f94026808d1a7e2502046c0d501ae026c82387fd012e1d5c48b889d075a023443780e9124e157c48c408d8ace2462043c087126203cc04a88c101aa021c06b808d12821a0406d8535063e222204ac0d5010e24c4018890f01ae0f94026808d1282411c3fe833f0eae19f404a86950b56037444e824b049227a42b08926810f035404380999a8a1f7a043c08d01aa035c04e80970136038c49a861d0cb61984448869b0ffa201c3ab904b0f06245c45088b506964df41a4819f0462021c439408d813219f404688c101b21ff43ab80d501ae025c04d891712b2227441e88ee8133023446080d501362564498408d81b21ff406a80d707ca0134046893107b203ba046c0d501ae0f9402680f9067e346404c833f1c22033c352808c8133035406b83e5009a0cfc68c85050f82026404e80c70ad6153c2a680ef124d031e06a80d707ca031c02640f981aa035c1f283d9009903be3ee923d0c4e210206bc0d50d3e035c07787fd01f203ec06a83c9126242fc07c40fb876203541e487dd013a026c30d8e5d247a230431380ff126a1b3497440f981aa0f243fe87dd013a026c07c861b1cba48f4460862701f603fc49a40fb8fba48f4313809b1cba230404e861b209603ec08280ff116a22446cc88c8820b228444d88990ace216207dc0d5006208c43ee923d0c4e026c72e88c1013a186c07d88a101ff1b2c3fb40fb8eae025c04d82b481f303541e487fd0eae025c04d8931113a0ad4118803101e724642af892701aa159c00e886e81df035c3fe80ef0fba48bc06a84eb1ed22222077c7fd01e61ff4077867d075603e441e900a81f31ff43ab809701360acc18c888881e71f74071923d0c4e206c1e589210ace157c4398903125903be3ee893101c648f47e6893481af035c42f856711a5038e06a809d0136344482340d7813a026c06c87fd0fba035c472861b11c1035e06b881d11b6157c46940d98d3e035206bc04d01ab036407180d70eaa1f2404e809b001a03544a140d781de227c06b924f11c503be04c80970136038c0068189128624fc0778df714ce1ba43158dfe81df035c071893f01de1f6440b800d12860eb44718095017202cc2fe856b0aee15ec49c80f5118e0a746f840ef875a027404d922f126619f4310861b22d2250a071c0e3125503a605f8095031240f46e48a670dae080424283de81c7157c48f40dd812e026c48b88e081b718c4314894081af035c06cc8710ace247a06bc93f01ae0edc04e809b07a20f2c4a188c70d12349206bc8b3013647444a180d7217e223c499823d0b6624fa06bc015061608243668099013a025c04d889f111e08e415780db0eaa198c19b87bf131a3cbc17b892b23da41642a640d58c3624fa069c5b5001d034687a82de806f00dc1a28fce819743a4206405b889a114c02d88a6819318842898515064a097c01b40c78d221472060cc690ac62952058cf6909d502be1a584ea815b004c18c8b16815735f43b1801681534b4427540a78ed21ffc9868348810b411c3158e9710063fcc16882e70ad21b940428652802f25bc0538971208e200c37287fd0fa60044054896b0026220400b896d09f62594311802e814f029c4b340a992ce02a42b28964815325b44b78967014e25c48498e971fe61b1418583b700de005403540a7801a157c4b440938d221a2a044c9010111023633c838480272434046801301260ec443e409394f6004c5488ac7123a020c01240698c3e0b52009c01313ba159c5604013958e2ac40498ac9029a1b24037839100d20cb453d8f9b0c1e1a340094093812601bc0464093958e01a474b8ac4811b00942da814d15922b1c82387fd10061b94548876714f6188c0178ac481170ebc7258c1f1bf502260848256810f01bc01840858216133406a407b977e00940428bb30ad228545de8031208e1ff4825807a810b0094041804d1779020e30f867d05a901ee11883af0ac20d441a48bb7028a0cdc0c4893d21de0e9a03cc79b031d00966128c99184a00945dc807917d64134659402586a6009461b407980f230e45dc8ac3063e206461a4079986e30e4340869b0ff63fbc19f807b00f20edc92e8c3480f730e4340869b0ff63fbc40186e511ea23e451c8569186a18ac92e8e351d2e194c0eb84cd05ce0f4a03ccc39075e3cbc1d08c2d052238a461a40738b4e11f2022c3cb008901b618c831b157901ae3a0866a80d3306c558400380061dca032c0f321f6047c8ee8cbd1be1017e18c82390f7638aa02bc31f1dd9012e3188e24801b003442285790d9235c4026400d8b0a14443c88845116200340f785790d920b1c1c3864300ae3d540f184ff118a03d408a85551776012c2ec83950716491465d84af0865015e8fa800d070e15e43648543058e1a342c285d9108a0e54026839d0e7a2eec02585530f220e2c65d404b8b0a0552006c68f009615e4006834080ab32c4028cd0108de33f2027c0ff0825012e8fa912309d2192427488b101be139a024c49305b90046024804f0022263c30f867d0096) (ReplayFast.packedGroup 6 0x4e07c80ef00ea03e4082807b187a02145f8869f1006201c00986e50f060c7c9be90b90caa1964317862d0111021634f80130ffa412c0428231047200c40378b2a810b08243668351028a387c9b5856c80f701d407c81050b6a411c3fe904b010a00c4118884706a20d2403d81450cc2004c05686cd0766082422b81bb0312142a056d047100e1e0c40186e50ffa1f74056862b1c4e07cc30b849717c902b65f6884b0a15021603a80f9020a19f4249861f00de28cc0099047015a3a5c593817f17d901d607c80cd0ea2411c40186e51d2e18ac7f982d105ce389c266810b010a218403a87ab11ba13f2042c0850ace23b2066c0f901de0332082c8a509d6041450080850ac62dfc0068b76820b13ac08283fd0d9a0ecc1048978820b041457e84eb11522d8c34f831b1006233474b86e516f6313c5bf41058cfa18841da84eb22d2004c5bf900b03e62d8a07fc62b01f503f60128f69002503e607c8a3d07da30c42af8c2881f71f7c40a8d93059503e62b38c2881e7397c06d40ef9a7e0ff402640eb8d8613bc360405b9b82016a06ec02120ae28fc771407b80f62d5206bc7dd02c218e42b640a781ae16ac19f90a50cfa029c51440db91aa036c06e8c0301c2301c07480e30cfa16ac01880a704920cfc0a740e381c63002074c0e101c6300403780db0cfa037460185ab0f0e347c3d2833f1615038e5b3885b180d038658d8c07156a03843b58c0881c334fc06d40dd81c6037460340778216133403b40dd81ba302406d835311a21a7c7f98803076e1b9419f80e11636292c1af8c0481c334740eb804b1c460b9c18e84cd01c103766038683180e14d406e83ad11163012071c62918090386906807681bb3a8458d40db809a301a027c6790fc900ae015804e81b318ac63440d7849208ba06accc90bed033e862933d0ba5032619f90a507c600d44f440a78496347c01840878462029c15280c9010e08241d988b9043e18f2064c7590846253a043c913211a3272042c087010902860438462813f021c8c84097810e09ca03ac08700e9024e043914a80ef021c385406d810e423a035c08720c1013e19f8da91a32213c02786951a1e0cfc1be83b70b5636a468c806b006205dc99e8539065a3fd401c8f971b1e11c432b406b809e1a54687832d067e0df41db8da91a3216ac2e485391fea033c01cc06d16460c7c545402b8d2a343c19f904f0be617b4308832d0126013c0158039012d00ae30885ed0126013c34a8d0f00ee179c19f80310c3e05dc21880c90142028c015809f014a008c1d48159076e0dd426084f3013e028434f8803100e1e643c1847900d6242471788288193184403b803102ee112c2f388a3209e09d44a8406b8bc2225473587a4807316d42f98275209e1a54687833f1bd64b7c86590c5024209340af803900b20d7406a85f7019201aa06ac0fd1b363674208851f094a068c2028446819305d42cd8836812f4b7c06a4093867e025c68c407781261a54687845d065a01dc34a8d0f0be63e5c12c80d7076e03640648b6f07d23ac43bf84710e8a0a3206cc3d90bda3e743b68af681af184419f869506fe33942d58b0e80ef0cb422e800f067e346403b85ed01ae025e36385371c7901de5908a89067e1a54196845d001e19f41be83b707d21dfc3a280d904621724147807704ca025c40040d988ba2c8434a833f06fa0edc1f487810dca0cb40078a890ea64cf40bb8eed1665035e5a88f9b0bda3e743158b4e81ab37ac86281211001032622e832d019208e413a85f31e8e0954067d0c51001032622e800f065a03242eb860f1f35032633e833f11ce16ac6d4833f161d013e027809396fa2ca434a8d0f00260cb405682391e8e03245f780cf0c4e035414880930b1630fa06ac2391fca1b6c3ac83b70e8a208412c8c54819f059c7ce83b7060e2082027c6951a1e035406780250d2a343c00980c9065a02b406b8b2b17e210fc11c8f47014e17243ac877f0fd23e5413483c31fd2133c02740d78d2a343c8238e971006201c3a3878301ae0edc85c8bec81af1a54410825918aa2c9a06acb7f16c62bf418d8e9709d5033e34a8d0f01a5032619680ad1f35031e7db8dd71f7d02761ac843b0b11026e04d8c64804f00a4013809d0d9204ca04ec14d0051026e2b38a5a8133320c7b48ae480f301e46c24027804e30c2048c3af22d1009e0148027164a2ddc0228013047210fc05388470c4e1d645db82b10522024a013c029029a19f461886cb07a20eac356861f00620ef41d5801504120ae401388b8808b2adc7488b1c805330cc5748c910052321c7b48b9c8053324434f87fd209600a402282311b162e72022c02915d2324434f87fd209600c45ce8d99168e01bc022402980520116530856718d900a66488045006200a46458ae90d3e200c372806f168e42cc74e40458052322c5ee8c91008a18f41af8c8e808b2ba4648869f10061d1c11889cd00fe0a3c18f8c1280532f745ce8ae9139a01fc34a8c910d3e200c3a3802904620a3c1458259067e3464185892f063e0c646098b470756092406480448053324434f87fd006205dc636843102961b9c43b8e68803f109421686068003026404881151e52045c7cd80e101be453470e8cf5011e43142dd801f00423d5c73f846b0052175c37d8211212a000437f82771dba0dcc29c85f88133)) (q (ReplayFast.packedGroup 6 0x6e62980030016006c642806f007e187c5198c11191a18ac5a284930d722e6c0c08ae6803700d43f3800b003602fc05a401b8092006c351803f21123232024c03f09e6389c646403f80521b2400d4035973600fc573401b8006002c6898e1f1909002e005808d003603bc0148049006a2972024c01b01de00a42b38c69006b07cc2f0401b80361fe2005c0130bde002c0ae801b006a10c43b2816301de00a471b904701da359c330833b0ffa201440382310fa61ca4825871d0f0601242b380db179607c41f783eb02ae0edc2db8217034a05e43879345166d00d63b2800b02ba006c0b180ef0052411c6b387fd1006201c118878305ba00d42b3840301b62cdc0f88623075a0fbc63480d91e3900d6005815d02c6359c11882dd0ace05dc632400b940e297c0b1869d0ffa1edc01a8a4f1ace4174118800b0cc61484218843d02ee296a00dc06b00be1b34028801b0eca1a7c3fd8fef0ffa1f741fe8029067e0eac31e81af248a0a441658639190101ae2f7805100361d9434f87fd20960b741188349066e0eac31e821f1bd61ada02fc05f13a2297202fc00300d217bc028876507fa00a402acb430ece320a028c6cd00ba0154028405d800613c202ac01b0d9a361419f83b10eca1a7c3fd8fef0ffa412c1fe82dd046219fc1a881d900f2434405380d680a3281c2b48b82807f08f447e4035828e052c527401b803600d46428bdb17361824646403580362e6c5ed8339217e2d14573801300be01fc046401b8006006c034800a803701c404d400b886a31042b48a4e801300f405a40038036002c00480030cfa1aa435390c5229a00cc16f879102aa01ea00dc25b0011002e004825b00121aa435390c500661d0c16e4009800619f400d80090cfa002c03680350c22341201ac0130cfa184481f401b8c2233b2005c67d010a006c33e800b0c223382005c0510036015402e803f0bae002433e903b0e76420437c86eb1e6a00d43088d050016091c7eb8cfc80bb175c00d8009194e333c66a82290ca2334c66b85eb19b1015602a805d194e0a14667405d850e2ffa02ac003195633441418cda80a30024001867d0c1633b4682865100ea342200dc009000619f435486a704b2006c30592cb196233b4682805100aa335c16b8287115a2a1454186510f790156001867d0d521a9c10e805c80a319f4152824f000633b466b82a719c500d6004867d0c2241aa00dc67d0036002430880348037006c00485f30bfe34143288d08806b41ac009401b800633b42f98003195600246758ce908e2004a005ccd7000633b433e86a90d4e0b7c65b800f115a099c249874c8013004c0358055000619f435486a10d4e166c03680670c2233b466b8ccd050e040c01f800900a233f417f83010016006c01a8169010205cc1c18cf521e6331a01ac5d709be000c67686eb0dda420437c903b0e9a338465b83050bfe044c8218d0901ea340c17481c3244d002e26f8ccd000633b4294846b24b614c468380351a06331c4a98d7709a605cc04b8ce08013000c67682870cfa113425b800b0926002465b40858c2232c2036d04f196101ae8278cf500061aa4350859b08160e42031c83918f50156031805480bb0a5c12740558026413c02a9065209e000c33e86670d521a8435384df196233b40338103049e0f3c152846b0bae14a42988d07198e075402e85ff19c20a1403584d31a06410c16d86e9129233c2035c2e500da01ac1a983e5071101760ea800319da040c03386690cce1aa435086a71a12180c17484db00ba024c1c1901f02e213d2031c061000619f435486a7049e0f3c9098455096e034202ec05d0e11002e35486a10d4e32c4666817502e60e0c0618cc680070214333800b000619a482785310c09002e04280630016000c333866d07020fcc7e94085a09e018c12c835300160f94185867d19ea0fcc200836d19ee333466381c9010a0234008801702ca1a7c84a88030e5e1d1c144828d047a1cd42b389be810b1aa435086a702e605bc65891c90705018e33e86110841002e33e861100c5000e33e860b00c633d41f980030d4202146c3800a810b018c001808919ea0fcc04286670d422f8c075800a811319f445f4063872233d2005c1fd098e3422001c0ef0cfa07f468480630572335c00580890c5213ac11e8002811318a42ef400b81de07f4684867d00161794649400b8572335c14880ef03fa342441d830b0d4e1a7c3fe87d30fba06e49889077245610c404e847b0016130a031c0ef03fa342441d8085061619f46718063011213ac6498c9b0ece1a047308b4d09e615942b38c5d14d2327c6dd93a0811303bc33e85e501de20ec34f87fd0fa641dc04e80890c261a7c3fe87d30b7208c498884310fba066c05a409d9d2e317a044c5670dc1018e3148ce301de19f42ef85a30d3e1ff43e985650ace018c04f809d01464c8404440a38c62318204fc5230d3e1ff43e984eb123a0d4c67182f919c2207c10a409d81ea02740888cb680c703bc2b380630306022204ec2ef01ea03dc86d925e811303bc2af8631191d021605180a501ca039c8ae8ce31a06192468486151236157c494407b915a32e203acd051962004c835918908e633f2012c10102ea027a009c0f90026009434f87fd0fa61f7403a80a90a1e13ac340931116ea02742b38a01072608fa03ac0f901fa) (q (ReplayFast.packedGroup 6 0x2a67b4809a80d7157c0f6830b00d60fbc06d409b81361a7c3fe87d3015208c43ee84eb00da169498884310336200c31180810dca00bc3ca409b875a01b606983c90d3e1fec7f787fd0fba1f4c1a983fd07ca01b405585a525a224dc340862b1a5a0b2c92e82350ad6075c10d847b0dbe14142a4809a815701b40588a8681371554005406d80da1a7c3fe84030fa602a4069869f0ffa100c1fe855d126d01b603680d30d3e200c3728e9d0ffa100c1fe8a9c80db1a7c3fd8fef10061b949d2856b1d3a194c27980d310661a7c3fe84030e95006682f8a10802b42fc1d989ad01360064009803d04121b341c680c7002a032c10c806d0c22089c6be80ab011a030c569836f104d031e04d82cf0091006600c82cf00e1026e01e83b304121b3404d8227089a06f44d6808d0c220b6441580c71c09030e061800b0abe31c2061c3ed01862992063c6cd057a01d2061c56718e102b61d68df11b05028e31083ad067e092414f8e470c7a09c204fc00d0015000e00180c8813b000c41640918006024204dc00306f102660018646812f000c2f8408980063ffa043c00305a902160018d328103000c8b4407d8006400203dc0030f7101e6001858680ef000c75d4075800648ea038c0030cbd01b6001919e80d7000c8f040698006088a02fc0030b250156001859e80a3000c356404583161802013c003199203542e487a28023004c2e68703018e16b42d591de8003009c0128013009a005c862838d008a000400880550d9a0144355861f0b961fac38180c7197e210a028c23100a101560128027002e0e3402280010022013411885c700a3000c2b38a33108e252a008c003218a004c03f814b1b4a34ac2e0860f0d261f6a000c003004e005c862838d0026013411880250022000434f807f0b8e200c3a3828f00a228cc18c8155128e34aa022c027002e0e340098231004a0114401874700aa0044000807f0b8e0a3c0288319160101560098017008a200c3a38027218a0e340268231004a015403f828f1b4a0c2c2e3801902aa34ac0a38051063227ca00bc04d004e0094009805f010603bc118869f0ffa412c034806b0d02005c6f18aca80d72f246258d5b137501a6118869f10061b94034835b0aca211c5e7406981de211c5ea405f80260094026869f10061b940778a9d09d618ac97c808315250156423899a80a3000c86282310026369414785c90c1e0eb406a8cc90bd636843288da6808b03bc82383610d3500fe1198a10804f0094026800300d200c2012c04d004e00fc1e483fd004a2f844e98abf18e500961e483fd00a21ff48258025008a267c4df8d27028a157c104936b001501161e483fd00a21ff48258025008a002c2af83c907661b341048278808b0f241fe80510ffa412c0128209008a2f345bc8d26808b1a040a58044804b21a4012904110a1014682390ba808b0f24693905d1ace2c445ef866105d500fe01f803d04121b341d88027008a411c3fe904b00aa115c0a283c900a22f7a02ac003007a082436683b10382467c1134051911a0d32022c03f0d9a0f241fe8013008a017462d404587fa0f245f08685041221ac36684f91cc20c2c00a8561001606241028581008d00fe0018027076200fc311900a807f0f2416e8231108e286a01ec6cd00b9009e1e48a990c220006009838d002200040f44025971641045e6401b819e096c3558032801700f400d800b03221a7c3fe8803100e412c3a38783008a009c037803104620154340803f181e13ac4928ae5063e4df411290b906a2389414781c905e218d4012403f80aa000c02280270036002c03780310496092401e83b50c421024026869f0ff63fbc40186e50ffa1f741a986811d2e38d492e8e27076e00fc0f9833f0c721af46b48ae2807f0b9c0eb88d700530f143bb8076804f00f400d8027005200fc6058c8303e62b8201fc01b004e00a434080510d3e200c37287fd0fba00fc02f836b1705017e02884ea807f006c01380290d020144022869f0ffa1f743e9800b072613aa013c051008a006c34f87fd0fba1f4c00586af004e13ac01f8b950462169498884fb0862066c5c14051803603bc00d8099007a006c026869f0ffe002c02283b500521a040288e9703e60c8c57080450016006c0148e9706161a0434f87fb1fde49741db88030dca389c2798e3500fa075c26682a50ffa1f74440823706d60b2c483882480a3302c607862b067e03ea022c051008a015601480ef0035011600d8055008a3a5a02ac01b007a013434f88070f061ff43ab800b181e2d0c7228fe5075e0cfc9334045807a0112028c051007a011400d80ef00523a5c7418b4280a3006c01e869f100e1e0c40186e516d213ac5818e4517560c6c35c83b7172e3a5c3138841005100fe0548b94807b006c01f83fd0052014401e8a810ece2a5a01ec01b007e0ff4014800b007a2b92028c01b007e0f241fe80290d02002c0098051007a13ac11e834f0c7a4a6c0a2829d086210ec1938c50807b1a7c3fe87d325a200f4446405187fa00a434f87fd0fa616d42cc92d100aa02a201fc03f00360ff4014800b07660d5a01fc03f00360ff401490470ffa412c028800b07661b34104804908ae187c5728b43006236640438bd880a318840058049800628ca01fc01b07fa00a400583b30d9a082422b8c82806b0c2c1db84f300f9) (ReplayFast.packedGroup 6 0x840308053004e003c00991f507221c0c00884ab1ae900d6013804d004a003c96f90571bd600be4578d2300f500b611c835103460ada013c0250032003c00b83ab10fa00b41cb4025801e1884038800f002e0064077804d014e00940178567004e0c7c0f9804b14d100be074883b08ed0096009804d006a311200cc00f002e00640178013002a01340c88025006b411c40186e503e6098c1ad80a717ed009602680310462411c40186e509d600945fc8407014e3062012d047100e1e0c40187470d020c7c752937d0dc60efc6b38e25051e133c2338175004900be00c800f006208c482387fb1fde200c3728681002e004c01a802f03e63a5c92e835b04862c62017c00f00620074017800a806b004c82388030dca1d1c18c908d1dda0a3c03f89b88033064482387fd2096003c00b849300de00640058035211a13ac6cc855f02fe351c27b80e0806b0644007806f0032187c00b8087001600bc0f980f2805f157c59e402da11a311200cc00f0032020c0264019801e00644518177089600a42df915d00f100a6007861f0b9e365c33a866f1d16082c6654027945a098c515402580ce028200cc00f0c3e1d0c00c8049072237ac118800f0c3e411c40186e50ffa412c288869723ea01a41268d6b0176004427985c100f60cdc1a48e2709d50066288800f0c3e1d0c6f58231208e1ff482580170d2e47d40348d6b049a016426284f30032346419b83491d3227b200cc00f0c1e021c1c88010801f03bc00b8025004e005c077800f004a006439b856714c642344fb402780322ce4639908d18dd00960778025001e006439b4025801e006461783ad208e1fec7f788030dca1a0400780171c6a3a5c713862b24ba07cc1908313099a075c0128027078a0d4c19486cd11ed009e00c87790eea1ecc04984fd0ad221b2012d0470ff63fbc71a868124ba075c40186e51c4e133400c835b004a0d4c1e287750126237c01e890a801f003c0138024801f003c01480ef0032005c016800b005e157c639402f802e00bc00c84eb03e62daa017c01701de00a4016804d0d3e1ff48258035005e1e6c0c280f11b9100d607780290c46005c01680bf02520f3c6e08d62805f188c1da81451b860d4411880ad117a0a7c0328ab2805b013401a869f0ff63fbc40186e500321a04016802f182900d634f88070f06006460b8443217100a634f88030dca03bc00c80170052316c60b8057002500a600b8019005200b400581f30ac2315a016c681009a0c7c22186e280531a04026869f0ff63fbc40186e506a6006400b8c1511be3a5c713925d1c6a0c4c0eb802880570fb4005401d831200aa00bc035003a005c34f87fb1fde200c37280ef008a276c4f588570d0200b430f85e113ce49747138e971c6a0edc279830b13aa15ac0204045802e27bc2b3801d0c3e03bc01a80170d3e1fec7f788030dca221456f8adb0d0249747138e971c6a0edc279830b159a15ac2f08041834201746bc8483008100d600e83ab10fa00b600b89ee803b006400b89e50ace2b6200bc0170d3e1fec7f78019003a00b40078035159e1584005800d15de1a04481852b15d500d61da869f0ff63fbc40186e50032188c0408aef0d022bac017d25d1c4e00d474b402d803200741fe83b30d9a0824577845715d5007600b801d004f005427b401d802e00741da862100de00c4125833f00ea009c0c485fd074e165c87781bc804f002c00e806f0ac2157c565401b80de00c41248621076a102412585190b56021400984690722006c013401d803a0fb4017402b875e09ec81a401d802e03bc00e802d072200aa016c33f0d2a16ac07780230c3e365c04b821d0139007600b80ef003a0cfc011861f0c1e03740228e7302ee00b40454045802e007400583af01de187c6f580451ce6348a022c33f012e087c1d0855f076e20ec7f98ade805f002c4678b988033148c017855f00161a7c3fe87d3003203bc02280470b6e146c28f806d0b7208c416e83b5086e11042b287fb0fba412c42e805b0d021b7c19b806d076a1a7c40387830ffa1f7400c818912060e9c1db83d505220a7c407842f0ad611ec2fe922b04fa355c5fc405b876a0a946308911170e0cfc0c4890306960e9c1ea833d053e0d9421740478aca006434f88070f061ff482586610b4a2fe42b38a491be6212c0a280ae808b00bc2b28019044e006434f87fd0fa600bc11892d10abe002c8268567149100be00c802f01de312c340869f0ffe01b41d6833f01fe311a017c019005e0cfc2b0800b077601ea017c01905ba08c400c888114050066017809b110208c434f88070f061ff482587d300da188c02284310b6e19841a58145008e0064657926100d6002a023c06d075a188c2da88bd00b60b7c3af80ab090e145c05b829d1576151a022c06d005e026c291888104620cfc1d690a50d3e200c372862300be0a7c14e80a9117a0b7c05e80b70156146483e8547008e0112055c00b0abe0302054c06d0c460c2c15d85bd0989017e3118087015900be04d8523110208c47b4833f00da0eb4009869f100e1e0c3fe87dd0fa6188c98893130862021c06d802f149636ac16b402f8b4a066c31183ad214a0a4414f829d245611ec8af84c300be13fc05e82410bc1000e34a8002803303bc04d869f10061b943fe806d0c4616d405488810e9e00bc56f85670031)))) (q (q (ReplayFast.packedGroup 5 0x144400540198d5600ea009c3af0069003686184bc8007017c008801300c2012c02385ab00ba014c006801b007a347c0108567004a0c7c40c816700060062010c0db063e20640b3803100070edc001401b80ba006c2b3802f06323a743f38757209600b401c401b80260184025805d0c3e124c01f8e9d00360604043802480270044010823b002600fc2b3802e80270034008862b009600f42d2801300ca11ec30b93090fba10f43f38ec101b501968fa8052804316d4006804b0c564b441f887d30fce3a740108567004a00f401f4021805e00f4071400d80a60034013856700410176029800d00ba159c000404780a6183c006804503fa05540238e9e80c7188c0404035868e1432008c0110056157c01a40018002018a030c0010185017e000881080bb000404a405b8002023202cc00111cd015e00082d880a700043b2404d80021dc2025c00111b1011e0008790808b0004263404380023122020c00117f500fe00089f8807300045c84035800231ea018c00117a100be0008b3e805300046314027800231fa012c001145d00860008a72803b0004569401b8002283a00cc0011441005e0008adc8023000421c400f9dea03d2002c18700150006008800f003603bc00280190c3e000405d84f3009200e432b40018022003c00d80ef000a006430f8017000200744518025010e0082012d15d0b0600ba010c69f0926002c2af87d5168205fc074401d8d3e201c3c18011001e006c07780050032187c00b92df20ae37ac1268d23115e087403c800b0092010c2af83b7168239ac074401b81de001400c8011002e350c3ab904b0036159c5a08319005a1e5200dd04b0eae124c4fd8795007e1a7c6f48a2302fe0a4431e875a80330064008800f217e013434f88070f0603bc002806f002e0eb434b833f0146197470483b721721d6a00cc00f217e029c0264011800a003c07780110002006485f801d0036293200ec00f01de079200cc00501de0004008800f006208c400b8019003a008401c869f0ffa1d5c40186e50946196200ec01701de003c0028011000200640188569003a27ea010c01701de003c002801100020064010856909ee2842010c0010d3e1ff48258011001e00c4118800501de005c7158351066e1b3403d880b0b86022200cc69f0ffa412c59a8b87003238ac2d5833700f5006634f87fd0fba318462f88cd1cba0c7c148863d17f9004600280ef0ad900160138019000a002c00b855f01b607cc06040058032004416e800f02ee112c4518025004e0cb40268017011e0e440aa80290ea600142df860f04ea20d404c4011801e00442e08027009a0cfc03d4011806a) (ReplayFast.packedGroup 4 0x15842af80270022007c03080090085001600f8061075e001431180bf1b9201540df84c5098210c4332847b00260a44008922b0fbe1f3c9884005809a0014007c01b0015001600a8023075e00140de800f0402081c018802907ae013c01d400f875e0e941d1829d0cf2248c018800a800b005401183af017202cc0028031006e00b40074037802a008c05c8005006202cc1d781eb00520f5c02388aa800b00140058021006d00a623d80150046007c0258061075e00c474483e103d600446b683d7112e10b407a85a50fca017418286730052181c0228d41093e496202ec3b7002200941d783a70cf219cc33b833f0076002c23d8d6d007a23a46c483050c0e016200fc01f00de01362b08052807b0ebc1d383a503d6499200fc05d002a008c00883af004a00f4974856b005a00c42cb827d037a02cc07a829d1be2004c1d383a5006e19e433983e105f60c1401d847b003e016402283890d0e01347ce403f89d200fa02ec3af05e5014e2af8042807b00941d7803d000a002c05286750856188401b832515ea174a01ec0250079012e03e80bf076a188c01281bf1b92165c02a800b026e4e82023c021007500fe2a0848c8017155c005403d8ab2002a01dc55b001500d6243800a806315dc005402d8af6002a012c1890015008628b800a8037)) (q (ReplayFast.packedGroup 3 0x342a003c009000a0ebc33c8021074e40cc6fd848b054223cc81e892300c206f400385d2801300c40074005875e00140048050800b00540028013075e38440128691067e00341ec801f00c200442d286a313b21b043ee86270fce15840208ec10039005600a8004802700140098015875e018a009c0050afa001400f86c90122027c00983dd07b60f440308011075e217434786bf0c4e00fc1c78015040e248c2cd841909da016402980730fbe1f3c2d483af1b3e02e422d82c506650056002801307a20e3c02d86c90d1e1afc1d78091003e16842718057089a00cc00c8e052209004e8e8800480131b24002c005004a) (q (ReplayFast.packedGroup 2 0x1a002c005001100060038005005e024400b804901b6158401c818100021ae2004c0b500c1001e0128091000e01240114007800a0ebc00386750cee19bc03b4007800e006c01d4007801201241d7805101220014003800b1c42165c0de827d001a0e9c01e834501be00d4062400d875e214c81e8035183a) (ReplayFast.packedGroup 0 0x60014000802b0c3e0132000c0010abe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33163 : (runProg 6 (evenMask 217) (s33163,get4 s33163 0) p33163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h84 h90 h93 h100 h107 h108 h112 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z788 112),(R (R Z4940 u90 90) u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1649,(R Z5611 u106 106),Z1649,Z1649⟩,⟨Z2659,(R Z6936 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z162,(R (R Z4150 u84 84) u106 106),Z162,Z162⟩,⟨Z971,(R Z5065 u84 84),Z971,Z971⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨(R u57 Z3019 57),Z7138,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4511 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5198 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 Z2071 112),(R Z6646 u52 52),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3380,(R (R Z7360 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z628 93),(R Z4783 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1391,(R (R Z5363 u90 90) u106 106),Z1391,Z1391⟩,⟨(R u112 Z2437 112),Z6810,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3617,Z7609,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4964 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z5661 u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),Z7009,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4251,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5090 u84 84) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1937,Z5958,Z1937,Z1937⟩,⟨(R u126 Z3200 126),Z7173,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z386,(R Z4587 u106 106),Z386,Z386⟩,⟨(R u56 Z1201 56),(R Z5245 u124 124),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6732,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3443,(R Z7445 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4809 u76 76) u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5406 u90 90) u124 124),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6843 u28 28),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3665,Z7705,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4002 u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R Z5002 u106 106),Z883,Z883⟩,⟨Z1732,(R Z5709 u106 106),Z1732,Z1732⟩,⟨Z2868,Z7065,Z2868,Z2868⟩⟩,⟨⟨Z294,Z4351,Z294,Z294⟩,⟨Z1109,(R (R (R Z5128 u84 84) u100 100) u106 106),Z1109,Z1109⟩,⟨(R Z1974 u110 110),(R Z6162 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3259 u125 125),Z7207,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4719 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5276 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6750,Z2295,Z2295⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4863 u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1571,(R Z5454 u106 106),Z1571,Z1571⟩,⟨Z2590,Z6877,Z2590,Z2590⟩,⟨Z3735,(R Z7754 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4073 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,Z5035,Z924,Z924⟩,⟨Z1788,(R Z5749 u117 117),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z7092,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4455 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5166 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z6442 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,Z7262,Z3328,Z3328⟩⟩,⟨⟨Z514,(R (R Z4755 u76 76) u84 84),Z514,Z514⟩,⟨Z1368,(R Z5326 u90 90),Z1368,Z1368⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6780,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4911 u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1598,Z5498,Z1598,Z1598⟩,⟨(R Z2635 u52 52),Z6900,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3806,(R Z7830 u52 52),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z800 112),(R Z4946 u90 90),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1655,(R Z5616 u106 106),Z1655,Z1655⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6964,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4175 u84 84) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5071 u84 84) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R Z5830 u124 124),Z1919,Z1919⟩,⟨(R u57 Z3031 57),Z7149,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4524,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R Z6710 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,Z7398,Z3386,Z3386⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4788 u76 76) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5374 u90 90) u106 106),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2444 107),(R Z6819 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3635,(R Z7616 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3976 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4983,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2826 56),Z7039,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z268,(R (R Z4268 u90 90) u100 100),Z268,Z268⟩,⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u126 Z3206 126),Z7185,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4636 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R (R Z5256 u100 100) u124 124),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6737,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3452,(R (R Z7451 u28 28) u52 52),Z3452,Z3452⟩⟩,⟨⟨Z680,(R (R Z4828 u76 76) u106 106),Z680,Z680⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5433 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2525 57),Z6849,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3672,Z7715,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4018 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R Z5008 u117 117),Z897,Z897⟩,⟨Z1744,(R (R Z5715 u106 106) u124 124),Z1744,Z1744⟩,⟨(R (R Z2874 u117 117) u120 120),Z7071,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4367,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5137 u84 84) u100 100),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6266,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u112 Z3293 112) 126),Z7219,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨Z453,(R (R Z4735 u76 76) u90 90),Z453,Z453⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5301 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2306,Z6756,Z2306,Z2306⟩,⟨Z3515,Z7514,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z713 7),(R Z4877 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u29 29),Z5463,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2602,Z6887,Z2602,Z2602⟩,⟨Z3754,Z7769,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R Z5047 u117 117),Z938,Z938⟩,⟨(R u107 Z1805 107),(R (R Z5764 u106 106) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2951 121),Z7102,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4470 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5171 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6506,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3341,(R Z7270 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z531,(R (R Z4760 u76 76) u84 84),Z531,Z531⟩,⟨Z1373,(R Z5344 u90 90),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6785,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3566,(R Z7586 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4919 u84 84) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5590 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R Z6907 u28 28),Z2644,Z2644⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4951 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5630 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6985,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4187 u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1023,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R Z5837 u124 124),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3057 121),(R Z7156 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4549,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6716,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3422,Z7415,Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R Z4794 u76 76) u90 90),Z652,Z652⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5380 u90 90) u106 106) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6831,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3645,Z7668,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4990,Z864,Z864⟩,⟨Z1712,(R (R Z5685 u100 100) u124 124),Z1712,Z1712⟩,⟨(R u56 Z2830 56),Z7045,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z272,(R (R Z4276 u90 90) u106 106),Z272,Z272⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5115 u84 84) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,(R Z6022 u52 52),Z1957,Z1957⟩,⟨Z3231,(R Z7192 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R Z4679 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),Z5262,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6741,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3472,Z7465,Z3472,Z3472⟩⟩,⟨⟨Z689,(R (R Z4834 u76 76) u117 117),Z689,Z689⟩,⟨(R u126 Z1541 126),Z5442,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z6860,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3692,(R Z7741 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4034 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R Z5015 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5728 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2888 56),Z7077,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4429 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R (R Z5144 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6358,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4745 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5312 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6761,Z2336,Z2336⟩,⟨Z3522,(R Z7523 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4890 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1583 93),(R (R Z5471 u106 106) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2610,(R Z6891 u28 28),Z2610,Z2610⟩,⟨Z3775,Z7798,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,(R Z5053 u117 117),Z954,Z954⟩,⟨Z1825,(R (R Z5777 u106 106) u124 124),Z1825,Z1825⟩,⟨(R u121 Z2956 121),Z7121,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4483 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,(R Z6542 u28 28),Z2024,Z2024⟩,⟨Z3355,(R Z7285 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R Z4767 u76 76) u84 84),Z548,Z548⟩,⟨Z1379,(R Z5351 u90 90),Z1379,Z1379⟩,⟨(R Z2425 u48 48),Z6790,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3606,(R Z7591 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z770,Z4926,Z770,Z770⟩,⟨Z1633,(R Z5597 u100 100),Z1633,Z1633⟩,⟨Z2648,Z6912,Z2648,Z2648⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z4956 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1674 1),(R Z5643 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6995 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4213 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z5082 u84 84) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1928,(R (R Z5864 u117 117) u124 124),Z1928,Z1928⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7164,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4575 u106 106) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1195 56),Z5236,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2128 121),Z6724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7434 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4800 u76 76),Z657,Z657⟩,⟨(R u93 Z1484 93),(R (R Z5393 u90 90) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z6839 u28 28),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3656,(R Z7692 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,(R Z3991 u76 76),Z35,Z35⟩,⟨Z875,(R Z4996 u100 100),Z875,Z875⟩,⟨Z1723,(R Z5697 u100 100),Z1723,Z1723⟩,⟨Z2836,(R Z7051 u52 52),Z2836,Z2836⟩⟩,⟨⟨Z290,Z4319,Z290,Z290⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R (R Z3235 u61 61) u64 64),Z7197,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4702 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5271 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2230 107),(R Z6746 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3498,(R Z7472 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4855 u76 76) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1558,(R Z5448 u100 100),Z1558,Z1558⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3712,(R Z7747 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5020 u106 106),Z917,Z917⟩,⟨Z1765,(R Z5741 u124 124),Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7084,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4438,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,(R (R Z5151 u84 84) u106 106),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6398,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,(R Z7252 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4750 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1361,(R (R Z5317 u90 90) u106 106),Z1361,Z1361⟩,⟨(R (R Z2345 u110 110) u125 125),Z6772,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3530,Z7532,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z733 71),(R Z4906 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1592 93),(R Z5484 u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2629,Z6895,Z2629,Z2629⟩,⟨Z3789,Z7818,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4142 u84 84) u100 100),Z156,Z156⟩,⟨(R Z966 u84 84),(R Z5060 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5782 u106 106),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2963 121),(R Z7130 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4491 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5193 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),Z6602,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z4774 u76 76) u106 106),Z599,Z599⟩,⟨Z1387,(R (R Z5357 u90 90) u100 100),Z1387,Z1387⟩,⟨(R u112 Z2430 112),Z6798,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3612,(R Z7596 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R Z782 u48 48),(R Z4935 u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1642,(R Z5604 u117 117),Z1642,Z1642⟩,⟨Z2655,(R Z6922 u28 28),Z2655,Z2655⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 Z794 112),(R Z4941 u90 90),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1650,(R Z5612 u106 106),Z1650,Z1650⟩,⟨Z2661,Z6939,Z2661,Z2661⟩⟩,⟨⟨Z163,(R (R Z4151 u84 84) u106 106),Z163,Z163⟩,⟨Z973,(R Z5067 u84 84),Z973,Z973⟩,⟨Z1897,(R Z5824 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z7143 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4514 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5200 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6666 u52 52),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3382,Z7370,Z3382,Z3382⟩⟩,⟨⟨Z629,(R (R Z4784 u76 76) u90 90),Z629,Z629⟩,⟨Z1392,(R Z5365 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2438 107),Z6811,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3619,Z7612,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3973 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z4965,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5662 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),Z7017,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5091 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z1939 46),Z5962,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3201 126),(R Z7178 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,Z4631,Z387,Z387⟩,⟨(R u56 Z1202 56),Z5246,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6733,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u46 Z670 46),(R Z4812 u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5407 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,Z7707,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4006 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,Z5004,Z884,Z884⟩,⟨Z1734,(R Z5711 u106 106),Z1734,Z1734⟩,⟨Z2869,(R Z7066 u52 52),Z2869,Z2869⟩⟩,⟨⟨Z295,(R Z4354 u117 117),Z295,Z295⟩,⟨Z1110,(R (R Z5132 u84 84) u100 100),Z1110,Z1110⟩,⟨(R Z1975 u110 110),Z6202,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3260 u125 125),Z7208,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z436,(R Z4731 u124 124),Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5288 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2296 46),Z6751,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3506,Z7496,Z3506,Z3506⟩⟩,⟨⟨Z705,(R (R (R Z4864 u76 76) u106 106) u117 117),Z705,Z705⟩,⟨Z1572,Z5456,Z1572,Z1572⟩,⟨Z2593,Z6884,Z2593,Z2593⟩,⟨Z3750,(R (R Z7757 u28 28) u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z87,(R Z4074 u100 100),Z87,Z87⟩,⟨Z926,(R Z5043 u117 117),Z926,Z926⟩,⟨(R Z1789 u43 43),(R Z5752 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2947 57),Z7096,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4463 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5167 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z6486 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3333,Z7265,Z3333,Z3333⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1369,(R (R Z5340 u90 90) u100 100),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6782,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R Z4913 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,(R (R Z5504 u117 117) u124 124),Z1604,Z1604⟩,⟨Z2640,Z6902,Z2640,Z2640⟩,⟨Z3823,Z7834,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z804 112),(R Z4947 u90 90),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1656,Z5626,Z1656,Z1656⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6965,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4176 u84 84) u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5072 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),Z5831,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3033 57),Z7152,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4529,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5210 u100 100),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6713,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,Z7404,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5376 u90 90) u106 106),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2446 107),Z6821,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3641,(R Z7625 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3977 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R (R Z5671 u100 100) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2827 56),Z7040,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z269,(R (R Z4273 u90 90) u106 106),Z269,Z269⟩,⟨Z1082,(R Z5097 u84 84),Z1082,Z1082⟩,⟨Z1953,Z5986,Z1953,Z1953⟩,⟨(R u126 Z3208 126),Z7188,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4643 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5257 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6738 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3469,Z7454,Z3469,Z3469⟩⟩,⟨⟨Z681,(R Z4830 u76 76),Z681,Z681⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5435,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2535 121),Z6856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7716 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5010 u124 124),Z909,Z909⟩,⟨Z1757,(R Z5716 u106 106),Z1757,Z1757⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7072 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4421 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R (R Z5138 u84 84) u106 106),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z6322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3294 126),Z7220,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z456,(R Z4736 u76 76),Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5302,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,⟨Z3517,Z7515,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4881 u76 76) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),(R Z5465 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2605,Z6888,Z2605,Z2605⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4084 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z5049 u124 124),Z940,Z940⟩,⟨(R Z1814 u100 100),(R (R Z5766 u106 106) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2952 121),Z7104,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4472 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6514,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4762 u76 76) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1374,(R Z5346 u90 90),Z1374,Z1374⟩,⟨Z2401,Z6786,Z2401,Z2401⟩,⟨Z3568,(R Z7588 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z4920 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5592 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6909,Z2645,Z2645⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4953,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5631,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,Z6987,Z2732,Z2732⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4189 u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1030,(R (R Z5077 u84 84) u90 90),Z1030,Z1030⟩,⟨Z1924,(R Z5853 u117 117),Z1924,Z1924⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7158,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4560 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1189 56),(R Z5218 u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6719,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3424,Z7416,Z3424,Z3424⟩⟩,⟨⟨Z653,(R (R (R Z4795 u76 76) u90 90) u117 117),Z653,Z653⟩,⟨(R u93 Z1475 93),(R (R Z5381 u90 90) u106 106),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u112 Z2488 112),Z6832,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3647,(R Z7671 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z869,(R Z4991 u100 100),Z869,Z869⟩,⟨Z1713,(R Z5686 u100 100),Z1713,Z1713⟩,⟨(R u56 Z2832 56),Z7046,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z287,(R (R Z4307 u90 90) u124 124),Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5116 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨(R (R Z3232 u61 61) u64 64),Z7193,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4687 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5266 u124 124),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6742,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3475,(R Z7466 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z690,(R Z4837 u76 76),Z690,Z690⟩,⟨(R u126 Z1542 126),(R Z5443 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R Z6861 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,(R Z7742 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5016 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5730 u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7079,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4431 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5146 u84 84) u124 124),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4746 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1341,(R Z5314 u90 90),Z1341,Z1341⟩,⟨Z2339,(R Z6762 u52 52),Z2339,Z2339⟩,⟨Z3524,(R Z7524 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R Z4893 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1586,(R Z5472 u106 106),Z1586,Z1586⟩,⟨Z2611,Z6892,Z2611,Z2611⟩,⟨Z3776,(R Z7801 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,(R Z5056 u124 124),Z956,Z956⟩,⟨Z1831,(R Z5778 u106 106),Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z7122,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4484 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z6550 u28 28),Z2030,Z2030⟩,⟨Z3357,(R Z7297 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R Z4768 u76 76) u90 90),Z551,Z551⟩,⟨Z1381,(R (R Z5352 u90 90) u100 100),Z1381,Z1381⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z6791 u52 52),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3609,(R Z7592 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z775,(R Z4927 u106 106),Z775,Z775⟩,⟨Z1637,(R Z5598 u106 106),Z1637,Z1637⟩,⟨Z2649,Z6914,Z2649,Z2649⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3895 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),Z4960,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1675 1),(R Z5652 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u29 29),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1931,(R Z5865 u117 117),Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7165 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4576 u106 106) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R Z5237 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u46 Z2141 46),Z6726,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3430,Z7436,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4803 u76 76) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u93 Z1485 93),(R (R Z5395 u90 90) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z6840 u28 28),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3658,(R (R Z7695 u28 28) u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3997 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,(R (R Z4998 u100 100) u117 117),Z877,Z877⟩,⟨Z1724,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1724,Z1724⟩,⟨Z2838,(R Z7058 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z291,(R Z4321 u100 100),Z291,Z291⟩,⟨Z1105,(R (R Z5125 u84 84) u124 124),Z1105,Z1105⟩,⟨Z1969,(R Z6130 u28 28),Z1969,Z1969⟩,⟨Z3255,Z7199,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z427 65),(R Z4703 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5272 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2232 107),Z6747,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3500,Z7474,Z3500,Z3500⟩⟩,⟨⟨(R Z701 u110 110),(R Z4858 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1559,(R (R Z5450 u100 100) u117 117),Z1559,Z1559⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6867 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3713,(R Z7749 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4058 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z918,Z5030,Z918,Z918⟩,⟨Z1768,Z5742,Z1768,Z1768⟩,⟨(R u57 Z2939 57),(R Z7085 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4439,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,(R (R (R Z5153 u84 84) u106 106) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3325,(R Z7254 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4751 u76 76) u84 84),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6773,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3531,Z7539,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R Z4908 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1594 93),(R Z5486 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩,⟨Z3801,Z7820,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4143 u84 84) u100 100),Z159,Z159⟩,⟨(R Z967 u84 84),(R (R Z5061 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R (R Z5784 u106 106) u117 117) u124 124),Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7131 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4499 u100 100) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5195 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2049 56),Z6610,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3375,Z7325,Z3375,Z3375⟩⟩,⟨⟨(R Z620 u29 29),(R Z4778 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1388,(R (R Z5358 u90 90) u100 100),Z1388,Z1388⟩,⟨(R u112 Z2431 112),Z6801,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3613,Z7598,Z3613,Z3613⟩⟩,⟨⟨(R Z783 u48 48),Z4936,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1643,(R Z5606 u124 124),Z1643,Z1643⟩,⟨Z2656,Z6925,Z2656,Z2656⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R (R Z4942 u90 90) u106 106),Z798,Z798⟩,⟨Z1652,(R (R Z5613 u106 106) u117 117),Z1652,Z1652⟩,⟨Z2663,Z6941,Z2663,Z2663⟩⟩,⟨⟨Z164,(R (R Z4152 u84 84) u106 106),Z164,Z164⟩,⟨Z976,(R Z5068 u84 84),Z976,Z976⟩,⟨Z1899,(R Z5826 u124 124),Z1899,Z1899⟩,⟨(R u57 Z3022 57),Z7145,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4516 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R (R Z5206 u90 90) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6682 u52 52),Z2083,Z2083⟩,⟨Z3384,Z7377,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4786 u76 76) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1393,(R Z5367 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2439 107),Z6813,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3620,Z7613,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3974 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4979 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5666 u100 100) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7020 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4265 u90 90) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z5092 u84 84) u106 106),Z1076,Z1076⟩,⟨(R u46 Z1942 46),Z5970,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3203 126),Z7180,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4633 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5250 u100 100),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6734,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3446,(R Z7448 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4826 u76 76) u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5411 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,Z7709,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4010 u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,Z5006,Z885,Z885⟩,⟨Z1735,(R Z5712 u106 106),Z1735,Z1735⟩,⟨(R (R Z2872 u117 117) u120 120),Z7068,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z296,(R Z4356 u117 117),Z296,Z296⟩,⟨Z1112,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1112,Z1112⟩,⟨(R Z1976 u110 110),Z6206,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3261 u125 125),Z7210,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z440,(R (R Z4733 u76 76) u84 84),Z440,Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5290 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 Z2297 46),Z6753,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3510,(R Z7499 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),Z5458,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2598,Z6885,Z2598,Z2598⟩,⟨Z3752,(R Z7760 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z88,(R Z4075 u100 100),Z88,Z88⟩,⟨Z932,(R Z5045 u124 124),Z932,Z932⟩,⟨(R Z1790 u43 43),(R Z5762 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7097 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4467,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z6494 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3335,Z7267,Z3335,Z3335⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4757 u76 76) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1370,(R Z5341 u90 90),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6783 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3563,Z7581,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R Z4915 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5587 u100 100),Z1606,Z1606⟩,⟨Z2642,Z6904,Z2642,Z2642⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u76 76),(R (R Z4948 u90 90) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1658,Z5627,Z1658,Z1658⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6982 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4182 u84 84) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5073 u84 84) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R (R Z5833 u117 117) u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3055 121),Z7153,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4530,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,(R Z5212 u106 106),Z1183,Z1183⟩,⟨(R u57 Z2102 57),Z6714,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,Z7406,Z3390,Z3390⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4791 u76 76) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5377 u90 90) u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6822,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3642,(R (R Z7650 u28 28) u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4987 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5681 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2828 56),Z7042,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z270,(R (R Z4274 u90 90) u106 106),Z270,Z270⟩,⟨Z1088,(R (R Z5098 u84 84) u117 117),Z1088,Z1088⟩,⟨Z1954,(R Z5990 u28 28),Z1954,Z1954⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7189,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4647,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5258 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6739,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3470,Z7461,Z3470,Z3470⟩⟩,⟨⟨Z683,(R Z4832 u76 76),Z683,Z683⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5437,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7734 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5011,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5726,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2876 u120 120),Z7074,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4422 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1116,(R Z5140 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R Z6342 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7222,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z459,(R Z4738 u76 76),Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5303 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2321 u61 61),Z6758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3519,Z7517,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z4882 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),(R Z5467 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2607,Z6889,Z2607,Z2607⟩,⟨Z3757,Z7777,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z5050,Z942,Z942⟩,⟨Z1819,(R Z5767 u106 106),Z1819,Z1819⟩,⟨(R u121 Z2953 121),(R Z7105 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4473 u100 100) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5181 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z6526 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1375,(R Z5347 u90 90),Z1375,Z1375⟩,⟨Z2415,Z6787,Z2415,Z2415⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z758,(R Z4921 u90 90),Z758,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5594 u100 100) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2646,Z6910,Z2646,Z2646⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4954 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),(R Z5639 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,(R Z6993 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z194,Z4193,Z194,Z194⟩,⟨(R Z1044 u29 29),(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1925,Z5856,Z1925,Z1925⟩,⟨(R u121 Z3059 121),Z7160,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4566 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1191 56),Z5221,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3425,Z7418,Z3425,Z3425⟩⟩,⟨⟨Z654,(R (R (R Z4797 u76 76) u90 90) u124 124),Z654,Z654⟩,⟨(R u93 Z1476 93),(R Z5391 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u112 Z2489 112),Z6834,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3649,(R Z7689 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3988 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,(R (R Z4992 u100 100) u106 106),Z871,Z871⟩,⟨Z1714,(R (R Z5694 u100 100) u117 117),Z1714,Z1714⟩,⟨(R u56 Z2833 56),Z7048,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z288,(R Z4311 u90 90),Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5117 u84 84) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1962,Z6074,Z1962,Z1962⟩,⟨(R (R Z3233 u61 61) u64 64),Z7194,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4691,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5267,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z6743,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3489,Z7468,Z3489,Z3489⟩⟩,⟨⟨Z692,(R (R (R Z4839 u76 76) u100 100) u106 106),Z692,Z692⟩,⟨(R u126 Z1546 126),(R (R Z5444 u100 100) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6862,Z2560,Z2560⟩,⟨Z3703,(R Z7743 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),(R (R Z5017 u106 106) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1763 u106 106),Z5731,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7080 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4432 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R Z5147 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,(R Z7249 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4747 u76 76) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1355,(R (R Z5315 u90 90) u100 100),Z1355,Z1355⟩,⟨(R (R Z2342 u110 110) u125 125),Z6764,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3527,(R Z7526 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1590 93),Z5482,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2612,Z6893,Z2612,Z2612⟩,⟨Z3778,Z7809,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R (R Z5057 u84 84) u90 90),Z958,Z958⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5779 u106 106) u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2961 121),Z7123,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4489 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5189 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2031,(R (R Z6562 u28 28) u52 52),Z2031,Z2031⟩,⟨Z3359,Z7300,Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z4769 u76 76),Z557,Z557⟩,⟨Z1384,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1384,Z1384⟩,⟨(R u112 (R u107 Z2428 107) 112),Z6792,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3610,(R Z7594 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z779,Z4929,Z779,Z779⟩,⟨Z1638,Z5600,Z1638,Z1638⟩,⟨Z2651,(R Z6915 u52 52),Z2651,Z2651⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5655 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6999 u28 28) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1051 93),(R (R Z5087 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u46 Z1933 46),(R Z5868 u124 124),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7170 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4582 u106 106) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1198 56),Z5239,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2145,(R Z6729 u52 52),Z2145,Z2145⟩,⟨Z3437,Z7437,Z3437,Z3437⟩⟩,⟨⟨Z663,(R Z4805 u76 76),Z663,Z663⟩,⟨(R u93 Z1487 93),(R Z5396 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z6841 u28 28),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3661,(R Z7696 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,(R (R Z5000 u100 100) u124 124),Z879,Z879⟩,⟨Z1726,(R (R Z5704 u100 100) u117 117),Z1726,Z1726⟩,⟨Z2839,Z7061,Z2839,Z2839⟩⟩,⟨⟨Z292,(R Z4322 u100 100),Z292,Z292⟩,⟨Z1106,(R Z5126 u84 84),Z1106,Z1106⟩,⟨(R Z1971 u110 110),Z6138,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3257,(R Z7200 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),Z4707,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R Z5273 u106 106) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),Z6748,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3501,(R Z7481 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4860 u76 76) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1560,(R (R Z5452 u100 100) u124 124),Z1560,Z1560⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6875,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3715,(R Z7751 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z919,(R Z5032 u117 117),Z919,Z919⟩,⟨Z1771,(R Z5743 u117 117),Z1771,Z1771⟩,⟨(R u57 Z2941 57),Z7088,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4440,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,(R (R (R Z5155 u84 84) u106 106) u124 124),Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z6410 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,(R (R Z7255 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z496,(R (R (R Z4752 u76 76) u84 84) u90 90),Z496,Z496⟩,⟨(R Z1364 u28 28),(R Z5321 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z6776,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,Z7547,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4909 u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1595 93),Z5487,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2633,Z6898,Z2633,Z2633⟩,⟨Z3803,(R Z7825 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z160,(R Z4145 u84 84),Z160,Z160⟩,⟨(R Z968 u84 84),(R Z5062 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R (R Z5785 u106 106) u117 117),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4506 u100 100) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u48 48),(R Z6622 u52 52),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3376,Z7336,Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4779 u76 76),Z621,Z621⟩,⟨Z1389,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1389,Z1389⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6804 u52 52),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3615,Z7605,Z3615,Z3615⟩⟩,⟨⟨(R Z784 u48 48),(R Z4937 u90 90),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1644,Z5607,Z1644,Z1644⟩,⟨Z2657,Z6926,Z2657,Z2657⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z799 112),(R Z4944 u90 90),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1654,(R (R Z5615 u106 106) u124 124),Z1654,Z1654⟩,⟨Z2665,(R Z6961 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z166,(R Z4172 u84 84),Z166,Z166⟩,⟨Z982,(R (R Z5069 u84 84) u117 117),Z982,Z982⟩,⟨Z1902,Z5827,Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z7147,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4521,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5207 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z6702 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7378,Z3385,Z3385⟩⟩,⟨⟨Z632,(R (R (R Z4787 u76 76) u90 90) u100 100),Z632,Z632⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5372 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2440 107),(R Z6816 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,Z7615,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3975 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4981 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z7038,Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4266 u90 90) u100 100),Z247,Z247⟩,⟨Z1077,(R Z5094 u84 84),Z1077,Z1077⟩,⟨(R Z1947 u54 54),Z5974,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z3204 126),Z7181,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4635 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5254 u100 100) u117 117),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6735,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3449,(R Z7450 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z679,(R Z4827 u76 76),Z679,Z679⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5431 u100 100),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6847 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7713,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4012 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,Z5007,Z887,Z887⟩,⟨Z1737,(R (R Z5713 u106 106) u117 117),Z1737,Z1737⟩,⟨(R (R Z2873 u117 117) u120 120),Z7069,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z297,(R Z4363 u124 124),Z297,Z297⟩,⟨Z1113,(R (R (R Z5136 u84 84) u100 100) u124 124),Z1113,Z1113⟩,⟨Z1977,(R Z6226 u52 52),Z1977,Z1977⟩,⟨(R Z3263 u125 125),(R Z7217 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z452,(R Z4734 u76 76),Z452,Z452⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5291,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u46 Z2300 46),(R Z6754 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4867 u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,(R Z5460 u117 117),Z1578,Z1578⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,⟨Z3753,(R (R Z7761 u28 28) u52 52),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4076 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z5046,Z935,Z935⟩,⟨(R Z1791 u43 43),(R Z5763 u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),Z7100,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4469 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3337,Z7269,Z3337,Z3337⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4758 u76 76) u84 84) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1372,(R (R Z5342 u90 90) u106 106),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6784,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3564,Z7583,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4917 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R (R Z5588 u100 100) u106 106),Z1614,Z1614⟩,⟨Z2643,Z6906,Z2643,Z2643⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4950 u90 90) u124 124),Z811,Z811⟩,⟨Z1659,(R Z5628 u117 117),Z1659,Z1659⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6984,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4183 u84 84) u124 124),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5075 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1922 u117 117),(R Z5834 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7155,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4539 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,Z5214,Z1184,Z1184⟩,⟨(R Z2105 u43 43),Z6715,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z647,(R (R Z4793 u76 76) u90 90),Z647,Z647⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z6829 u28 28),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3644,Z7660,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3979 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z4989 u124 124),Z859,Z859⟩,⟨Z1706,(R (R Z5683 u100 100) u117 117),Z1706,Z1706⟩,⟨(R u56 Z2829 56),(R Z7043 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z271,(R (R Z4275 u90 90) u106 106),Z271,Z271⟩,⟨(R Z1097 u30 30),(R Z5101 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1956,Z6002,Z1956,Z1956⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z402 1),Z4648,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5260,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6740,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3471,Z7463,Z3471,Z3471⟩⟩,⟨⟨Z686,(R Z4833 u76 76),Z686,Z686⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5439 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R (R Z7739 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5013 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5727,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2877 u117 117),Z7075,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4423 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,(R Z5142 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6350,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z462,(R (R Z4739 u76 76) u100 100),Z462,Z462⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5308 u117 117) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3521,(R Z7520 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4889 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1582 93),(R (R Z5469 u106 106) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2608,Z6890,Z2608,Z2608⟩,⟨Z3763,(R Z7780 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z5052 u117 117) u124 124),Z943,Z943⟩,⟨Z1822,(R (R Z5775 u106 106) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2955 121),(R Z7118 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4474 u100 100) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5182 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z6538 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,(R Z7276 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R (R Z4766 u76 76) u84 84) u124 124),Z547,Z547⟩,⟨Z1376,(R (R Z5350 u90 90) u124 124),Z1376,Z1376⟩,⟨(R (R Z2423 u43 43) u48 48),Z6788,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3572,(R Z7590 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z764,(R Z4925 u100 100),Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5596 u100 100) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z6911,Z2647,Z2647⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4955,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z5642,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6994 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4195,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R Z5080 u84 84) u90 90),Z1046,Z1046⟩,⟨(R u46 Z1926 46),(R Z5859 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7161 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4571 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5235 u100 100),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z6723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7427,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4798 u76 76) u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u93 Z1481 93),(R Z5392 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u112 Z2490 112),(R Z6837 u52 52),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3651,(R Z7690 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3989 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R Z4994 u100 100),Z873,Z873⟩,⟨Z1720,(R (R Z5696 u100 100) u124 124),Z1720,Z1720⟩,⟨(R u56 Z2834 56),Z7050,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z289,Z4317,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5119 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1963,(R Z6094 u52 52),Z1963,Z1963⟩,⟨(R (R Z3234 u61 61) u64 64),Z7195,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4695 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5269 u106 106),Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z6745,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3491,Z7469,Z3491,Z3491⟩⟩,⟨⟨Z695,(R (R Z4848 u76 76) u100 100),Z695,Z695⟩,⟨Z1553,(R Z5446 u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6864,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3708,(R (R Z7746 u28 28) u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5019 u106 106) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5739 u117 117),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7082,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4437,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R (R Z5149 u84 84) u106 106),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z6394 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4749 u76 76) u124 124),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1358,(R Z5316 u90 90),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6769 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3528,(R (R Z7529 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4905 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1591 93),Z5483,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩,⟨Z3780,(R Z7810 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z141,(R Z4131 u84 84),Z141,Z141⟩,⟨(R Z964 u84 84),(R Z5058 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5781 u106 106) u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2962 121),(R Z7129 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4490 u100 100),Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5192 u84 84) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2036 56),(R Z6594 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3372,Z7313,Z3372,Z3372⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4771 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1386,(R (R Z5355 u90 90) u100 100),Z1386,Z1386⟩,⟨(R u112 Z2429 112),(R Z6796 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3611,(R (R Z7595 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R Z780 u48 48),Z4931,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1640,Z5603,Z1640,Z1640⟩,⟨Z2652,Z6920,Z2652,Z2652⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4962 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5659 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2815 126),Z7002,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4247 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5089 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u46 Z1935 46),(R (R Z5871 u117 117) u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7172 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4583 u106 106) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1200 56),Z5241,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u46 Z2154 46),Z6731,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3441,Z7439,Z3441,Z3441⟩⟩,⟨⟨(R u46 Z665 46),(R Z4807 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u93 Z1490 93),(R Z5403 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2500 112),(R Z6842 u28 28),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3663,Z7698,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3999 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z5001 u100 100),Z882,Z882⟩,⟨Z1729,(R (R Z5707 u100 100) u124 124),Z1729,Z1729⟩,⟨Z2842,Z7063,Z2842,Z2842⟩⟩,⟨⟨Z293,(R Z4323 u100 100),Z293,Z293⟩,⟨Z1108,(R (R Z5127 u84 84) u100 100),Z1108,Z1108⟩,⟨(R Z1972 u110 110),Z6142,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3258 u125 125),Z7202,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4715 u117 117) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5275 u106 106) u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2241 107),Z6749,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4862 u76 76) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1562,(R Z5453 u100 100),Z1562,Z1562⟩,⟨Z2589,(R Z6876 u52 52),Z2589,Z2589⟩,⟨Z3733,(R (R Z7752 u28 28) u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R Z5034 u124 124),Z922,Z922⟩,⟨(R Z1787 u43 43),Z5746,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),Z7090,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4445,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R (R Z5156 u84 84) u106 106),Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6422,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3327,Z7258,Z3327,Z3327⟩⟩,⟨⟨Z499,(R (R Z4753 u76 76) u84 84),Z499,Z499⟩,⟨(R Z1365 u28 28),(R Z5322 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6779,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3546,(R Z7550 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),(R Z4910 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1597,(R Z5495 u117 117),Z1597,Z1597⟩,⟨(R Z2634 u52 52),(R Z6899 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3805,Z7826,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z161,(R Z4147 u84 84),Z161,Z161⟩,⟨Z969,(R (R Z5063 u84 84) u106 106),Z969,Z969⟩,⟨Z1893,(R (R Z5788 u106 106) u124 124),Z1893,Z1893⟩,⟨Z3018,(R (R Z7135 u28 28) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4509 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5197 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2058 112),Z6634,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3378,(R Z7355 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4780 u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1390,(R (R Z5362 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u112 Z2435 112),(R Z6808 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3616,Z7607,Z3616,Z3616⟩⟩,⟨⟨Z787,(R Z4939 u90 90),Z787,Z787⟩,⟨Z1646,(R Z5609 u106 106),Z1646,Z1646⟩,⟨Z2658,Z6931,Z2658,Z2658⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33163 ok33163)
