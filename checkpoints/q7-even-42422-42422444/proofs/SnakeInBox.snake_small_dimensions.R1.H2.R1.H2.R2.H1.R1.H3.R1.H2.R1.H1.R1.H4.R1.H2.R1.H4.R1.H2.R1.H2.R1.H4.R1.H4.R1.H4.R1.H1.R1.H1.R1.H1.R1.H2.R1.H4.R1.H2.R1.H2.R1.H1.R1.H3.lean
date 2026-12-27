import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 936859785516154954) (lf 57349)) (node (lf 2885984291) (lf 8043699234030272217112) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 14630469704) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219142) (lf 738665110377365512) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292748) (lf 116553870278696) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523156041) (lf 1026937269984591944) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1138740) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1008900880974020652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332377) (lf 1103489669972656136) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310388927) (lf 7453367392674450538516) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119307280507017) (lf 1008922873824018516) (lf 119307280507017) (lf 119307280507017)) (node (lf 21475369022) (lf 1035944469373550644) (lf 21475369022) (lf 21475369022)) (node (lf 15101321435) (lf 134704671424600) (lf 15101321435) (lf 15101321435)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3391835) (lf 999906875724578884) (lf 1335429)) (node (lf 55528894275589) (lf 9372062965723380514840) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698504387) (lf 136353669906516) (lf 14698504387) (lf 14698504387)) (node (lf 15235375275) (lf 7674638242969750470664) (lf 15235375275) (lf 15235375275))) (node (node (lf 1663115) (lf 10201653272) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 1026940568519524392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 8265096220299510841420) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 828759097855049740) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 100064618414134) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8486484153190006341676) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 1103496267310956556) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248821441) (lf 7969732112650693017622) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698143899) (lf 1117019160485757030) (lf 14698143899) (lf 14698143899)) (node (lf 9445602264933595545776) (lf 119858981978166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348688) (lf 1103500669518282826) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 105557411659816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 139654620758136) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089199) (lf 7674728314962298044424) (lf 2089199) (lf 2089199))) (node (node (lf 139271) (lf 9060122664) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 954857684640104492) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 9372062994310682837068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 6124994653782087483412) (lf 2023607) (lf 2023607))) (node (node (lf 10268876933) (lf 15033524320) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 12885426228) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 134702523695130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 882787995034877974) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 8486276976612030644248) (lf 14832279693) (lf 14832279693)) (node (lf 55530505183301) (lf 1026920777310076982) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005191888) (lf 6051198663690790535176) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473717) (lf 101166478835754) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 12885426216) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 2105553) (lf 6051198665889813790732) (lf 2105553) (lf 2105553))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 112161729380396) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834291348) (lf 9372063002007264231514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 7969741118750436147220) (lf 893021) (lf 893021))) (node (node (lf 12282224791) (lf 116557561364552) (lf 12282224791) (lf 12282224791)) (node (lf 11732417495893667069982) (lf 112155286896692) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305051) (lf 1103489671985922086) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 972862187813519386) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 123155503644696) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 9150593966940080570422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382426180) (lf 7231799291609604079624) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178821) (lf 882809992917844030) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 1071971072872398928) (lf 548869)) (node (lf 12013838499) (lf 8412670144302153367576) (lf 12013838499) (lf 12013838499)) (node (lf 12101460469257547055112) (lf 16643981384) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15504007335) (lf 828753600028393480) (lf 15504007335) (lf 15504007335))) (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 139646433034280) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 1008926169741606984) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 112155286732811) (lf 1450129) (lf 1450129)) (node (lf 30239992635415) (lf 7822338316140471222316) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1103500665089097736) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153061708850118846) (lf 936830091722801172) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14563877013) (lf 1117009264881107028) (lf 14563877013) (lf 14563877013)) (node (lf 12953575613) (lf 1026940568519524404) (lf 12953575613) (lf 12953575613)) (node (lf 14967070927) (lf 134702925660222) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 882795691616272420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8191327254005001420868) (lf 1597575)) (node (lf 94569074278532) (lf 864785690750451752) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 126458467762266) (lf 44535388921869) (lf 44535388921869)) (node (lf 15168258218) (lf 101164197134344) (lf 15168258218) (lf 15168258218))) (node (node (lf 81000834017446539126980612) (lf 83572212432920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 1117015860944044072) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8265123241897275113548) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 101164465569804) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554264) (lf 134702523645972) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907))) (node (node (lf 1269909) (lf 83567715876888) (lf 1269909) (lf 1269909)) (node (lf 5570601027) (lf 136351656640566) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 5460866824533992112136) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326251) (lf 1071957877524906022) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 119852807651368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026926274868215872) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 909801896486158344) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 100064886702120) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 1035922479140732972) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 9150566961834990714964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 675621312663830548) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 14630469684) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 1103478676735262756) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 936831191234428950) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 83567715975192) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024067) (lf 7010429355525432049672) (lf 6913024067) (lf 6913024067)) (node (lf 3408183) (lf 882806693846089776) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 14630469672) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 9150566950839874437184) (lf 6375989323) (lf 6375989323)) (node (lf 140753461969072) (lf 828743704692031500) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 125355869110316) (lf 12953460881) (lf 12953460881)) (node (lf 14967054487) (lf 9372063005305799114848) (lf 14967054487) (lf 14967054487)) (node (lf 2105533) (lf 792714902975676436) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 123154631229512) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117039) (lf 126450682888244) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305045) (lf 1103500667370799146) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7969741127546529169444) (lf 3162391) (lf 3162391))) (node (node (lf 1581215) (lf 139648178307096) (lf 1581215) (lf 1581215)) (node (lf 12027628456416746422278) (lf 9371981917422762115126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382180388) (lf 8191029983444245594120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211591) (lf 999903583229689918) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 882809985267433534) (lf 548875)) (node (lf 15235080355) (lf 8486484142194890063896) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 123158993305676) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 83572548509830) (lf 9060024331) (lf 83572548509830) (lf 83572548509830)) (node (lf 103915460059277) (lf 1026932871938015272) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 1035951066443415624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 125353386082356) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 9371864818334892130348) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210304249880) (lf 1103463281961631756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105599) (lf 7674755343157132083220) (lf 2105599) (lf 2105599))) (node (node (lf 14563877001) (lf 1026943869403299936) (lf 14563877001) (lf 14563877001)) (node (lf 17248559295) (lf 1144037459110920244) (lf 17248559295) (lf 17248559295)) (node (lf 140202699612319) (lf 1103496271069052996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 7969930278730879074340) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3440993) (lf 999917870841004102) (lf 1335443)) (node (lf 1026915284114751620) (lf 981879282806915112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 126458870415456) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 999900281473581064) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758505101) (lf 981868290979348504) (lf 13758505101) (lf 13758505101)) (node (lf 7449468971) (lf 1144039658134208552) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9371927886321861476428) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 855760899712466956) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 1138760) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 9371981911925203976236) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 936830094608564244) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163))) (node (node (lf 10403094669) (lf 774702702281457688) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 8043645207327418089526) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 6272523563778688778248) (lf 17248821471) (lf 17248821471)) (node (lf 3522861) (lf 7969876236634862157862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 136347495333928) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 7969903241739952013320) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187975) (lf 112159246352424) (lf 1187975) (lf 1187975)) (node (lf 26941055115281) (lf 819749695013699628) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510599237829) (lf 9371954912317672259668) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249018073) (lf 828752501322055700) (lf 17249018073) (lf 17249018073))) (node (node (lf 10256524826167014998022) (lf 17046790270) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261784) (lf 16643981364) (lf 136352328261784) (lf 136352328261784)) (node (lf 999919527894007962) (lf 134701180829732) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 8781623039076013375510) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 100065759117336) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 8043735279319965663286) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7674512142180183867400) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 1071957878195994672) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 16643981352) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 864785691287486508) (lf 3557187603) (lf 3557187603)) (node (lf 122060287918230) (lf 1103463281693196296) (lf 122060287918230) (lf 122060287918230)) (node (lf 140753864720572) (lf 882806691967041556) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1261056275853246472) (lf 136348770959432) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864796144030826654) (lf 981896874993221684) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810645) (lf 1103492971191943216) (lf 1810645) (lf 1810645)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 1843353) (lf 918817891968155672) (lf 1843353) (lf 1843353)) (node (lf 12027736546106338197510) (lf 119859653066816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099004218327990436) (lf 7969687068957837836296) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 972885284000301124) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 972881979022819390) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 9371954879332323426328) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980291) (lf 119860995244116) (lf 13758980291) (lf 13758980291)) (node (lf 16644882660) (lf 7969759126551875895304) (lf 16644882660) (lf 16644882660))) (node (node (lf 614411) (lf 123154362793995) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 1035944469373550632) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432081) (lf 1144039658134208584) (lf 14027432081) (lf 14027432081)) (node (lf 958565) (lf 747674508655378444) (lf 958565) (lf 958565))) (node (node (lf 3422740499) (lf 136348502523956) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503480342) (lf 9150539918246993887276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368537) (lf 134702523580428) (lf 14564368537) (lf 14564368537)) (node (lf 17249018081) (lf 8191327227616722354196) (lf 17249018081) (lf 17249018081))) (node (node (lf 1270031589404983306) (lf 1144037459715145824) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526449) (lf 105565330604086) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 134704670638150) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 7969786164642314584102) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 1116987273641295912) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928551661581) (lf 136354743648356) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493358686254) (lf 7674701293364533772296) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 112711552835717) (lf 1026904284635267083) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 11543150636) (lf 11879702699) (lf 11879702699)) (node (lf 51132995624981) (lf 8486529206778466173004) (lf 51132995624981) (lf 51132995624981)) (node (lf 2089207) (lf 936825693676290060) (lf 2089207) (lf 2089207))) (node (node (lf 10182981044251920580612) (lf 14228217940) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 918834384642424884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 134700241305622) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 1810581) (lf 7822194189957278826520) (lf 1810581) (lf 1810581)) (node (lf 15235375299) (lf 918834384642572342) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 630578719320277000) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309873) (lf 999890383050162214) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 954863182198259752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 990904631520952460) (lf 9371864829330008408128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105583) (lf 8781623031379431981064) (lf 2105583) (lf 2105583))) (node (node (lf 1302667) (lf 123154362794024) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 8412535047308448284716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 9372062998708729348180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507))) (node (node (lf 100615582834835) (lf 1116998269764829248) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1103478676869480486) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 909828290133966874) (lf 3260687) (lf 3260687))) (node (node (lf 1826975) (lf 10201137176) (lf 1826975) (lf 1826975)) (node (lf 1026937276964839618) (lf 9371900852629469298742) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859779) (lf 6051207670890045292552) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 936845484885590064) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403964941) (lf 1008911876090232872) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 1035940071326974024) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1144008871808172043) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 8486367059599694495788) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254830104726) (lf 1103473177297993736) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902529086) (lf 972878684514615316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893321) (lf 1117004866834595916) (lf 10268893321) (lf 10268893321)) (node (lf 9371810785588483047582) (lf 1144026463994478644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701903) (lf 134703329247300) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490073) (lf 7969786163542802956324) (lf 3490073) (lf 3490073))) (node (node (lf 12953264273) (lf 1026904284635660312) (lf 12953264273) (lf 12953264273)) (node (lf 48933703852103) (lf 136352327729216) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 6493992579054663139336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 114361557975110) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 972888582535184458) (lf 90117)) (node (lf 2886000675) (lf 8265060162915189489688) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 15033172040) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012121219110) (lf 7674584199774221926408) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 123151745351720) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 1035944469373550664) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 105557411659787) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 1026915279751938092) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 134699301781512) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310257855) (lf 7674728321559367811092) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119309428007063) (lf 1026937272333533268) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926223028272) (lf 1117009263874179124) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 118759604838488) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 972878685588357156) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3440987) (lf 7969903274725300846660) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 94561490010152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043708269824413548682) (lf 139652204838996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761226) (lf 7969786148149640167432) (lf 15973761226) (lf 15973761226))) (node (node (lf 1155085) (lf 10200743947) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 8412670172889455689804) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 792710504929165324) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 954863185621057590) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 9150566939844758159404) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493337) (lf 1103500665357533196) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 774702701744554008) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1103512764146368586) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 4832264232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 918839882200711232) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958095) (lf 7969876220142187741192) (lf 1958095) (lf 1958095))) (node (node (lf 253969) (lf 3489988619) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 981879282806980652) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 8265123246295321624660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 6493929535256949604372) (lf 2039929) (lf 2039929))) (node (node (lf 14295441557) (lf 15301640203) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 589876) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1103489671180615706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681))) (node (node (lf 990895282450497676) (lf 9150359763266782461976) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 55531042054213) (lf 1116992771199664182) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 6124985639985762959368) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 936849888971980842) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 589864) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 8265123235300205346880) (lf 6376005711) (lf 6376005711)) (node (lf 2105521) (lf 6124985642184786214924) (lf 2105521) (lf 2105521))) (node (node (lf 1695879) (lf 136348770959400) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 116559775957036) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054547) (lf 9150612004428334268512) (lf 14967054547) (lf 14967054547)) (node (lf 1711434936395595868) (lf 7231889370199221420052) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6715326495144419672198) (lf 119855827861576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96114251527134608588390430) (lf 116553870278708) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853205) (lf 1103496269055787046) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 828753601907441700) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 125354526933016) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 9371954895824997842998) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13134604257418382426148) (lf 675614715594063880) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195205) (lf 104465953243198) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 999917876880851032) (lf 286727)) (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039078920) (lf 17046683720) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911015) (lf 7010510420318724866056) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3473791) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 954875276826345512) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1117012562409111624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 693631313126834188) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 116557292929076) (lf 1712273) (lf 1712273)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 1103503963624030216) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153061708849987774) (lf 972858889278636052) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 119307280490633) (lf 1144030862041055239) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691389105) (lf 1035947767908483124) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587355) (lf 1103496270666399806) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 7969876235535350530084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3342687) (lf 8781623064364780814404) (lf 1204363)) (node (lf 125355869642914) (lf 94562832187432) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 136354072559706) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 909828288926007304) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9887797121270329483274) (lf 918817895927611416) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449485359) (lf 1144037459110920232) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 8412697194487219961932) (lf 1794259) (lf 1794259)) (node (lf 8523800679) (lf 936849886958714892) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 12885426187) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 9371954890327439704108) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 828759098526138390) (lf 3252619) (lf 3252619))) (node (node (lf 1269901) (lf 981868287690604568) (lf 1269901) (lf 1269901)) (node (lf 5033746499) (lf 139650191573046) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 5682227753418909384712) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 7231979452087373643814) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 123151745187880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 1116998268757803072) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 936823494653034504) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 327691) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1116987273641361452) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 9371927890719907987540) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307144792) (lf 7674521155976508391444) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 30238247673875) (lf 16643981323) (lf 30238247673875) (lf 30238247673875)) (node (lf 1116998273120780440) (lf 15033172020) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253867162) (lf 134702523777060) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 972859988790263830) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 954846689523826712) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 8412634131997808754742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024035) (lf 7231790284410349322248) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 101166881488944) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 15033172008) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 8412724209487914467392) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 7010429357724455305228) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 126455380754476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 9371981942711529554020) (lf 14967005335) (lf 14967005335)) (node (lf 2007261) (lf 7674638249566820237332) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 125353386082376) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117023) (lf 136347495497780) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 134702523875376) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 6494019616045590200356) (lf 3211543) (lf 3211543))) (node (node (lf 1843359) (lf 8043645190834743672856) (lf 1843359) (lf 1843359)) (node (lf 98531217785703672605851654) (lf 12885491776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 828747002958528520) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 107764488126532) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 7674728344649111994430) (lf 286739)) (node (lf 12013887651) (lf 8412724187497681911832) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 125358016593996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16711999717) (lf 7969741112153366380552) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 94567060045835) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 981901273039798312) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 1117015860944044104) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 828752500785184780) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 125351036878859) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8043735273822407524396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900403601361141784) (lf 666609718919331852) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249067233) (lf 7969930269934786052116) (lf 17249067233) (lf 17249067233))) (node (node (lf 14564139161) (lf 1026943867054456843) (lf 14564139161) (lf 14564139161)) (node (lf 106115557171377) (lf 1117018059967332404) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587343) (lf 1103500669115629636) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8781623070961850581072) (lf 1597587)) (node (lf 125355869642884) (lf 1008900880973791272) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 136354475212896) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1071957875511640072) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1008889888475185176) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1117019159478976552) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 8412724216084984234060) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 882782497476739084) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122323) (lf 13690830859) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 9372062976718496792620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 1103478675795738646) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3350935) (lf 855785094336987158) (lf 3350935) (lf 3350935))) (node (node (lf 12684845205) (lf 94568200896536) (lf 12684845205) (lf 12684845205)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 6493884492663606050824) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 909818389160575014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 139646432870440) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 8412634137495366893632) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 7969930263337716285448) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302673) (lf 116557292929064) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 7527091331768779194412) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 9150611997831264501844) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249018041) (lf 7010501419716539875348) (lf 17249018041) (lf 17249018041))) (node (node (lf 10256632912558071889926) (lf 981890281211904064) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953559213) (lf 17046683700) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1103492970386636836) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 8043600154838469885976) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7969660047360073564168) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 855780690921766960) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 17046683688) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 954875276826345544) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7674512144379207122956) (lf 1007715) (lf 1007715))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 7527136367765052981292) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568621060246) (lf 666607519896076296) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2089087) (lf 101165002440724) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 139647037456456) (lf 10268893333) (lf 10268893333)) (node (lf 1144019871287656622) (lf 1008918473160097844) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810637) (lf 1103496269726875696) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 7010555471708161441828) (lf 3326231) (lf 3326231))) (node (node (lf 1581201) (lf 954846689523990552) (lf 1581201) (lf 1581201)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 999906881764573252) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7969930293024530235454) (lf 1106053)) (node (lf 55528357437477) (lf 9371972893730832941080) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698520779) (lf 123159530176596) (lf 14698520779) (lf 14698520779)) (node (lf 16040878283) (lf 828759097586614280) (lf 16040878283) (lf 16040878283))) (node (node (lf 1155211) (lf 83571943735320) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1117009263874179112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 1144040757645852744) (lf 15101206673) (lf 15101206673)) (node (lf 958549) (lf 7453232280287582666764) (lf 958549) (lf 958549))) (node (node (lf 5570224147) (lf 139647305891892) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091763) (lf 9371900847131911159852) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 1103489670241091596) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 693636810684973078) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404368998033136959498) (lf 1035953267681312868) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197695665) (lf 12214403126) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 134705073340486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 855785095410728998) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 1144008871808172072) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 139653278580836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648386740299874350) (lf 7969849198544423469064) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 13758734477) (lf 1035911486239457304) (lf 13758734477) (lf 13758734477)) (node (lf 11879702695) (lf 864785690750517292) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 9150611993433217990732) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 972854491232124940) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981059645284720644) (lf 14630469643) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 954863182198259764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 1103492969447112726) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 972878684648833046) (lf 3383707) (lf 3383707))) (node (node (lf 1548429) (lf 8043555118842196099096) (lf 1548429) (lf 1548429)) (node (lf 1017928978064244931) (lf 954863182198407222) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101272273) (lf 7674476113383164837896) (lf 15101272273) (lf 15101272273)) (node (lf 3375413) (lf 7969930279830390702118) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 1333088032240467976) (lf 981884780365135912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990906280989720716) (lf 8043735284817523802176) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958097) (lf 8781650052977196253192) (lf 1958097) (lf 1958097))) (node (node (lf 1433739) (lf 125353386082344) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 8486322023603420708908) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406036) (lf 9150593986731289870426) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 7231871355800711905300) (lf 1007707) (lf 1007707))) (node (node (lf 10268893331) (lf 112155286896647) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956087) (lf 1008911876090232884) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 101166210785318) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 936849887898239002) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 112160387203096) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 8412697182392592056374) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859747) (lf 6124994647185017716744) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 972874282441424944) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 1026926274868150312) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1117004865827602504) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 675616914617319436) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1144008872681259052) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 918828887084433452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 1103478674856214536) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1071957876316946452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 981901276059746388) (lf 12416393367) (lf 12416393367)) (node (lf 1144019320927797406) (lf 981901273039798324) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701855) (lf 16443179078) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 855785095276511268) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880251703440) (lf 1116976278525247512) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 44535120453641) (lf 139650862661696) (lf 44535120453641) (lf 44535120453641)) (node (lf 65428391780423) (lf 828752500516749320) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195211) (lf 118759604551750) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 972891881070067792) (lf 155653)) (node (lf 11208532131) (lf 8412634115505134338072) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 15301640264) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400238163494748198) (lf 7969732104954111623176) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 125351037042728) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 1117009263874179144) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 9060286516) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 1116987273641525292) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972287513) (lf 1103492968507588616) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203773386943) (lf 8781532965983954173972) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876937) (lf 1026937269984591883) (lf 10268876937) (lf 10268876937)) (node (lf 21475369008) (lf 1144030862041055284) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195679) (lf 134705074077790) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 999900283352629284) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3490139) (lf 7969930296323065118788) (lf 1204359)) (node (lf 125905692565667) (lf 819749693805658152) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 123159932829786) (lf 1679437) (lf 1679437)) (node (lf 15973761194) (lf 855785093397463048) (lf 15973761194) (lf 15973761194))) (node (node (lf 9887652990688889487364) (lf 10201686040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 1117012562409111592) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8486457149184428113996) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 855785093665898508) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026649) (lf 1103464382010146836) (lf 136903762026649) (lf 136903762026649)) (node (lf 3187075) (lf 747680006213517334) (lf 3187075) (lf 3187075))) (node (node (lf 120407194820755) (lf 83566373699608) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 1103500669920936016) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260715) (lf 972878685722574886) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 112155286732840) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 954868679756546112) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 8191237149027105013768) (lf 1958063) (lf 1958063))) (node (node (lf 385041) (lf 100064618266664) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1008900880973856812) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 8412697198885266473044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 828744804740546580) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 15301959780) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184537) (lf 13690830900) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 1103492969715548186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 7969876227838769135638) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 9371720692151699734552) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1144014369366540342) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 972878685991010346) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 1342097980676988938) (lf 13690830888) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7449747535) (lf 8412697187890150195264) (lf 7449747535) (lf 7449747535)) (node (lf 1712305) (lf 6272559594774731063308) (lf 1712305) (lf 1712305))) (node (node (lf 1433759) (lf 139646432772107) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 119858310889516) (lf 12953460909) (lf 12953460909)) (node (lf 14564352151) (lf 9371972933313251541088) (lf 14564352151) (lf 14564352151)) (node (lf 2105589) (lf 828759098391920660) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 123154362794056) (lf 1253401) (lf 1253401)) (node (lf 11732696719070564040734) (lf 119852807815220) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853197) (lf 1103500667102363686) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 7231871364596804927524) (lf 3277077) (lf 3277077))) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 8486529194683838267446) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604253569890156580) (lf 7674521149379438624776) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342661) (lf 936853188446388286) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 1071975470918910040) (lf 155659)) (node (lf 11476983971) (lf 9371900836136794882072) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 7231871349203642138632) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174032212100) (lf 3539327) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059301) (lf 981896874993221672) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 1144034160575987784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 119856096297012) (lf 14027202705) (lf 14027202705)) (node (lf 65425170161703) (lf 8412634126500250615852) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769369) (lf 1103512759717183496) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061708313116862) (lf 999880487445512212) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119309428007061) (lf 1026940568519524363) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575609) (lf 1026943867054456884) (lf 12953575609) (lf 12953575609)) (node (lf 14967070879) (lf 1103500668712976446) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 936838887815823396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3375457) (lf 972891874627551302) (lf 1335435)) (node (lf 1026915284114751620) (lf 918828887084204072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 139652607492186) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 936849886690279432) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270128132100) (lf 954846692946640920) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154468903) (lf 1035953265466703912) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 8486484170782192386124) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 972878683977744396) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1105992) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 9150611975841031946284) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 134700107087892) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 792716002487304214) (lf 3260675) (lf 3260675))) (node (node (lf 1548443) (lf 1008889885857480728) (lf 1548443) (lf 1548443)) (node (lf 5570617411) (lf 864791188845625398) (lf 5570617411) (lf 5570617411)) (node (lf 15101321433) (lf 6051162634893771505672) (lf 15101321433) (lf 15101321433)) (node (lf 3440941) (lf 855775193363628070) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 125351036878888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 972852292208869384) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590002182) (lf 1138728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1144008871808237612) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 8412724220483030745172) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130777) (lf 693635711173345300) (lf 16712130777) (lf 16712130777))) (node (node (lf 30238650343447) (lf 16644137080) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475160) (lf 15301640244) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253801626) (lf 101166076616740) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 7969930271034297679894) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1008889885857579032) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 8486421108292781178934) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 666607516339306504) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 936849889374634032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 15301640232) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 94562832187403) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 136350985551916) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 1103458883646619656) (lf 16577716375) (lf 16577716375)) (node (lf 2007229) (lf 7969786154746709934100) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 126452897726536) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551833775) (lf 139646433034292) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843421) (lf 1103489672657010736) (lf 1843421) (lf 1843421)) (node (lf 3227927) (lf 828755800930730020) (lf 3227927) (lf 3227927))) (node (node (lf 1253521) (lf 8265006119719660945432) (lf 1253521) (lf 1253521)) (node (lf 12027736542807803314182) (lf 112163071557696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789605) (lf 7231817306008113594376) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 909834889216999492) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7969876249829001691198) (lf 548883)) (node (lf 15235113123) (lf 8486511163792654336024) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 136353133035596) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040039) (lf 8191102041038283653128) (lf 2040039) (lf 2040039))) (node (node (lf 221195) (lf 100064618266635) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1008922871206674472) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 1144037459110920264) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 738667309400621068) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570207763) (lf 125353654517812) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 1103472078054785036) (lf 15101272277) (lf 15101272277)) (node (lf 17249067201) (lf 8191291198819703324692) (lf 17249067201) (lf 17249067201))) (node (node (lf 7969822186296669536392) (lf 1035951068658057312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559225) (lf 1144039658134208564) (lf 12953559225) (lf 12953559225)) (node (lf 17114587295) (lf 1103512763743715396) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1026915279751708712) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 139653010145376) (lf 51132727140365) (lf 51132727140365)) (node (lf 69826438291535) (lf 7231979435594699227144) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988677) (lf 1008889888743620632) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 1144050653250650152) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 9150593979034708475980) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 7969876222341210996748) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 13691347020) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 12214255668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 134702523662358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 882806692101259286) (lf 3449251) (lf 3449251))) (node (node (lf 1220749) (lf 774702703623634968) (lf 1220749) (lf 1220749)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 15101305049) (lf 828739306377019400) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 936839987327451174) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 12214255656) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 8486421113790339317824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 8191291192222633558024) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 119855827861544) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 7822239236948668891180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 9371972926716181774420) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711884985) (lf 738671707447132180) (lf 16711884985) (lf 16711884985))) (node (node (lf 10256632915856673923078) (lf 1008911878707740736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581245) (lf 105557948629044) (lf 1581245) (lf 1581245)) (node (lf 6510321755) (lf 1103496268921569316) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 882806692369694746) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 8412535036313332006936) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 8412670160794827784246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 8191020976244990836744) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 882802288686039088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293829) (lf 3375485) (lf 22541129293829) (lf 22541129293829)) (node (lf 26941055131661) (lf 918839882200645672) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1008918473160097864) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 7969660049559096819724) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 1026915279751708683) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 8043645201829859950636) (lf 12282388627) (lf 12282388627)) (node (lf 135254427451542) (lf 1103464381204840456) (lf 135254427451542) (lf 135254427451542)) (node (lf 69826438225983) (lf 909828289731313684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 981896874993221643) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287656606) (lf 1026932871938015284) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 792723699068698660) (lf 3408153) (lf 3408153))) (node (node (lf 1843345) (lf 981868287690866712) (lf 1843345) (lf 1843345)) (node (lf 48933166964805) (lf 125357211287616) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365639) (lf 6125057697579801018376) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 1071964475802632260) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 936856480001867844) (lf 1138821)) (node (lf 55528894308389) (lf 9150620972045170425880) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198019) (lf 125358553464916) (lf 13893198019) (lf 13893198019)) (node (lf 16040878251) (lf 7231916385199915925512) (lf 16040878251) (lf 16040878251))) (node (node (lf 1269899) (lf 83571943833624) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 1144030862041055272) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322190992) (lf 1144050653250650184) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 828755799320117260) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 12214255627) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8265123224305089069100) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 134699570216972) (lf 15101272217) (lf 15101272217)) (node (lf 2105569) (lf 738672806958759958) (lf 2105569) (lf 2105569))) (node (node (lf 10404368998033136959498) (lf 1144039658134208519) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17248559289) (lf 112162400469046) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 134706147213382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522857) (lf 882806693175001126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 100059182432296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 136354877866086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 8191210127429340741640) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046280383705464964) (lf 1116976279532273688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 94562832252972) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 9371972922318135263308) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 8781559983183671934988) (lf 2023655) (lf 2023655))) (node (node (lf 10268876947) (lf 14630871130) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 1026920777309929524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1103496267982045206) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 1071957876451164182) (lf 3178761) (lf 3178761))) (node (node (lf 1810573) (lf 8264916047727113371672) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 981884780365283382) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 7969624018563054534664) (lf 17248821465) (lf 17248821465)) (node (lf 3391797) (lf 8781623047872106397734) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508168) (lf 1026920777309929512) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 5534689831825006821388) (lf 1958065) (lf 1958065))) (node (node (lf 1695883) (lf 126450682626055) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 105564659515436) (lf 106114751783085) (lf 106114751783085)) (node (lf 9002984002601856041108) (lf 9371954915616207143002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 747678906701889556) (lf 1007725) (lf 1007725))) (node (node (lf 12282175639) (lf 116557292929096) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956079) (lf 1026926274868150324) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 134702523793446) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 972878684917268506) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 9150566945342316298294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 6493929528659879837704) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 999895880608301104) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068262641749675245580) (lf 1035933474257109032) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1144026463994478664) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 100064618266676) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703188) (lf 954857684640268332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 134702523547656) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358756543) (lf 855765297758978068) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14563877015) (lf 981901273039798283) (lf 14563877015) (lf 14563877015)) (node (lf 1581121) (lf 1008922871206674484) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 134703731900490) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 882806693040783396) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1143997876692123672) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 13690830920) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 7010501413119470108680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 122058139484230) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 999913478834339920) (lf 286725)) (node (lf 11476967587) (lf 8486421091800106762264) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039095364) (lf 15435874376) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911075) (lf 8191093033839028895752) (lf 16040911075) (lf 16040911075))) (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 136347495497768) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388905489) (lf 1144030862041055304) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007219) (lf 7010456379322219577356) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 4832264203) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680279) (lf 1144008871808401452) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865689) (lf 1103496267042521096) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061708850118878) (lf 909808493555925012) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12416393365) (lf 1035944471588290644) (lf 12416393365) (lf 12416393365)) (node (lf 106115691421881) (lf 1008926169741606964) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114603743) (lf 134706147819630) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 1071957877390688292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3277151) (lf 8191291225207982391364) (lf 1335431)) (node (lf 125905692565637) (lf 11543085096) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 125358956118106) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973564586) (lf 882806691161735176) (lf 15973564586) (lf 15973564586))) (node (node (lf 9887797105876965343236) (lf 83571943997464) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8486511174787770613804) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930329) (lf 1103466581033435156) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195139) (lf 7674593214670058078230) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 10200875032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 126456051843126) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212121) (lf 1103503968455868496) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 116553870114856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 1008911876090298432) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 8781532959386884407304) (lf 17114718439) (lf 17114718439))) (node (node (lf 253963) (lf 100059182333963) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 1026915279751774252) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 8486484175180238897236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 7231799298206673846292) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954846693886673028) (lf 15435874315) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897432) (lf 14227767348) (lf 105565532897432) (lf 105565532897432)) (node (lf 120410684874907) (lf 1103473179177041956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 909809593067552790) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 10200973336) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 7822338321638029361206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806339) (lf 828743704423596040) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 855785096081817648) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 1342097980609806346) (lf 14227767336) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 17248690353) (lf 6493920523659648335884) (lf 17248690353) (lf 17248690353))) (node (node (lf 1695903) (lf 94561490010123) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 123156845821996) (lf 11879686289) (lf 11879686289)) (node (lf 16577716441) (lf 9150621011627589025888) (lf 16577716441) (lf 16577716441)) (node (lf 2105565) (lf 7231916391796985692180) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 123151745351691) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 123151745351732) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810651) (lf 134702523826218) (lf 1810651) (lf 1810651)) (node (lf 3326229) (lf 747687702794911780) (lf 3326229) (lf 3326229))) (node (node (lf 1302681) (lf 136349643374616) (lf 1302681) (lf 1302681)) (node (lf 56630151028807) (lf 9371972910223507357750) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 7969669054559328321544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 972881985465417790) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 1071978769453793374) (lf 286731)) (node (lf 12013854883) (lf 8412697165899917639704) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 747672309632122888) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 83572078723204) (lf 83571943604235) (lf 83572078723204) (lf 83572078723204)) (node (lf 95119232770189) (lf 1008918473160097832) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 1026943867054456904) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 8191048000041778364428) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 123154362794036) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 9150503889449974857772) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426767385) (lf 666609718516678668) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067257) (lf 1071938082557181972) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393353) (lf 1144034160575987723) (lf 12416393353) (lf 12416393353)) (node (lf 12953575601) (lf 1117015860944044084) (lf 12953575601) (lf 12953575601)) (node (lf 140202699612367) (lf 134703328313412) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 972867685371658276) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3408225) (lf 999913472794427462) (lf 1597579)) (node (lf 125355399856260) (lf 954857684640038952) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140421) (lf 125359358771296) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 972878683709308936) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611021453) (lf 981868290710913048) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 9150566957436944203852) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 1071957875780075532) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 589835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9371972904725949218860) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905947) (lf 936830094205911060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 7674638250666331865110) (lf 3293443) (lf 3293443))) (node (node (lf 1810587) (lf 1026904284635398168) (lf 1810587) (lf 1810587)) (node (lf 6644359235) (lf 7822284278442500816950) (lf 6644359235) (lf 6644359235)) (node (lf 15101321425) (lf 6124949611188743929864) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 882796791127900198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 126450682724392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 8043699256020504772672) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 999873890375745544) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187979) (lf 9060286504) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 100067101294636) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 6125057704176870785044) (lf 16712130745) (lf 16712130745))) (node (node (lf 84022336846697872777953286) (lf 17046683659) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116998273120780440) (lf 15435874356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990912328639266970) (lf 1103489671851704356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 8191327228716233981974) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1026904284635496472) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 9150503894947532996662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 7453151213295266594824) (lf 1876195) (lf 1876195)) (node (lf 3162431) (lf 972878686393663536) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 15435874344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 9371972915721065496640) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 666609715362562060) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 954857688331354156) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 135254830153938) (lf 666607519493423112) (lf 135254830153938) (lf 135254830153938)) (node (lf 1810621) (lf 855785094202769428) (lf 1810621) (lf 1810621))) (node (node (lf 1261056275853262868) (lf 136348502523976) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200551833759) (lf 954875276826345524) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 134701986136112) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7010528450110397169700) (lf 3277079) (lf 3277079))) (node (node (lf 1581209) (lf 8412580072309605793816) (lf 1581209) (lf 1581209)) (node (lf 12027736546106405347334) (lf 116561118134336) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369543845) (lf 693629114103578632) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 936853181466984510) (lf 548899)) (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 2040037) (lf 828755799051681800) (lf 2040037) (lf 2040037))) (node (node (lf 352267) (lf 112159246352395) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 1026937269984591912) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206733) (lf 1117018059967332424) (lf 15101206733) (lf 15101206733)) (node (lf 991349) (lf 828753600296828940) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 126452897726516) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 1103478675124649996) (lf 16711885013) (lf 16711885013)) (node (lf 2105593) (lf 8781587009179482718228) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 1144050653250650164) (lf 12953559217) (lf 12953559217)) (node (lf 9371954918371161129118) (lf 134704133701702) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 792724798580326438) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1035922479140667432) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162573) (lf 126459138850916) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 855758700689211400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758472325) (lf 1026904286984699928) (lf 13758472325) (lf 13758472325)) (node (lf 7449600047) (lf 819749693805723692) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 9371954907919625748556) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783975) (lf 909804095509413900) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801122309) (lf 14227767307) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 100060390408244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 1103489670912180246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 101165136658454) (lf 3514795) (lf 3514795))) (node (node (lf 1548437) (lf 7527046284777389129752) (lf 1548437) (lf 1548437)) (node (lf 14161633475) (lf 9371810780636921724982) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 7231754255613330292744) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 972868784883286054) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 918834384642424872) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280989769868) (lf 9150503900445091135552) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718383) (lf 8191327221019652587528) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 119856096297000) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 8043600165833586163756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 9371981933915436531796) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445854497302812229816) (lf 7674584206371291693076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256632915856606773254) (lf 1026926274868150283) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548461) (lf 918839882200645684) (lf 1548461) (lf 1548461)) (node (lf 6241869909) (lf 1103500666968145956) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 101165405093914) (lf 3244303) (lf 3244303))) (node (node (lf 1564831) (lf 105563317338136) (lf 1564831) (lf 1564831)) (node (lf 125908377182341) (lf 9150539923744552026166) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 8781316786604770230280) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7969876242132420296752) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (node (lf 24741897609229) (lf 981890277923356712) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1026932871938015304) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 8191020978444014092300) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 5435957257) (lf 5435957257)) (node (lf 100067571941522) (lf 8412580083304722071596) (lf 100067571941522) (lf 100067571941522)) (node (lf 135254830153878) (lf 1103472077786349576) (lf 135254830153878) (lf 135254830153878)) (node (lf 14093884496544902529118) (lf 936849887495585812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462613) (lf 1008918475777507404) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019871287591070) (lf 1035940071326974004) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701915) (lf 134702926594110) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 7674638258362913259556) (lf 3424537) (lf 3424537))) (node (node (lf 1843393) (lf 1008889885857742872) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 126456722931776) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 6272631650169745866760) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 111063023042630) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 972885277557702724) (lf 1204357)) (node (lf 55528894341157) (lf 9371981900930087698456) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 126458065109076) (lf 14698537163) (lf 14698537163)) (node (lf 16040681643) (lf 792708305905909768) (lf 16040681643) (lf 16040681643))) (node (node (lf 1400971) (lf 819738704125280280) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 1008926169741606952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 12214951990) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 8412697176895033917484) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711884953) (lf 1103492968776024076) (lf 16711884953) (lf 16711884953)) (node (lf 2105537) (lf 7674584207470803320854) (lf 2105537) (lf 2105537))) (node (node (lf 10671579283) (lf 1144039658134208523) (lf 10671579283) (lf 10671579283)) (node (lf 17248559281) (lf 116560447045686) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401457348696) (lf 1103496271471706186) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 101166210400294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 426024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 139653412798566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958119) (lf 882780298453483528) (lf 1958119) (lf 1958119))) (node (node (lf 139275) (lf 1143997877296545816) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 918828887084269612) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 9371981929517390020684) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 6051207677487115059220) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 15033491552) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 1035927976698888244) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733373595) (lf 1103500666028621846) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 855766397270605846) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 8412490000317058220056) (lf 12684796045) (lf 12684796045)) (node (lf 46734412161093) (lf 1008906378532159542) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 5534689829625983565832) (lf 17248821457) (lf 17248821457)) (node (lf 3424565) (lf 828759099868315690) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732491784) (lf 1035927976698888232) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 8486457142587358347328) (lf 5436465227) (lf 5436465227)) (node (lf 17248936145) (lf 5682263784414951669772) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302663) (lf 126452897726504) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 11543314476) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 9150621008329054142554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007709) (lf 7674593213570546450452) (lf 1007709) (lf 1007709))) (node (node (lf 12282159251) (lf 116553870278667) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 1035933474257109044) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 101166210834470) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 882790194058133530) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 119856968712216) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 8412724203990356328502) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162274341) (lf 828744803935240200) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786292772) (lf 112155286896680) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 981901273039798344) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 7969669056758351577100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 425995) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 981879282807144492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 1103486371437723656) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310388959) (lf 882786895523250196) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462601) (lf 981901276328181844) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 1026937269984591924) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357382577569822) (lf 134704134553680) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195163) (lf 101166076182564) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 7822338305145354944536) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 14227767368) (lf 48933703852101) (lf 48933703852101)) (node (lf 65427854647335) (lf 7231862342004387381256) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293515) (lf 130854232637510) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p36322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a60e48095235146b607e80eaa357042407551a9822e469e185911a8eb717f43ad51a5884a12328d1c03b01511d6e066875b1052214c31e519f88be01941d5919ea34301948cfc3fb07d5467617380af054146568ca80cca33721c4403848ca33301941fd83eea1db43b4066519782020a828cac757228202123aec75d0199464e37a857e8e57019439551918ea603328c7c27105ad08ce119823ea31b1b541a5485b90f2216c33f5169a2d21e528c5c06504a600fc0405189a2821eda895c0bb053d43de032912b10521e5411e8013000e43da895c0650e8a1dc489551878dea0d8a3e8c8510fa1461613882eaa2e3045c0e38097061606648b8876d0f01440e00c80cd22061c9a3d3c8290f4d45fe08981c9012a45fa8c1c22b045e4606103829c8fe31f543f8517f86c206643e988290f09446688c80cca2fb015c147917b840e08a23aac755019944160669105033145e6172829ca22b081488a5177830e0d428bac06501de02940419173a2821d328b8c117029d438e03890e284c7025c13151598d2e45628b7c2cf07091e9642887a4a2db203c3ea8750a2d71e9c8b4c8290e9d459e43387daa2cb015c0e1516390521cba8b0c2bb048d457e363915d8dc6219443c8876a2b71f043cdc8570f35434e34b84a10a0e155c86947378e6e2062871c2bb21c5456635286c6a2af221c410c8791041219e4348866a2ab1d6c06646c98d2e1a9436484a10aae2194261881390f2204a863c4970cd1220e4428883218d1d863b088730e7d454e08181790111454623e8596a29f01bc0f0832302c51e8606691030f411e7e438879ea29b0144047514b80da041c04851498b5613d28a3c1e501d545161be82daa287080c2fe82428f2321843c8514190c21d0286dc06904aa436a89fc303223505460338150a237019c88d513d821616ec0fd513b8d3a0bec86286c68117013c04550db807a02023a5c8730e951bee86d86fa8e771cec44190aca1df19fc8778838a27321cc3d0512f80d244ba89bc0cd014e44663a988710e911e36078827b05ad1cce026804f03851cc63f880cd0e661d72392c78d0f2a1c94398873d0fde446289ac75701991cae06687530eae1c94395873d0fd6446688c8084a26721843f551318f2a20a43f7512f840608fa896c3ab07e144ae0408005029d44a6028808ca24f029416a91258e9621cc3da51238142448623980eaa23f447c066511da23a03323b6c8610ed9447e3b688610ead44763ac907d029d446e06687570e561db40ab47b98e621ee288cc00907d51da64388768a1fb019c87e511782ca0222873c081019a439c39e5115858e01c41908246a22721443c150f3a1e61e32888c1c7029d443e1638338a21b21c43c6510b80da02223bfc8730efd442643887e6a20f03343ab872b0fd60fa20cdc19b019a44163bf910390e61d52880c38f06ed43b6876875aa1ff034c17550fd822e43ee06687570e561db40a850f9823a058a3b7c76f10a21e4a87bc14f010243d63b490f390e21cf2878c8730ec143be4428858a1db08f4875c7310f2908ce3ca80cd0e621d6a115c22b004208ca0d3c09d034d43a6101823c834f04940d350e790e21d4a872c071058e438e1028246a1c301c416382050491437e35290c30df1437601a8228a1b7220c39d887590ea1b8a821c09d034d0dd6352904286e70dd407283728f9b1c4432387088e731ce43e650d98d46145c36b50d7841e084434a50d583e603aa869c4c310321b2439bc73710d9430e441873b218543461aa90cf8d461bc2866c15d0671432e058845aa1930ef422d50c78d4a42b2862c8650f7b21e43de473590ce1cd43ed837ea187218c36250c1859a0dfa858c2f3006d168637185a1216221da85fc6b50d3e1c6c1a086d6a17b1dd40b850bb841600da85cc20700ae08b285bc6ad0df542d63eb87c7910a1f1a859c59d102642c643c882ea15f1a8c25185190ae2050c26d50ad8db21bea3dfc7bf07021cd43ed50ab910622143dd50a98ae21bc2853c5650de1429617782370625428e24c8668902b21a440a50a18d621c223bcc7370ef1427e408881f910a207a84ec10905d5426e43487bea1330ba417080eaa0a71a0c829509786aa1bc284ac2c304dd424e2b2841b08a542462ce908f90ce21a4418508d8d5a0d6c189508b803e00cc1ed5089840e0a34137408f80da023a843c78d10e21eca3e7c8710f9d421638a908386a61bc283dd07b09e9022e0368103030a022a840c009000a000423083f907d2054483fc7ed20fb21443b7507b83b21ae42cb50798d3217a483bc6e3107a21a443d420b8412082c34a50758daa41ce0c98528a0d301b40859068a0e311f4075506f8ad6115a836c10300da063c044506b820601b4834c1910115419e0c48528a0cb15ac22d50638d3e1ac436b408d80da023227bc4f70d1613c22dfc5bf0b6e1bc282ec0a107624172830c1d90b5e417e23a8596a0bb11042398422a0b71b8c1bf887710f21f6282cc57320af0d5c37850558d0a414e1aa90518ae61bc2827c20d04dd413634b86c70bc6412e432883b90f220ea824c6db0ab218c413f86e30f5e215c43e50478ad61bc2822c5550a69410e36386f92083218c81fc885110540f634b85090d9540ee34b86a90d9140e625384a9006d40de34b86c90ce20bea81ac20d0582093a362c6970d89) (ReplayFast.packedGroup 6 0xbaa942c06f03c203aa941c6a104554a062d781faa4ff0e4c378527d80761004219927b810649e68b980a6a4ef10140418747101e124293ac1b70de149ce0dd926ea4e3078c0b1526f8cc61bc2936c6550e0d49ae1c58370a4d3078415e838b06460dc2933c6410c4d473e03791cea4cb1094053526381d21272930c1e506e1497e2b786f0a4bb0abc3be879f24ae004c133525b832616ec92cc6d50a51495e0e481988ccf199c3785255857a07948e3507183ca41c2929c5d50c5149461d283e8a49f190c075524d86ae0a7a925d1f307bd4926198832b0d2941c61659070a48f173c3145245a1e204e2921c77d033949062f68694a47f10cc053516b84ea45aa91ec2fb0f7a1f641bf523b82a21cb683e872c838307040df9222a473185c1155237806a0f7291ac8350eba1cf43f88085246700241f45231897a04e2917c6fd0de148b6414863aa45747043af5213a4260dc2914c0270451489e0dd9225837a488e33086f0a4430c0c1b8521f837a06ec1c886f0a43b082c118521ba282021290cc5bd0de1474e07a840523a5485e39787baa42b1c141bb521385961c1a908c3a507d5483e1c68346a41b1ae4383520b823a058a904c1c7022e0542903c70505960de2902d0770bcd480e0e38150a40317bc1ef51ff86fa0dc233fc3130e7219fa8b5c0a522d6098a8fec76d02a147ee3d982d6a3f343d404051f78dc647d63ee8380a3e70ed41d98694a3e3072c41a51ef8da60d228e9c4650919418e3879062a3871c4c35c85870e0d47063b48150a37b1f1c3dd51b983721bc28d4c1852347013c88550b781e2011413d90b6a343042c24e5193900a21ea8c8c4a1077e13028bac74b01491e4e3c9907d02ad450e360833ca2631b0419a433386661a3419d512da2620faa893c03b0149437e08b8156a16f024c89350458126470a119c06904651bee36c86fa910b03e48e0488188ce46f2392c06b0e4921fe04c91b890fb11c48c94879856646a243bc06b228521ce234912c90e3024c8ba43758db20dd2434c4612341218604991a290af1b6486f48558db242da042c06501090206032808081070194041408780ca021a29bc6db0a6d14ce36d85328bcb1a642f245e78d32179a0ccc095033108f6034823c8153024c05440ad812602b20cec09503390fb603583ec87d701ac1f540a581260292208c09908210fa603583e887e301ac1f843ef80d60fba121c069048508fe034823e848301a4120415780ce055a0a9c06702a505560338154829f019c0a7440f8132103a053c093014d02ae04980aa85ff1a7417f42fd8d3a0bf2180c69d0601131634d84c489931a6c26444c78d36131a261c69b09850bee34e82fa84cf025c13344138132104a363c6970d8d1bde36c86f68a731b6c29c45358db614d2429c6db20891b2e34b86ca89831a6c26046f98db21be2132c09704c917a634c85e88bc31a642f045e38d32178a044c06f011121460bd91d2908f21a442347f390d21fca3e5c8690f951dde4348776907b21a441e484d90f221da401c87910051eae43c87aa8e532184394478b90c21e2a3b1c8610ec520d643891908e4721c439147f990e221323efc8710ff11f763ef87dc8f8b1f7c3e247b18fbe1ec23cec7df0f391dee3ef877a906720d44194825906a209240cc8351031201641a88048fef20d43fb484990ae21223fac8570fe920fe42b883e8e5f221439747d58faa2152415c7d51055203e3ea880e8fcb1f543f248299052214a413c851104d2076428881c8e4f21cc39347e390e61f8a3c4c8730f111b8e44086e290f721fc371487790ee1b8a42fc87d0dc5217643d86e28cff217c33f485990ba19fa397c8590cfd006639780188e5b1cb400c47298e520062393c72700311c8e391801886c307241578360a1d301a48745111822e019c88851ed81f60134885516180e2458286cc6b321b1425604f9094a113027c84444238142108a05ec09b0179091e0388246849f01c4127424b80e2092a124c07104910936038824c84df027c137504f813e413a26dc6a309b5058e0378162812301b404845f18d4217c2270c6a309c1137635184dc89b31a8c26c44df8d46137a36bc69f0dad47ae0839128a3d3014c835503580e240d28a9c06f009a454a8f3c06f03aa05ec0b150f983aa01bc0b990f88e83176401b42db8e8221843db82da8f5f215c3d750db81ea436a8f2c39d0de1478e1a98298a3c3196437851df80de07540bc8162a3bb094416b5117809a03ec0369116a3b7165c8ecc4ab0a9d475e32087a58e221c323c1c7a50f051f4e41487d290031f544004089809e02223bec8710ef9458e04980f104f6011405247958032458c3ca51d5813a077c8e351d380e207541928162a3a301c43058248a39f07540754759840a08ba066c0cd0eb22144413857c8f431e8413351cd84e6289a8e5c4750cd147263ac80cca0db0144836517180d245c28e3c10d238b11d407551c3a23202a2044c17501111d964288764a3830fec24651bf88f213e23f5c09722351d5e066875710c21fac8cc519ba2121cf23a9c0cd23361d4a8dec06501321cc48cf51bb822e071c88d51b98756104a874c2ad21d146de3f487fb90e61fea8dac09f057203aa8d9c2e701d546c606687530eae21c4430873d0fd6020c00483e88fcf1f9c4388807092146be03882bb01d5)) (q (ReplayFast.packedGroup 6 0x213436c93b312a124e62ad855512724f2449e48cd91d6247c13c801d005a4fac30a89490c2e251411688cd043608dc7b147cd8d6e1f3274ec27b1d394fce2148feea7e3086c2f453ef8e3643629f6c2ad10694fae06d802d048d4fa628d93ae91af15ac46b53df8142027c923809b005e00749ef485990b24f9e40c84c0a7cb026c015801d013a051c0e153dd8ae20d549ee53e38ae6115a9f0c6330df122c62b088b0a7bf0f7c22c53dd8d464bba9edc2fd0f8a21bc36253d98136007404f802d045e0a7a9ebc09b013e0a729eac5e3262f20fc3e0517986a645e2769c2ef05f93b3e35486c69d7f028404f862f248e25124bfc569262d09e613c93c691af028404d849708ad22c6050809d0b06153213cc27901b600b4123891f12020d141aa838d03ee0e6438d869f2152026c015801d013e00b404e81470386154c2b3829d04524f5446b897f116223c409a82191d7e3b3c1858ed2a7ab0bbc4528939128204d417e93cb27a714049e8c4a109854f26050809d0ac64f229e7c4c3279b0bf49e5c7c510354f26252854ea78f07bc1a653c58136027c14f53c3803a00b411453c1807602029dfc7150e15181e3038694a77b147c9ddc717275d42161a9809b003a027c016908525720a7a9dcc345275d4ede42f883f0bc14ed600e802d045d4ec69d886c6a2f3026c04f9178a767028404f9266a7471f149d153b18e7221ba29ac5770a69360e050809d23b110b601d808322e6218213cd0f9005603640b1817d215e24e434d891f0136027c8f381f11282156c21686e906ae23ac9d7894d09fe40ec7568fc51b06219413c884c885b026c04e81c30dce15cc2b38935127a1b6c216894d275f1acc36b442d8ab61a6c050809b09fe40ec756900310ca10b442653ada64613029d5c6410cd14ea634b86c510ca4e9e41d884d0ce6178a9d2c6b30a3e1c6c36b53a390de1b1a9d0c2c1041a09229cfc2bb27294e7602c80bca7372a5c54583c115014e6610982150d294e5e04b82a522a94e561028248a64f0d5c993441388ce0eac1f891b708251c8e03481ff0e454e4e084839905d54e4623583ab0bfa0fc29c7c5fd07dd4e362b292e0a7170acc0e89134a71304249c3c1d701d54e16084938383b203aa9c0cff1080240129bfc2b9050e4df6103826ea6f73f2c7f1937983ae0af41c78370a6ef0e641c68fd2a06f0e043ec87db0f7a219c81b48839106218a9bac06f09ed4dce21484271cd94db69b6834ea6e31a5c8ae903aa6db1acc0eb936ca5674acc1f4536f9cea05ac72e536d83f6146c38c9366a6d7059c0b68f30a6d31c64359851b26cf0d1c36b519b821603f4739431988c20fec8cd83ee86230c443388318a6cb00ec21480a6a6c7044c0b38198a6c3016c0a3535f8e9202929aec74b014d4d6e419887aa4cb03bc01d85af24ca1272918c04b24614d6604f82c301d51d8e3b18138a6af06f494f4761880612f43b08082a6ab044408b8e5ea6a70af41b847618ec204e29a8c12b20854d3e1c68370a69b03541b85175a2ea1cfa87dc06721f54d2e02f91fd8bde08ba0ccc1c723fa1e040cc534980be00da9a3c2a5040209cc131511fa23e05529a2c1dd26870b0c1b852ed8ab64bb42ce53418a2a0f6a07fc0ff01794cfe84d87daa67b40fc37b533b8b8a178a99cc71b0de14cde2b486f0a66b15a426c5333894a1362998c2c521114cbe290931ea6531a7c994532d81760a82995c2ff07c719ec2f343d987b2008c1f153298e2e1bc2993c10101794c9602c844907620f6a991c81910f54c862bb85550b3d4c7e2b184a509b54c7643292f4a637204c41d85e10cf2130298cc55f078a10fa98bc4a30a2a136a98ac4a509bd4c4e0ae93118d8213e2987c6c1066d137625184dca61b15d437b530b85de0d6c18a53098946136a983c3d10be14a9620d92a4a60b1c7437853039046219c363530183661bc297fc5cf0c454bf62b2841b0a914bee417859ca5f315c426c45378aee14da966d2cd10614bde40c886d0d894bd635286c4a5e70b0c1bb52f190ca1b12977c71f0de14bb641788311026219c261866f0d894bae1de85e0a5d3051426f52e78ba6174401b52e588fe1672971c4ff09820ef422d847f0b494b86255854aa3670b7c8d952dfa5be1c1a965c55725954b7e326864b25b14b7632680eaa5b7459c1c052d983ea07ac07552d78286136a96ac2c321114b4e371866b0d894b463208708a59f457436252cd90ce1b12965c4a10a714b2603487ef226643ac89a800f047d4b1e04c846b106946b604d91aca58b007c11452c38aca153a960c05b045d4afe3a587e8a57b0fac8cdd19b010947160ec810b238921ce033887320fe055a95dc7690e914ae6350822ea56f175431152b580820fdc1f592b3a336020a958cebd1fb6100c7ea4ebd87ee0ff47eb4eb79d7a17f475b51df824a477a2c4c58909561522957c105255b014c04652ab82ee058a954c1cd0616053a953c5ef07b94a9625585610b021522951c1b9254306dc90c529f83761bc294ec1d5071e07ea3a0c5db0e814a6e0de81bb24314a6614b86f0a52f1aec38352958b0e1702949c097055e1e843ae801725231fc41f45105812e0abc88247a1812e0abc3d04397873e0e5c378528f837a06ec333528d89461362945c2bd250f04249435289894214ca879c1ff231643cc11e5287871e) (q (ReplayFast.packedGroup 6 0xfe42028e291c9e380436786d328f6094470f865d06e242824b2c2370c2a25b244ec33b00e200a400d889d096625ec4b28f9f068e061c76e84bd1f5e264630b83de92cb118407b869b096619fc037892112ca1acc27a84ab093e185c48280710052006c013822f12d60f7c90b821d1eca260e1d292b492f70cec33f807100da006c0138617120a08bc4b5821d1be9248e038806d1c1e242e7b382571f2d227619d867f1d82257233fc07100da0fe42028e0e867701c4036833b290251bc359948b06862274a4994870c2e2644a4a867f1c223ed41fe948f12b919fe359947b0e1e185424f865b21420d64a47858b1246261c485898312f61abc2e2869d05de1b6c33f54958d6601bc27a49918d6601bc27a86b328f6524ca4386170c2a5254492899113295256359947b29261854a43861709fa24844b689918b16127c00d8027045e1a6c25980710052006c1ef921709fa243c4c8821d07863d9290bc6af120a25ac4b182ef043a171436d921705f5524e35988d9119e13f4a4788d2a90f5164a498615290e13f4a478986a92717cc11b948709fa523c49154598c2a5162819c61328b1237e46f821d1337249c11b899a91bf23f411b8916913b5204a45834302ca51bc19d889d11bd3ef612882531c45244698b82fa91bf01c4036801b004e185c11788df1c263eec7b486650cb600fc4888f991f7a095c07a82ab2932020246fc01b004e1acc30b822f0c2a01b446f903304a65252819c06d1c0a3e4412a949291bf231446f823b2066196ca4f8665292e526c7ed549f80da3964a4ec5fd1c99526e00d8027045e03d4a4b8f8f1222462ca4cd18905ad525e467802900360fdc2fe902b240f523c1ef503381be01bc7a6902d061617f480d9207206551ee07180df00de51ec2cb54959ca601c40368e130036009c33286171c4608bc1288e04a927006c01386650c2e08bc7bc548b913a5172a41cddd02d23712760c6b3291d22763599481067601c4037806d004a006c1a294831d82384c7948617113a059c770948f028d227644e889b00e2006c013822f116e08747b44ec1804a006ca478147291601c4037806d2926376c0b68ec0a92701c4036816b02d2370aa41c33b0d6652041a2948329235234a47c06f094613d2a46c965291722cc45684fd114d2596a4585050a022592a45c9810a162572a44c987046e248aa43c925046e2652a41d48128de0cec03694831ca601bc38d80e301be1acc27a84ab0b2e0e3432d90a0a90752041a08345067601bc012801b29063d3435984f50946051c7898167113d520e19d9482913f185444f5485918204d446954838e36038c068806f093a1acc82a84f4a8df0cec9ba489f913651bc44f548186764dd4a3fc0e301be01bc9d7870f0b2e1acca3dc4ab09e9517e0b280df01a207ec856c71b275d0ceea2f833b02ca42b4a3b947a8f271e4c121547d804a006c0a3547b81c6037c2cb81650d3e03440fd871b28c951e60b38f38a8ef037c068947586aa07ea856c33b02ca1a7c36a90071c7b037c06881fb06aa038c45fc49d0ae6488a416c06f00da37a41858e3c867751d436686d528be13ec038806f0052006c28f8517116622fc45388ad0d56156c2ce882d207e42b41ac833b113e185c44d88b707be08dc1e18f9ca8eb147c30a88baa67b4cf4416547386fe22363ee888ca8e31ef417e545f8daa517aa37c237117551b6378946b8ae251a62b983daa8cf0a1c17554658ace1bc2a2fd45f28c71c3c86c545f8a3e01c403680290036009c30b83df045e517c7fc8fa31c5a3fbc7c083f704a6233aa2fc6b10e1e1a7c32d90a10e0e138ca2f836728b95186038806d1c123e5412b8f62a8bf038c068849d004e0094a2f82f720a61a52a2fc0e101be0dc2a2ec0df01a207eaa2dc25504a63dc2a2cc921046e25b2a2bc01707e1515612a889aa8a701b4714945184aa3f2aa27c01b004e08baa26c07100de0d9c199544b8e861fb41fd83e90012020aa24c2a72591511e15382328e4b1c9411f5445874a0fd41f4544383fe510615a823ea87f4be40a3521b8916486c405543d80a6023aa1dc5d50c5550e6388926ca86f1124a1ac3b1084550ce089819ca8631aec384542f855603c489a45438a86410a3ffc4110c7220a43ff542d8a62067286fc1c721bd50ae03381cf22a950a625683b90d29509e1568242a84b07340ab54238aca10542c4542181f60232a0fc2630f5250763ea8638a8374b6c36554198b0e145425184ee9223506446d82191221506610f821b1181505e0388249005a03aaa0ac86510761782a09c6470d6e1c1aa08c6310875503e251940d8d821a52a02c62d2809420e3909082a817013c047532b87864cac26286790cfa179c98b82fca657205c40d883f0f8a4caaa04c15d0d82501a9e7c66f0ce24f3a9dfc6bb06ce4efaa03c4ab09f150161e085e0a80719c43635401894a16bc2dd854b03524c7a9ffc1d726b14ff633c84bb0bcd4cc62e792472662188a9fdc41b08b120162e2862d0bc210ec4028840a7f3173c1348624a7ef1b0427753f58dce105c22b45338aaa15dc29953eb86ae02ec14e525386b60e0275fc523263d2546050809f24a525267fa8e3307ee3ffa4a2ce091f3a0fdc7cf493d90861e7412c4939a2f2233248fd09b05f52336466894d0d2e247c4758ebf03ee2504767893910ca) (ReplayFast.packedGroup 6 0x3edc7858f8f007a04448c5873d0e7e1da43a58151038e3d840d58979814e3aea457c401080a121419d88bd11561b2c432886d107620cc457859e91771a9437b48b784a6226a457c6e10aa6156c2aa88ad115e128c26f83d1116e17842e185c5117618fc494c41b0c45227e0c388a08907121419d848309f6142427e850b12f2262445e856f030e4c22241c19b00da39340c9819b00da01c4707806f1bc6120c24480df01a207ec1c68e37039a0c2c15988791bde06ac0d48db91b9a024c088911a905b02ec22d47318e620fc23adc38d03f50e1e0fd857123c9066e244848509060fe41fd83870e3e1964388875b033624a4416889e9253037c068807100da384c70488c5832607ea416c4ab0a5601b441685451bd239644628e50905b038406f806f00da396c27c85fd0d821af41bc882d125137a619d80290036517428c83df0c2201b488185fd032638ca462c3ab272246dc207489f87e60fec1fc80df01a201b47218e27206648f20cdc48909060fe41fd83f3070e1b9c38f87110cb21d6c29580e301be01c4037806d25c2476c462889f1c1a37847238ded056a066a462c0df01c201c4037806d1bce384ca3d8df10d8221e41bc8e3a913f037c0689033113d066e0318095022e071c0cd489f8052006c20d83da8eb7038c06f807100de01b403185971c2a37a472d82b50bfa447c6f98095038e50743ae438787e60fec241848901c6037c0368025113e389c722923d070e165c46286f300da01bc6f080711c1a018c04a81c710f238d43828e47056a1d6a1c3c06d1a0239140378de100e2383407080df094a158c26f858b260237b443c8e35070e1bc2980c06d1a024c0291ec06d07e60fec1fc90751c8543461d5840e918b410c6f6489f87f6120c2428489067601c4037806d21a2227c2948165118a48f47048e311bbe225c367858b223e37ac87ec1c721f948f68689075113d447e06f80252085231603688c520ea38c2876c33d0d2613e21c3c38706ed231619d802900360f7c35083db01c6038406f85970aca1bc4462835506ed2316294816520ea01c4037806d00c638246ef88971c4a1b3c0e6830b223d227e014801b21a20f7c2f786110d420f6c1fd83f90906122419d80e301be01c4037806d120a379c7098e2f1c0a227ca3d85970d82159437890ed1c760c2c49488c5293e094432e8e22a1db038406f923c913f01b40388e13113e43b4382949f2207261c4d086cb10da20cc76050ed80e201b470981ff00de379c0318e3b0e12073418582b30cba388c128889121d943461fd83f900da43444828e2f257e440a44fc07100da384c0378de70d761bfc35b8703293e227c71d52bf8d72523a881c6a30676038c06f947b0b2e1b0498f856322061bc291ec38706f1440e1aa814306954346268910321a248f295ec865256b1ef417d523d867614641a85217843e18bc2f4510387e60fec351806d1c4e134488192078e3e425a881c0df01a240ce28c81fa912f01b40498099112e36d42248e2a92db43ec28c888e914f01b40378ddf038e06b46f546cf856a0a9c719865d1c350cee19d86cf0daa229c28b806d0052006c819896d1c5140ce036802900360fec1f989911c4d236e4bd8e28914f1b3c45388db1ecb037c068816503f53b062ad859e9b97005c00392bc914f147c45348db91b61b5436748db8d9e145c46d43c98082020c1e487e30e7d266e31793f091fb10047a048db8d9e23f428f88db067600a400d88a712db0fec200861707be3faa47ec8db11fa07bc45348fd91b601b4014801b11fa22b430b83df1eca22da47ec51f0d9d236e38d86cf0d3e038c06f807100de059436a86cd11b6513419c869309f223f42cb496580da389a490c92107f6100477f492180da37341f98dca91fb51dca3248db8d9e145c47e89650d9e00a400d833b0c2e0f7c36a8921119e01b44698f6511b5248630b86150052006c1ef806d1d82266c49082371c4e38a41f9896c924301b44908f658786389a760d48911a5259619d88fd0c2e1b3c36a802900360f7c4bd892112ca233a0a5c14d0296440a4bdc3fb08023faa47ec6cf0daa23f4038816500de009400d8f2302ce051c76c496b8e7a44241f448fd80e201b470448c1a57e029a44fc30b12511b3e44f88df114e185c4b588fd11821b3c038801b004e517c117897b1ed20e6412b8f9892f7094c12a83991ef125ae44f88ce924f04d426448fd91be5172460c89f11be1b3c06f80d100da395ca3f86b303f601b4012801b11fa226c460948f028e234c09a8dd291fb42fc038806d1c2601bc6f3801b004e40cc1178e0504a2388c1c58e3b061623f410e8926913f237c03686cf06762414a3f86b328ba25ac85f807100de0fec7a58fb7071a227c80c807f061623124b5c029003639341f98e430c2e481a482c06d1cae0fec81848df8d9e0cec9ba86b3291e51fc1a188df11a6185c46d88cf00da00a400d83c307be390c1fd901e8477462c39e823b1069237e038801b004e241446f83fb1f6e185c129822f1f1d237e038806d0036009c7098617045e381430a88de920b185c038801b004e08bca2c8f69120a08744b5489d8ab61302367d4930d9e1c6c9dc8ec129191b3e36786b529221ad407080df00e201bc1a186d706661c3c1bb46d385de48f2367c89d0676038406f806d0036009c30b822f28b2)))) (q (q (ReplayFast.packedGroup 6 0x511a6d8c4a3266936b6070806d004e09c41378df71b5a09cc6d84f0da7463b4a6fbc27504f637da77ac02900361a8c35083de9b9300a400d844b09ae0f6a0a5c171061201b46e48ef50b5616cc718806d1a16481c36a814a9deb3724184806d1dea4f4472a8e3107e606347868e44a7a316b40b85027804a006c35181469deb37240b88ef506113c662ab93d09deb01b4714818d1e2937260b883091dea14541fb8401077a3c642d58dc91ff93c66012801b1ba64bb277ac171061216b477a4f158a2a51f277acef507f63c2c789c1891e1b1354a3e4f0b8b76409a77ad0211ffa396e26a8dc89bab13546e9c18d028d37260c6947c82e305c449f4dc18c220f7a679c2531f01181e3038f90913319c417e467f80e23edc33f8fb4861f3e3c2028f8c861333cc184806d1b9a05c444c8171061201b46e6830f1e1210146798e5b00da373449080711dba48043038ed499e70c240368dcd061e3c242028f0b0b5a3c323bbc86510261322187c3091e1a16bc0b8830900da37340388edd0cca33bc774430986120fdc0b8830f0eee34ac3ff4cef84aa23623bbc3f707f61ddc7814899916601fc46c47778eee25e476b477780e23b7c303c25311b10c3e18483fd07f60c3c78c85bb1e290c3e2d785ad1e250c260368dd506120c3c19d430982e201b46ea8309061e371c3038dd107f2396c83a8dd28c0f01b40388dc300de196c6eb85fd0326265435e860f0d1e13d2184c309061e22cc2878996861f01b43bb430980da374c27184e70eee01b46e98cf300e2370c0378dbf19de371c0318899132e3bd46e8892108c2181c6e483091bae0c3c2f9865d1b8a01b40388dc311b2186412885ef1b810c3e44c830f1329372606f80d100da03e46e2839903f5181e037806d1b7e037c06881cd0eb63722187c06d11a233cc0388dc300de36fc6778cf100c60c241878dd705da181a468c06d00e2370c15a82a71bae19746e2430fa26a44cc1f88015075e0eb488d830f11a10c262fe82b5226a44cc1f88015075e0eb488d830f06122346362872f10c51dde2d685af1ba60fe46e8417180da16641c388d106761ddc0b88dd11b8e374c0c98ef49e0b1fb4899907d226a00340a84ef581c6034424e806d19e214a42b78f0082e316640b8483189a6481c1a847778b320cec07180df00de13ec28484fd131213dc95f859702e24c7a2fcc6cb117905c6468838706763c1403685a31062219c3bb81710bf2061c0c48e2e8bf340f445e43938d1e1a2427a414b831a0d4208dc6630de20e4c1a84119854e018c3aa9155288e1c9c87585ff0bf2046408d823d0e5e052c43186c511793b6e91189a186aa0d42468c8d113420cec77a818d0a52134c3518f0093430e1c76d83fd1dc626829dcc5c50bc1268676d83fd07ee234477a8387067601c4013944d13424ee4a279449258317bc960544fa04a196c815544d80e2009c30892c1289323849f8d3f104a6095c7dd86651f314fc67b48f9104aa19947bc53b987fa0fdc07180d100e217f46b28fbb1f621274330844b0de2061ca3b4edb91a20cec7828387067601c48168fb70cca3b6c7ed5103a8ee07ec22592ee9e0b142427e850b1312050c45e4f01918a51dc9774ee78f7a0c02468c3870676038c06888d11e12127477384fb0a1213f44c48efb8ade4c22773c0711dba3c243328ee91db7095477348d1870e0fdc1fe8d2b0ffe3c0c76d88d11df6513c76b4efb80e23b7c129833b1dcf2384771c6cb10da20cc2d148c581be034446248d180e23b7c19d83d10bde3b5c12988e111a21b2c2ae90909db70ff41fb8d2b0ffe3c0c0388edf0676480476b8253220534ae014801b0d461a841ef8d2a8fff038c068849d0cb63bec0388edb1e0a17f415a846f084a3b8c78083ab0ffd3b8e0388edb0cca3b9c12a80f51e0a0ad421280e1004e110c22292231cda0d5c1378ee304ea44bc8b488609df711042258efb24454c060c994769df70d5c070802704de189a77ac38701c6034403893011dee3bcc76c849d07ee109477884410cb63bd477d846707560ad42fe87fea6030e1c9dc818926014ee61c380e301a24ee46c08ffb200a0fdc24e8ff10cc2112c93a53b9a7e24ee419d850909fa050c4c453b9870e0cec45e850927714fc61c381650a164c049dccd811c7a4012980c33b0a5213543518e3d25db3fe491ec3f71fdd480e7ce82551f914806014801b24014796a2d9460a207238497688d2a0f7512400883f0a06701c47cf866528a50e1e19d806d03360e1c714840512f63fec8198ef309aa419a819c387033601b4714897b00de3cdc242848902ce0444819873d0e7e1da43a5907b1d5206ac9018f56a0f701b4714803d014d40ce0368e2900de3cdc0b380711f3e462c7bf89798bde513a457c5ef052a08b244fc6f1037625e21c3c483080210140cd889f02ca0e1c19d80df01a251dc0fd81b9073a37a486788ae9c8f404443c8f5e9bd31a843784387913e0594241840503360cec0378de902ce0e1c7a54de98336120c44f840502ca0cec78583878a521a8c06f80d128ee0e1a457c029003614a41ef901e913f120c20084050336121424480290036227c4578e5b1bd20f7c7234e5b81c601bc28c84a3120a4c7c83d4de99bd210042028e478326407a6f4c4050bde064c6f44e158aca447a6f6c891106937a6038806f1e96) (ReplayFast.packedGroup 6 0x464066947b00da38a471383f30b7638b24d0c06f00da37841f98de4924301b44908dd091ab01b4012801b0d46374c67844d38606055208cd47b09a616ec26980cd28f6052c2ba8119099b038c0688661093a037c0c981fb20ea133482a87ff8ae6137a08cc11928f63bcc6bd81891c79134e269840102320334a3d8ff91e120c243ff4831a60a3c023ffc6d5031a009400d8831028d1dde35e84f88a4309ec05444d382320334a3d814b1fd63bfc6c784d32546407423180f7031a01c47d7806f1e82037c06881fb071a06a472344d3819a04647f5947b1dfe06340a585750eee133208cc4d3023205941fd83f7019a148426987778b7651ea269c11902ca0fec1fb80cd28f6052c2ba84d302ca4bb46bc8e3c823304641fd83f7029611b4066947b00e201b40318777039e1ffc9768f9d0cb619944a48fc90bfa03d412a907b28a51ffea3d80cd07ee0fec46a818d0a3a1ffa46ac14b28f603341fb83fb023215d426984970a43148478144d38ffe1336813806f0daa14a426684d309f2481c360834a8fff34ac3ff8f028eef01bc79a8f431d8e063436a806f1a6e125c29484d31db504661fd83f7019a51ec07180d10eee04640c6851d093a4bb23bbcd2b1e0616ec3ff411987f60fdc066947b204e04647f785b98daa148429484d31e01148678a947a8233038c0688f1509390336a3d8029003603341ed8519003600a4066947b0eee1b541ed84cb029615d403784f90d820d32066c77728f6009400d8dd50a4216e403680cd092e3742066d47b0eee1b540a580cd0a4216e46df81cf0ad610942368ef509f601c44d088d51b8a11342248edf1a6234bc7758f1101320eac08c4dc58b7639ca46acef508da10942b58dbf039e268424b88d51dd526866e1839b0cca39cc01d80ef134136fe03785bb1d9516e6290814b019a11b43bb8ef5077a51ec27d807100de16e436a87ff1d963b7c6988d2f039e36fc739845108923c441d58dc31dd6026408cc2a704aa03d40319453226a059403c913302320fc400982392235370e07080d107360bac33192989b7f3bd41de87ff084a00ec07788d51dd615cc4d0839b873649fa4d0c0711dbe0384068806305d619741388f17056a411246ac0ef007601c476f80630036009c12a82a7266a411476b827111a317bc11645b980da11b40378dd11b7e16e4220844d039e373c6d4806d00e2370c031865b0cca375c6e29391226650ba290c14b019a11b43bb947b07f614841e888d10b3241d2468c06d0b720f44468806f1b7e073c21280e101a2018c4d080f301f236a46e2845120ea16f41cc82eb06ae37a22dcc093013236a42248dce8a431ddca3d802900360f7c2688ef50326145478040cd8eee3bd4a3d814b01be034429085b91e1203342cc819303f641d4a3b839d0e6f134437840cd80da373446a86d500de3b240e7846301ee01c476e80630052006c0668737226a1d748a08791101e396c1ee8425091d396e2f78ed504a607fc8c5823d02ca0c0c185834b071a3bf24d0c75d101e123a066c52b00da373446a806f1d92073c23180f700c6033404980951cde06ac76648d580e23b7415382b51dd21974787473781c6024c04c8e6f286e3c1a2dcc7771cb651ea2d9c7370d95148e037868f0d1213e2290c77728f623542d98ef50b721bc4014801b092e0f6c2918521134123563bb8ef528f6052c07180d100de127422584411cb63b2478381cf08d2235428c8f0091ab038c068849d1cb6113473786d500da3734049806f1d9201c476e80630a520594a2986651dd11dde77a814b0052006ca348f13290e0f6c22087771de623540d9922291ab40cc7fb85751eae153429888d49d8b1f14180477780da51eca448ec51e2600a400d948707be0ef4a3d84fb24023b4430b866523ca234c47088d90d96156c3bb4ed18a3a51f2762cf130052006ca4383db089a10940a5807100de018c7628ed91cd2073c01d80ef24023b4412993351dc9521e7898ef528f616ec28c8e3c9dcb19947724f13a8f6521c7898ef6a90f521c036947b07f652267898dc6a90f51ec7898ef2a8d300a400d947b09a251a2a40c6930d1a13e2a3fc3fd07ea389aa3dc14b28df15d49ba50c58d8e431417e546181c2037c390871306f1514e07a8255054e20d487d873d000a0202a24d44924eb49d41fe944787f6401293acffb205310147fc48b79b32100c6c743099b2e05c62008d8e82970c240b8814b288e22dc1fd83f707fa49d4a2990290b52409293ac30902e2052ca2388b7036e49d2a2fc20304655166317821f06024b0698b85e8a4eb0fdc1fe93051b933bd46c948b7861205c40a594470e3a01bc0138dc90cfe49d42018405203a3fe47a492c102d63e340c388b6a4eb40b46cc8401203e514c93a512f855a44ba6e4c1710612052ca2385af1b913d9e12990f29d3340bc07a80711ece3a6401f827b10c245cc040502f859a09544914dc9a062366c2018405204240bc6e481b72445511e0a58171061201b4a2394591c9a392c1ff8e3f0e3a01b4a298d0324e9516603694591a12394c1f98e4328a61c7493a545980da0fe41fa8e410e3a5162a2ec88322b15166a29806d1a0e49d2a29c0290036135ca26c56b07b551260368e291c5e0fe4716544782e2052c9e8c5af26e94cd615381ff04f6411405483e70e9a1e4411f4df784a2)) (q (ReplayFast.packedGroup 6 0xf40378f3702ce120433f8ff901ee04440388f9f0ed641f487887430272462c25992011efd0e1e0378f3700e23e7c03183331fc60acc185889522390e0e1848363019a00f40378f3702ce120433f8ff909f601c47cf857506760e1c4cb878907060d64185833312490e0e7e58fe3071e25541c191670d951e261b180cd00de0c2479b8167007a120433f8ff90aea0e1c0388cef1f3d19fe0378f3701c6034403185bb1bde127432d8ea9088240cc3328fff012603bc7fb80811f960aac235873d0e7e20d43a581cf24ca3ff2240c363019a01bc1848d7b00da04c493a830f832a4f4471e430986c6033409880e301a201bc014801b0612227c240830f26d63f6c2028fd91c9237bc75180ef00e23e5c212867f0e7e462c4bc8f748cff03bc01e935c861f120444f8ef5019a0d8c01e80f511a2059c08887891bde19fc12a82a721b61cfc8788979061e43cc1818e4f08a206ec378839d23dd393e014801b1ba337441ed49238882417498f83da8f1323440b380f5061200f4491867f04aa436c39f874b0f1225e41878e4f1d72101475d4e4f83fe00a400d80a704f6109411185dd07b9248e09880e301a200a400d89231c9312744bf83da924739244bc89229c931094088816701ea00f407080df01021cf439f87690e9625e474c82a72552029c7588e95071a488487948d181ea00f4038806f0036009c7928f4b04aa10140b68f4901021cfc3a2874b0f7237bc73d8e49084a02a4138827b11a23c72724c06f00e23c94153802900360f742f782d704f63c726f7cef5003606f4911844d264d120644f80cd06c60c2401e806f0daa25e4491848102ce01ec7968f1d1bde3cfc7278e7b1c9206ac0898f1a9c9f01bc03881671e4a064c01e88fd83fe0a9c85b88fd06fa1d343c8823d06060d2a724c06f00e23c941538ef51c2a3d240688063003606ac7248f1b0f0a444c04a81c90f72472422f82d71e8e09c422480bc9c9301bc0d592571e3537be03780711e4a25e478e81ff054e1b540c98ef5071a37bc181823d0f1e1d2c47e8dd71cf523f613d80a489030d8c0668309113e25e449186d5032600f403788fd01ee020439e876909025154796811125524ddc7e988c51bde16b41818fdd1157073c0a7448192f21b54184803d00e201bc7928f97022201bc0388f2501ee064c44780631246020439e87691c923eb415481cd106a120422f88ab1d3211247d94e4980de01c47928193071a37bc46283030b5a053c0e78fb89bdf0e341a548fd819a0d8c44f8ef51c2a064c18480711f6a51547ec48b78ae2070244fc363019a227c6f78193116e059c45048b780de23f47a4489f916e227c6f1c661072a378a70ac0e301a2064c2dd849d0ae63c0245bc6a324b622da6f1c0e301a21bc42df85730939227e184803d00e201bc6f192b101ea22dc7248f4b1f6e059c08890db0e7a1cfc3b4874b113e16fc2d781ad206238547b0489f81c6034424e84250ae6198444f4e4981ea00f407180d100e201bc0b684031e823ebc08890db0e7a1cfc3b4874b1c92127421285730cc21bc405381bb1d6539260378f410b7e16bc0d690211ebe38560e581509bc716ec46243099bc63bd433283089bc704c46f183990cba199470a86d51c8f064c1a84e1581c600a400d8def07b60f7498f85eb0846188a6f7cdef080a100c80e4defa03e10048164de381c215cc93783572725375e94d88c49bab15cc6e14dd38222374625981389b9f04e425992009b9b13441ed4dc58aca115a6dcce15244534be2279222924740bc4918d2b84a63dd2490c01b24510d8e03680cd06c638a246fc09704061c9a1b1c06d11be39340378de30222340c07180d1032624844629477073a0d8c7258831a0a212721b1c8c506fa01b40378de3071a38dc0e680711c1e0e6470f82a70616055c3b887d306c61bcc07c8831223621e40498def035636e2418c19328ee01b468180e301be118c22f8e4f1c92165c29d883093031bcc1bc492180da237c72681930daa07dc1a845b18b624dd246fc921096600a400d806d097a38fc1ed84250a0613f40378de302d2044409880e10ae634ac6dc804311be37bc0e181c706ae05443b5874b014e03c44c048df89f601b468181ad0de20e74a3780df01a201b472785b103f6237c4cb4d2b8052006c1ed857300e201b4707806f1bc6340c992844d1c92392c04c845f1b86387c15380f921f6071c6e2492180da01bc6f18169026224846958db91a5e37160d58dee9a5f04c4490806d00de378c0b48111038e05443b590f10efe34ac6dc80e3027206740258e3f286e39242988d2f1c9d36fe2b893089a5f01b468180e301be06f40dd86f10b621c442cb4d2b80da01bc6f18111223e37bc0e3922b099926069c98e1e924313ec037931f09ee15d42c0833b11ab26042848988899b010c09c418d8052006c2b4944c82974fb43a441198d1e137a066c14b28f60334695818d023215d426645b98a5215bc0e0c4a309bd04660c68119019a052c038806f00da018c67e8dc71c5238246ef8e2708da073c1d2865b0cca252470d85fd07e21fc469781c11b69063608c80cd00da06347148e2707e638b20c6c0cd02322484a3d88d5031a16e26ddc3f31c2136de6dd83f31b6d34c670e83f31c4134ae08c80cd28f634ac2dd856d11aa4a844904d2f81260a9c078875c9a57) (q (ReplayFast.packedGroup 6 0x334088813900da02b4729830908c20d8c07080711c260c2c71d837902960fcc721818d28c24a520a5c0cb061202b433f80cd022204e40368e5308c2114424390fb01be01b406680cb022204e418480ad1ca611842448e3b06c60384241830306f2052c68481cf038e24146f886fd0d9f06bc378448381960c24056806d1ca60334088813908c20d8c243848908a2052c33f8d0900e2384c031911d039e071c241833b1be225544cb81af24de243c46c8e2304a240da33fc07100da384c15382b51c46197472c448780da3424243448980da114468480711c26018c159830b039a4474243c489090e03cc07c89771b7a37547114451812602546de81ab1be10d8e038806d1c26018c1cc838d1c4638ec15380f90616073488e888f067e2252056c06d1a12032c9e880ad0e3e0e541b140ad81c60344066813927a21274212806d022203842b984511b7a010c33f876b0e9602b4053827101e20bac711467f80da34240388e1301c2037c954815102a638ec0e383031be20de40d685b18e221bc2228c06d1a12114209cc06d1a12032c18480df01a2059409c8e4307e6394c6f193d103f50d8e07180d1106104e603681651a12032c06f80d10052006c09c81fb28ee0e74a36430f8d161a4c19e4139819601b4684818d02720e741ca86f082730634184806d019a059409c8e530296066e0368d090b621bc20a5c46100e201b4709811101c2037c0318027037606b41ab8dbd1be209bc04980f3038e386415691052376488471d413980da34249e880e301be03440cd40cb819a01b406581390296059c0b48e2e829704e4184806f00da377c1fe8f3a82730334065816500da0c2403781391bbe34d41fb83fb1e6a0c3ca3c4139819a032c0b3813900da33f40658165061225941f98e2d0b7638f209cc13900da032c066816719fa0594184830f1c5a11841b18f65031a16f42d68e31039e19fc21288970de201c40368e0901c2018c01381bb06ae36d413780f3014e052c70b467f8052006c9a043638052006c0fb867f07b613441b1467f8ae60d8e0658165019a51dc036816719fa4bba187c0e301be03442dd819ba206127209cc06d019603340b38cfd02ca037c0688043009636d4713830f03761bc42de871f03f5032e18480cd00de01b400d80270196377c0888363289238b41f984611c4e066c0e7867f1c3604e402180491b6a22bc6fd413982721c0c03680cb019a01bc6ef811106c638b4184846107e6389c0cd81cf0f121dac87880711c12018c44f92011bf607fc39383ab1c5611246da80f30d9e43ea44fc06d00de374c6ef413980da032c066806f1bbe04441b18e2d06120fcc71387890ed643c4014801b07b60f7425985ef1bf6012409c47038f121dac87880cb00da0c241b18e2d07e6389c066806f1bbe04440018897084a393a33fc06d00de377c0388e090052006c15380f921f625b444b842507b5066e065806d06120d8c716944900e238240378e310b5a066c19d89970cfe2494199835928ba266438287031c660ce42fe86910c1e265233fc33b132e01b4718806f1bbe01c4704830b0cfe38923c4c0cb00da0c241b18e2d289203340378ddf022201c470492a91c4a0e1c71885ad03360cec4cb867fa8ba266438287031c6617f44ca83838baa183a1b1c06d01960c241b1947f1c5e038c06885bb093a0c2403683630196196c4a4846f0cca386c0388e090d9e0334713804b19fa018c212867f1b6a024c1c180f10886488c45391368cff113c228c1bb24450e0e184806d019638ac2338099084a0d8c71383a500de377c0388e0919fa018c051840f08b21bbc36786651b72386c6f580f1038e1d521b1c06d00de032c6ef8cfd06120d8c2128441089638ac23383ab081e1dac1c181c71bd606b4911440f8ff610421c1c0cb00da033403784811bbd0d8e066813101c60344014801b1c91032e06580f501de0c241fd83f706c63f347e48def1d410d8e33280cb01de0c241fd944925da35fc7559273061f00a400d84511b99032e18483fb00e2032c18792ed1f46462c4bc8f80861f0334065830907ee01c41878f9d21b619947e4430f819a00f406580810cca25e48f240cb8e7e0e0c065830f019a0c241fd806f1e720444878874b007a00a400d8dd1084a11240538eaa861f033418483fb00de3ce408880711f461cfc878873d007a400404c83ab0e46373c7c040cb87061cf43fc830900e201bc0658f230cb6199479e83631e55032e77a873d0ed2033401e830901c60344088830f0b761274220844b244605440a980c70196071c20781ad1eb1103e212873d0fbe442439f807100c60eac20783f10e4e14ac11c911f1ea50c3e03680cd026201bc1874481822205421c3c1cf02a10e0e18483f700e23e741fd8fef0e7a1fe4036865b0cca25247e4836388de17f415586388613033407180d100e201bc1b1803d061235ec7cf8f3702ce12041c1897b1ff216ec24e84250cca3f2c07a90db0e7e1d2c2b99223014e06ec75443838902033403783091e6e0d8c0b380711f3e00f400d80270cfe3fe407b83830e7a462c8fe8f7e87070c241b180cd00de3cdc0b38111007a120433f8ff901ee0e0c2d68ffd039e118c1c383590ed2053c181937b00e23e7c0318255054e37b21c1c30906c603340378f3702ce04441c18ffd039e05441b18309019a) (ReplayFast.packedGroup 6 0x2496160904e923317f439249178db21b6c4c7490f843e0a0a485c13106012416102824691fb4fdc87c48f78436230a470c3672861236610d862f2675235615d824c91a720ec3cc48d18062007c11748c5a362000c00892b2917f0c7412548bd840a092a459c38d26d922be1d283ec8e4b372c39248ad88fa07943828596914f080ca1348a18d7212ac2c584ee913f162c970489b878a0f0c53f45ff807617fa2a1c12d0a85225e0ff82b30479224e143888f8bde081c1164831944201fc55a482b8d4a225a39bc71f0cd117fe0779175010116d60968547208515f648582551a55148e0818090873b0ddc94b8370872b11e42a2859686c7176420c8622869704240fd82eb067715b41ab93048613008c1d8943e831b047418f92aa8297081412741398d121a0c34790d702370aec12440e387fe10cc02380f308c20e94a2287e922661f8c40583c70a02122a066d13307d1032e029910a815b18b42f0406d8d4e1714a0a86c680c717f4a20402981c60344038806f019a0c24031802900da0ff401e83f707f63ca47a28f4d1bde199473f8f3101de0954056849d0cb610947a885fd12f23c842909169288502b6037802900c60c24066806d07fa0fec7a6946f0b5e3d3a036c06f00da04c46f383f907ea37946f093d1015900a6037806d00c6032c184811b031a00a467a8e15073a04e439b90748053038c068802900360fdc0a5833b093a04e41ed839d0e6d0cee1fb85730296223a0c6c11b2602032a0a5c06f1dea34da08dc5bb00c6052c037806d061204e408d89791bb1046e037806300da052c065830902723bd40c686d5019a147408d8ddd00e2376c0988251113625fca42414b8612018c09c80cb019a00f41fd86d500de063477a819312f216f478f811b1e5e03d403780711e4e094c0c986f1072a375c47e8e7c827301bc4d083f707f63d0a031c30900c6148c1a583f707f604e42d68f0b039e052a09cc06301960c241a583fb0daa03340b3803d067613ec09c414b8b3203341a5816706120fdc19d806309f60444098846d070e25fc3b9851b115a20ac45e857d02961b2a1a5c5230676018c06680cb0bfe16ec06680cb00c60cec29185ff00de16b433f806d0612148c03180cd01960cec2ff85ad06c616d42de81110daa0d2a1b1ce4507e639521a5c46d039e0d8c03686f102360e546988dd7054e36dc1a5809301e244fa2ffc1310daa22dc29445f98ae2137a291c5ff0196018c36a8831067613ec0668523007a059c4498837027304e484785f8912700a400d8dc08a47032c03189791dea38542ff86d510620ef419d84fb00e201b42058e111c061fd443588930b5a1af4291860f0cba1b2c710825111c117fe06580630daa3bd419d88a10bfe14a41ce94770e6d17fe066813112fe018c27d8831077a03340b3840b0fea21ac03880cb1dea38540368e110daa0c2444f85ff0d8a262409a891891430cec45045a38aae1284260413989f6044445985290b4612cc09c8386913f261c09a8916829721942ab84a10295225e86186f6912b07fc6fb48318676018c065883111273bd4014801b28ee0e74449873707b5224e77a9050906320c418483fb0676018c065818d0b7a3bd44bc86d508c201c403686f102360e546eb8357035a36bc6d9834b1b5a36ac07c82a70606224c8dd483186120cec03180cd019604c4418897f09a23bd4780488f8de20e761ce88c4906f04c44bf483181e6010c1fd8ef5022200a400d83db24b21b54212806d0b7a16b48238395035a029c1a5874d06061db486f8157039e37ca3c4d0eb047d1c0e9ad85a48cff1a1434084f88c0f08a42f844898ae61162243c7110e0d120e181934488a318f41c5898086c701c40368dbb1c190cee03181930195052e40984c080c7052c0f8814b0612018c1fd83fd07ee0cec812818d00e237240668167019603841b18fdf24de226c9c9829327e10d8e0388fbb02ce515219dd3d1029751bc184814b06c6018c1fe83f71b9203340b383fb0222032c038833b0b4620dc3ee845109063eec812848912b2121c9378fdf21b61cf43b492a9070112260388fbb07323f7c12a88e0890f00a400d946a89070ff41fb8dc901c6034445f4451872a25641ab88f722de23821b1c99728de0cea0a5c93f02960334031816706120fec1fb83fd022201c433283631d7a3ec4a2790db054e11bc2fe873d0ed21fe41c392a928ba18f21b1c30900c60ff4365886d1066038c068814b093a03341fd813108964c24038920127e2234c0cdc55b0b49052e066806306120fec1fb83fd026201bc81284f70aea066c771814a833701bc27b80e301be066a0a5c0711f7648043034139a48a1daa031c309019a04c4036806307f20fd409c8e41029602b607180df00de00a400d84f7015a0f6c0cdd31f257e165a0a5c30900c60fd41fc806d0272390406681690262052c0cd8029003625fc4c8419b83e222f20a5c063019a05a4098850312fe07c44564139819a018c09893d101c6034424e80ad80de13dc77d85750676235427e8503132d018e09c80cb0612033403680ad1ca60fcc2308e430cfe052c0c6836308a2066c088806d00c6053c88e876b0126026400190f11b7a39442248e4e88a301b468480f301f236f46e18e22833701b418480ad1ca60fcc721814b031a071c6f881ad03350d8e06f83030196))))) (q (q (q (ReplayFast.packedGroup 6 0x141c6ea4cc38aea1c2a654cca919854bde1df85a2a5db424436248538942214a974c1c325c703f405e52d382ba450a967c021006a0f6a661ccc30aba155464f4cc39942156466152cd8cde3e5a95fd25b0f8a0bec33b8671259d14d62508534a57b500c17d52b3a566282a70ac67d0ce238521eac573016e0f52959c5010a0a324a955ccd10a12321a954ccd10a1a2832953cbe109fa2f0a950c2ef0d520c4a94ed0f909e14a6694c8c5ca5370b3c1bf4dc99b922dac5c784fd1705372694d8dc90a122d8a94dcb670a062df294cc50918892f4e5e98503177d282e50b89fb09fa282a74cc5571d314a5e35286a90d4e2fa2303c03500461744303527f8ae2050c0f6939d038549f623c847b1ec149d606780d903f549ce04e809b038549960e180fd03f5496e43792d2a4b31a842d85193a3265042922c485282148fe2868509215e27f2915c2ed05f548a6a3986f8a437086417d52078ae245ae251916aa3fb3ba41ad94729d93065c29c47ad9d921eb28f7c2191e9540c636d90309ec31c3c7b04cdd99ba19ac33b93daa3cb45648ddd04d10ca19ec95a49118ce2244243dc62d10f546c636c86a50c5a3d428c5cebd0d951cd61ac8734a2eb4c5c99d4a33843e0874519516b8a2e136266dccdb0ab2155465a4cdb99b61574657516997ba31a41ad8ce08baf1afc2eb8694a2cf087c10e8a389bdf15bc05b83d308b5373e34b8dce99bb1a5c6f74cb199ba15542ae8cb099bb32dc2ac8cdca2c312142ce4c4f989e31442ac8c62989f15542ae8c4ea2bf087c518515d8d2e4b3a792c05d07b937be792885d0ce237ba553c219154d44fe9ea8300a26f33942ae8cbca23f158c252805f00b6137a58acb130aaa2c52882c69d10991cd639a86c6a20708746a550f3a1224bd286dc2cd0709434e317884ca1974f9c42050c3843e087451450c18ae6432a85bc5570abe32aa850c5570abe2dc284fc21f20f141ee41487eea0ef091c30744c3826a130a813c7c5204d413e27e83c30981411641e87daa06f017c1ef50338ada1702818c4a11f2d40be1e2931aa04f19c417d4b878aae156c5c34ca98aae157c2ad8ca8a043155c2ad8cdc9bab04d46ea4fdf81763b7a7b2c56b1ec93f7610c8a969fb34f342644f3f9e7e21027e9c21d14753eee01091609f731714353904c9f6f0bbc357872e9f6b0d648604fb3843a28ba7d6c7dd22dd3e5e34d93ac9d033a0481d4f65892e17027b0c6b10e0d3d7e35386c69eb311fc31986689ea31a5c8af4f4f89fe3c927a6c21f1e970bbc17d4ec59d8a1b8a1dcc03500460ee27a3c0e901ae3d1a7a4c85d107a02b27a3c2eb1e5d0ee61dc83b10c0d3d161ed85f09e8712147f74f4189fe37569e78dd49e7f20642644f3da6364c72797c47308f619a2796c21d26753cae24288049e4f18b40364dd39ba6131a792c69d259d3c8699184c89d1741dc2f14e8185de4af2309c093012a3a447458613012a024c4a393a10bfa3a0278fc6bd0d2923f647e84f69e3b3af43624f1b814240e426c84db076204fc01b4f179e2a323c2878a129e2b142428689f89e27039c1bc4f11a59a167a787c6b90d293c2e2b783d325d13c261a98e3c9e0f1a5c34c8b929e071c3c6ec4973805225ca4b7c02912dd3c061ad8df69dff07741bb4efd8066008c0a34ee38d4202ec1ab85731dc6377637886631bb93bee09a82fc9deb04d48694edf89fe3b7c3654eeb86a2352a774c6ad06b61be2772c1e701d53b8e35080bb06ae15cc72d4edf8ae62194436881310664b8a76ec7150e0d3b6e35e860e9daf20644204ed18d6e183a6f9cdf31111375636288650f7a204c6ea4ecda57a1b2a6f0c6d91bc13b2e43286ca9133213442e8865213622643634ec9a1360c02763c7bb05f53af677388649d7712842994eb9894214cc35293029d631ac4a1c4e9989423a649654ea389f613da74cd09f09813a56257815f262139fe98d88649cfb1a3c0af812e9cf712bc0974e5ba446116a72ac0f90ea539469c08e2e9c9f008c1174e498d021bc2722c2e3054138f634f93389c4303940fd4e19a11e1b2a441c8830d89385e07080369c2b4bdc2604e1180be116a6fbd2db207537ce43391589bdf426c17e4ded8d2e1a6c5c14de583a603aa6f1c2e50e6d0f561ea845a9bc3213443291589bbf13f427f8c969bbb17bc1504ddb89924f2c180495d805225726ecc6b10e15375e103822e9bab130c6e9c67d05f9374636c86a5259d373e8ae86ca9b9b4dd40754dcb869236026e4c4fd09fe2daa6e1c0f724353706286941a9b77017c9534db981e245aa6dbc1c922091e860e487a09b6703dca254daf812650ba402c3c1100936b6034938a863303dc18c4873839e21ca6d5c2af06c922162328884910303dc440452182124a72266c11309990116022852091bf01a446f4d318aae4f4a695c1cb285933be2b293fa94ff15a4a0049a18d46503a4ccc46f271d265e079923e932b0af49c44199822e066229bc5550a6d2646079927c931f0abc13148bf88ce21fa43ec1d110f921de158887690e300ec43843758d2e0dd2107c20f117d224e02f889293130644291439583be0e52416c5731059261e2b593de93031ae4a0c497986b62152430c0ef10c1238638a88e08a87077c2a141398c1204e24bbc71927d125b6388941292cb0134a104959868a4e924aac70f2141) (ReplayFast.packedGroup 6 0x2952a52cf8517f151fea3f94bca8b748ac97f5049a94a37eca2d8f6299c333046388b97156a338434e9048a9cb1294a5454e384320b3c13e54e184320962a6fd4dd18d330846348c32a9bb312c60d850917fd22763658865102620ac44e8cd19836168c612489d8aee227460c4ccb99963342a6dc1e509ed536606a80d306ed4ace36092d306a24acaa6bcfcf1f0609cc7e254d1863e13d2a5dc4e309ce082a915c6290c8a09ba594d22b16521124a5d40e185e6534206fc07101c2037a858ce9521622682a6ac6c102ba13d2462cfc71c4a3f8c07c806511894a7e25594a8965348ac35092ff0cb252ec2b9929e96472ca42bb8b22a9a737cc57654bb81fa4e72a52d4a52975526ea4d8624a9a30bd401b54cf88ea1272a66c35b14c1532e1648248a8a701a4a295495a92a2e42a62c6a50d8a218c436903f106625e45ce8ba31736403e2ae900ea75b076493252b38672531419a500f890a169218ccfa71ffa0c648074a0ba566282c9d68ccea98b0b0c0f08376a98305f49ff8332a013402437a8fe4863317f418c53f98d9621b44198c170aba1674989c485181548ae05d922b06ae1a8497f93f9291a4c9498990af295d529612b82511c114fce242840aa6274c94057809b286e24b4252857101d606840ec854aa4570d5c35080ab0ace4782811ca71134e143453550038d8212bc17a86948157185c0554c6da9961bda055c6a106ae02ac2b891e098d313f46044c4b8a0613fc60148ad995231a463643758386079c82140ab8c8618fca4d861f04d609a431983570d4209c432c865b0cba0924378856d298a06f415082170bde22b40558c47255637248018c4b0d820dd48ac835910ca0cd43de922aa00753249898c149d6b15d46f940ab915a18cc75a94a5299220ac7568fcf200603c42158469074e02aa456c63306a20d2445691430aea37cc60a8c331842521c6044eb59d6a40947eb902301e210a422f80ab0756407a456c8ad27e64aaea608c95992a4aaa9f9d4cd182e4fcca6148ad85da22b48a154a5a94a30d28a1c15d09ed22b6456859703c6450aa66ceb5204a408c2148c16a98b1a841ab86590de215b4a4d82690c86027ca6254c9a9923082a65cee9174615dc5d054c9982a0efc60454c7968e2d141df8b42a98b521429454c3993a0efc66c5485925a3b92866c6c121994fce60b8ecd290a0efc5b653139d4e4fcc7f652a781764f8a94cc15d06653186989852897af4a9c5eb4c4b86ea0d6c5e984ff173d311e6238c4b18c213f46364c47a532140c27f8c46a983327466c84fd19d1325628184ff192951fea3f92f4a97f204ca4bcc2d0b46308a634cc69292d52f65f792f510ca204c2d18bf0a9773e54a2d8e1aa97301740a34f8586b62ea218ccf851c623e9c7fe9007007e516c18c54b782c24c42634cc690aee31b2a5acbdd179e2f5c5e190b317c152ce3e58888a8ff51fc4328813173e168c5d054b18b4630aa091c12102461a52a57c0d701ce07eaa56c08d03da023a772c1ed1dc952ae0eb837681571044a1780aa925b00a449654a98ace15221ddc4ad0775529e1778ba2a94b302c60b94871845528e7a58baaa15742ac77454a1a6724ca42b38422a93f057427c549b86ae1a8432c865d0de206f414e549798ae31a463090b3189552567668ce8a9271b547f747a184061e82a43c485290d339e554823719cd524636388650f7a3d2c5d18ba117563ae45cf548f97e62fc45f78eb917f552362b6930481bf01bc06f83770665522e258854aa913456c17d5487877e13f48124df39be622eaa42cecd170951fe1ad8856a10715b4841513f843e44fa4e2d0af138951f64e5850f16c526e64dc85030a0e26d24dccafd0a1e26e217cc2f9098d51ee27a927109dd51e613d85fe918b0fec4625477a52e1b12a36c3c528d951ce2c3896c9f67087c7d952958e264a52a37c56d26511ec60f888b2850b1ec4142546d878631eaa35c3c3133551a61e0899aa5bf1c4c96f54618ae2136a488c9110bc5512e317944aa8871a64a2148838d4a220aa2ac55b1525513e1ad944d8a1a37da8f2c6a50c5e087c8f2544b8d32087c42e9413907a426c18082fb026219eca0984dea43b017c90e51578f561f6229ac55b0aee14d48ab8854a89303e42465443843e4afaa20ced70b4550be3ef8748a85b1c4438454278e2250c2a10c64d21a9506e1e283c318e94086098941899a340846684efb85de3bea7e9c21f1fa5457e10e915e9997156c2aa8ccaa833145c9844fd39fa62b32824c219059e41228b5c57122d60ef490b4ec58ab604d47624f3182ce3cc2a09c3bd0bcd4cf699e859ea823156c58a50aba1563d2aa07c1430a4a136a3d6c21f0f5a0a0a37dc6ab0df51ec63d88842923f19f448f54038ab615545bd49a584362692a00c4fd0786168a9fdc63312a94fc61c0933f05f94fb611b8602a7d34f5417d53df877a45aa9e9c3c316c14f4602a8146a79f04d46ed53cd826a3f629d6c50b19094e96073849ca71f14145b3538b895a3c3a9c4c6971ba14e067d686e2a6f712b434a5377a1e21fa2859c3bf090a13f485985a2a6db208c40a85a29eef08641678f76a5d34ba49b5c05903854d762b39328a6b70ef42d150dd80be43741ed53398ae64ca299ac55d0ab62dba991c55d1bc14c7643588490c054c0e23f85750b3934c609a8d30a603)) (q (ReplayFast.packedGroup 6 0x1a842ee8703084a14d420d8417063217bc22d86650cb6488c24c91eb0c4a4e8484492d501ca165c0fd8aed05a6450c56742d382ca25bc83a94c11d5e2fe47c28fc71fc6389416983a507ee0f2218cc7030b9e17c466f83d50c22373430386a10142105c22083190dd252b433486450c3e2aca74ecfbf1d3a3db2559c96f19923b94294835129ae3fec8028e2f07f62c1218cc41b0de24784331862527420c640e1906722ee022c824900d1ff62acc7d2431988820e540e98cc90b6a410c09284f120ea4124a7783189d5b173c75695188e0737b41ea86d915da302460a8c330c6212142ae87029d5f3f847f986f51fe93ab62f8805d1765332e05095229767546c7a24acf86e653ea4b1c35b159d2576532855f14cd23160e1906722ee402a44ed17703850f5666f8607118a0f5429ad2ff0cb6115a1eac8c50d9621b441988651026337c303841b07aa332ca4b83bd08b611fc2d28c3487ab0f5437488c508363734a8a8cdf0c0e2274319865b1056116c2ba8534913b106c20686cb10de1f7443688330cd211fca4794e322de29ac0cd8a668a6b0ef4a3f889d093e4fda1eac611118a106c6e686cb10ca173ca8a8cdf0c0e1a848f092230c4a116c1ea83bd297e1b2c432881308360ef4014917b2742106429a81c320ce45dc8068f831f4a3ab47fd8fcf04f617f45754535814210340cb8395291e538c29a80e11d2a0774959402992ba00a42d18962918b231401a8023077208a4a8c48c599be1a8446292ff23c24cc4a8c48c58d9621bc3ee88c517652fee17691da976737345fd8aef22de29ca462d5372a1a173ca8a8cdf118a1ba47578bb32a212e665a08e811731544665782070c493abe374950d0b9e3d140108caf176718cc4158575035a4b82462d5372a1a3734365886d1066173ca8a8cdf0c0e1a848f092230c4a54ec10b90dd22f60144103805b0386074c1ca909504de035415181fb118a5024429c86f0fba21943de885316b72ae47a58ace918b0594a048349118a2d6c7408bb2918b23142ad855d189923162cf85a50af215ec462951112923fd47578433188554ee30893a10d42373466f91e12a2a181c2f88f450042014c02e81c303a60e5484a826f01aa07eca9cd4090692412418c900914d6298c2428a64aa6f03a432185cf0c4a4df47a2802104dd54d606780db05d554ce19a92d306a1528e5a98aef14e60864a51553181c2476aa45c1a32915476e255940c8a9b476c2a64ef981d23be2a97d17b0c49549e10992b2aa2b37342e794ada13a4e9615c82bf0c4945c62e795272a320ee432e8f450c4a00847d5c2b904dd337e2b985710ace1b9c6e6917117bb3cec5ee4cc980a652b2657c6690c4a127406a826e9917034c9d24bddaa5a5434a8c4aa59916337c5528cc9195e2f741df82371f5545fe167825ea1ff039487f5171aa4e3d727e2d17b2a1d3d762e785f10cba4bfc31283b10572108c77cc0d705d537360fb871f06aa1a848548dcc932f011c4cb4dcd8e3e0d5435086f106aa181c2b381ef03e607a42948ef905ca0a7438f82e522f209a4a9685971b993be6a8a85730ace3be438f8f3ba9fa54b4a864ef983de54548a681af037207a41cc838f29fe0df4962937f0a523cec1818f5d1f8a3be48bf8fe69e77438c0b18e2f1eba3e947e28ef91fce3cec0b39170aa5b190c79792fe98f73ab48028ff11ca210cc63d4c7d9d5a40147f88e51086631f2a95c1db024a058aa94c0d501d212743345527a6fe173ca92c65d0c4907760ee9042a58b00c496255158e3e0d5435095150de1548e1d88036aa430ec4a8fcf2f084554562b985670c0e0d54a6195152a315476211847909ed546e1d885f0aa334bfc2e7922b2a2f008401a8f44aa2b0ee42e7950f1e8a108c010951381d209baa88c6f50b3d543e2e786250c52190ca86c3b90845530e17282a0999f13fc4ee4cb5a9863302649cccf196a0efc64954b1a9623082a85c17b09e9181e30381bd2a1146464098c23185a302c8c88c16aa131c7c1aa8de8a96b0edc21151698b9e526a5e9cbd30a1253c2456c8ad195245a41ad8be10aee52d2a83c7bf05f554167178fcf04aa3e926f6c69d1bd9540ea648f96a2ff0abc8bf54f782ba433498792e3858e0922594c2050d8213b4a5d837306923cec8028fe71ff63d747178fcf1f4a118407a88788c0f181ca7b8b290b9e17c402b94fd08364b8aa80cdf31415067e0cf81d5025d53fea6e8a0aa6171ab4985517d83ca165c07483768c0f181ca7b8b290d42173c2f8805729fa53fc2b9917c90a73c048b78a548a6b456443787dd10ca20846368853253629545358a690a6a299aa71cae715ca3ae4571485386b61bd45d08b9f10a62e8a8bed17d29c61892a7fc0bd01ae108aa7ec5cf25fe18a4103922a8c0f53dc5948606a083108497f4c6d8d4a45648208c6ca9ef173ca7b54fb8692402e7f3900b0dea40328decf4b237a4c2aa7cc1a10a9553de59485f1051e526aa7ad4f51d9a2d2aa7ac82b1d9a15dc5a454f38d42478497f48cf8052412446754f197762efc27f8bc2a7ef31849fb4ab38bfa2acaa77caa90aee2a9253cca790aee29daa76c6bf01c21a52a75cb6d1d022f12a74d03d10ca1ef4a518b52a9cf00f404154e38376478221fc8651006538c5328a6b0c62157421f54e390ca1eac16794e3050218c45a254bda99a) (q (ReplayFast.packedGroup 6 0xf3c25293c90b9e1a8411492e10b1a07ec06880d5021254c412685ef2092408a114c39526ea13c4858952a8037173c0d9802919be373430386a122e2437475695192a2e360c20f8bb30036014c11486e9195e18cc32281ad25c215d47729500845312ac0e1922323c20e543128ea327ee4e8484a95392a5506ce0d985cf0a6a17c20d9cdcd0052337c0d986e909f61a842e7950f0a6a4e847ae83d517ba4bfca2d83d70c66196c59193091be6133c0a1939906a2023c360904918da29e20d9cdcd19be1a842e7950f0a6a1bc432c92ff087e5434a8b951283431a8472d40298342181c0d98029092e0f4483240298366373401481a119be009c1e4835105a60f5c114808f16662ad464e8b97106208642f78dfa85a7129435082d329190f260a18ebe845306cc6e681a1004e00a435085cf079217c4a7e911f077208a21e4c6a1079e0f5c114d3c90d9621943de89732a62528a0d9c0290342181c0d9849720ca41bc1de841b18821b2ca5f8864836700a40d08dcd22e208a40d98cb484530f2486e81b318e22ccc55a82cf1f9208a47eb43c9836631c45998ab5172e0b3c10c8f711ef208a628e835083672bbc6f68c1716a6308c53986310abe06ca014c1a119be181c0148229092e0f4422d422980520684350948d19be373401384a504520ef4169c1b709bd08a60148dcd0342009c169840b15da447c114820929fa0ee45a8911f12de4f242e786a117f229c41e491db1f09102e2e786a10be20f3c1eb8aed16a22fe44b793c914e20f24a988f848793086416786d32a622ea2169c0291b9a068401393c90b9e24b416985f10816447ca9742d380520f5c1e78dcd03421a8449680272792173c169840b07924bfa205c64312b90f261e4841f0d4a1b1443787dd125a4f2438e8a7f12ba436c33443c996821a9436288650f7a298410c82fb17f62e62169cadd125a4f2438e8a2715be0b4c1e4953112c50f2635286c510de1f7443587f510ae0dfc31982cd04ae19a423f840a85a71a9436288650f7a4f24a988b5a804f173c38e950f0a6a027c2f88f5d07aa54b497f945b0c8a009c96c40298342181c01482d3092e4192169c1a11bda373416994c90e0613248ac886f0fba0f246e8863122de2992264c4c91e763742381cae315c20efc56f42d39bda0b4c6f6870315d90f268ac886f0fba20aa014c1a11b9a181c1de83c9092e41bc20d802915da2fe4a588a711f5a206a014c49720de105c20d89870e3a1a943628865102600a44ae891f0cd1257632292d8923f125c8378417130e173c9d292d887930ef40d085cf1b9a437475695191766014c6f682d307921c0e5a886d91842305453886310abe086442e891f2a050f2658c8acb14722c140f88351138601fc09a8dc685a74bd443787dd05a60f24381882ba2de2572381cdd10c622d1431892f510ca1ef46068f451c2a0bea1e4c3c909932fbc2af8bec87934bd443287bd1ba218c46268b5714ea385490d42d3a5ea21944098ae315c2157c2648ab9026a07c44d941b384324afa0d0c2d319be181c2e789c50be220ac1698dcd034225cc2e789c50be24b1466f86a107921ba4998870301420ee4252911f006e137c8bd820b028606cc312808f0a96197432d8b288793173c1e489c583420b4c1de83d1196231044e28c17186a338420694e50aea4fe2670c6cb10ca200c318855d262610ea4e2cb3316222cac51d8b070d96121443587f5081601fc4e24cb19b9a0b4c0d083d12a1e32c41308c4f1eee33845994f778d2e1b2c4338aef10ba18c460b4c4f8db630b2567c3cf094e137a0d0c61103412ace5598c250ab23042559c5550aba303a429c63f0c4906861698cdf0c0e173c42981a112de173c1698cdf1b9a1a8455985f1258a53f429a80a10772129488f803709be45ec10581430c4a453432e865b23c206b4594854a956706846e68bf9159e4bfca7e865d0cb630cc5598aec96472fe46198ab31646534a567c3bd081a2bb461986d918122d4460a84850d3a18c42ae9192956730245388b51182a12147bb443f87ae2acc374843e8343173c1698cdf0c0e0684429c3d1260e20ae22d865b0c4a45ec2518f0a8343173c1698cdf0d4206842f88535094a447c26c917b045218948f081ad29764b8229ad4fd2a1e54341039512879317c41698cdf0d4214d20d0cdcd05a6173c56781a1248e4bfca2d93a10c66084c41588570aea0d64a7292b318d906866e68cdf05a624b41e48acf07ae0684374843f094a0f5c1e785cf1b9a1a842f788530c4a18cc4158575035a152a429c0a10c3e313c7a2885316963db610c8a6a9e8b2d1410c8a6490a71a5c4294c4fa15e54c41a88373298a3e1c37a8f7a90a718c4991443f9f8a0f520d0cdcd0c0e337c169892d159e0f2455986a1081a0f5c1de92f50b9e17bc8f0862504c24e840d0886f0fba10fc13d83848343068426a814306a23e0a0d0d2f5038606840d192f31996549c4294ab39566543a567c3bd1b9a0b4c1e492f510ca219c34b86d9159e103497f8633105615d4a728c4f10ba3cee3188bec959f200c5f68bf317d615749224ab3aa1a03a4073826f0062410c93f94ae87930f2497a4703aa1e4dfc79d45358de21964312917b028a07021eacf5d2a410f26436883315c22b7c8078ae68633075ca6c81fa85a70f5462086110b9e0f546e68cdf0c0e) (ReplayFast.packedGroup 6 0xfa26c1c403085649ea10ac26f042a188a3b0c03d0ec133861c883890de1337e0e7815699930e941fa84bd078d330e08385ab299d33062e78624996b3ed43344cb18c821892657c3591985327607a80849927156c7a04c7d8aba213263dc0f9070931c6206862298db15c496b4c698ae2425a5fdc55b09fe3c425eec4ab0b1613e25ebcee9296642325e9c6910d120ce25d9ce090bfa38a25d6c64125fd2e6619e869309e91e560ff8795112d2e5e2308db296b707246d5448981761222599c571281d01160788044919f1c3c46742d38ac20b4a594c6d9189d2c8e34e8f0686130edc184423b80d208ea55ac1c925252a96033911c94ff0d548dc4a7980ce3c12505c5fd225a018a4e2c4010082020a4c3c09521f925ce34c90d292df1a6c790495d8d324e9a4a4c2e305ba03aa48fc55910b9233e358870705963762462c5270dad22b602e83da913b4b6c363464b8c964b7242bc2bf270920c61b5836901d51de60578e448e6b1894492860e8e07026c05084588a9f0274050854e8c0f057c1c945ed82be13d22e8c15f067114d6349930e89e31a2c346812e881702c422b40fb81f602f206fc56701bd06862ab90308287036c70b40dfa952153c2c481df01d502ae5e98bd68037006c30380ab01be0d5c1e885710341037e308801b06ae1a84a4686071b9a006c1ab80ab08161c0c2648225044e085c2b886a109e214d406f903909be136409f8143006e1bc433186610cb20a749d085d103ae4bca2e8c6a10ba2502c21f82ed09f604c4199814909d217b439a8c9d23162db239ad495281604c439a86cb198220c42428e2c8e6b21943de82ff16a517b62f68c0925ea462c43689c90ef205ba381c57106a2050c0c984e08a6b24b400d8357081613241128dcd015613c411382170ae21a8481c84df09b204c409f8143281613ec01b82f70ba21bc434a86610cb2139c1b983490e0614d462047038bda30248c589c9166e2d9ca278b548bdb17b4803897b1c6117b6804894912f61bd4712440b80360d5c05586070ae2102a278c57124e6050c93a440b8d423772055c61100360d5c30380ab0ae613c420541b381aa3882055c01b0c0e0d5c0d980ab0d421bc4331829d27423734303801b06ae102c1a8829d125a1a84113808f291a52bc8d092750a521bc411286590bde4bfc3819041006e522c0d1857503b2070c9798121256617b4a6e873518f917b629485ec8e6b14a41a894dd28ba5314a828e51299a2eb2381c42300661b4e9b084cf83860f260e99042815737340d9801b0ace15b436986e70b9e526c26783c9015610749bf91a10cd11b4e26494af286a0f222f6ca0b18f506ce303801b03661cd4278c57306ae17bc0d041eb85ea410a0d9c6a10c0e006c1ab885703660a7404f81eb12de09a437884f10cb21b4a278c8570d42006c1ab86f10c0e06cc14e826903e20a8410393a1013e07ac4b78dcd079202ac2f686610bde1c0c44e84f1198233a464e8cb51e8522769fb869329ed13c61b984f090af181c00d835703660a7404f81eb12de1b9c134952d1dc913c61a488ad1d5e2a947f48577192506ce27884c90bde006c1ab8607081637342b685670036181c1ab829f274207ac13892af07920ec421180e708f24bcc0b281b32532215c4568c4090af3dec7528e250bfe20ae7cd82531c491cd62b98357081507ae39a81ea89e313c400d4735803615cc1ab86070d42173ca4d82690de2027c4968ee509264fd229acc3529d253aa0f5c01b0c0e0d5c6e681eb081613c414e93a1013e17bc10b86a104d25234378865925fe24b436994dd0a691b4e97f841f1dc914d62f685350d96219465491910d4a10341b9892d29221b4c462870388f23b92369c395298e3aba2f6c349113a1b040ae8eff072a43b2278c28722d1102e15086a124dd07ae0f58dcd0ace006c278840b079114d686686c125321a4c8be949e8817154c2b3856d081610343528dcd0ace15b410b86e70036173ca4d80ab099e4dfc33483b1095a1074645859725e64fdc7579491298d13c62b3801b1b9a0f2400d860706ae0a7c9d084c903d615b42b38dcd081a0ec421180e725e64a6415082cd252e1b1c43787dd070a523a0f5c56d29ba37342a985670ada006c0f584c9081613c41a485d1042e15b42b386a10d8212b40ae843f05da53d4319856d0ace1b9ca4d83c926fe3cbc33484f91916165a278cdcd003607ac26485ed0992133e2b386e729360f249bf951e8993173c2f8443f8d824dea205d2ab23223b2a1eac73525a507ae6e6856d0ace006c0f583b1079302ac97f41eb81564bfc2118479036741d40bd84f6804f4db475d401b8c221a8400d871d1b9a181c013849711ae419483783d119923d1c0f881f503d60d440d985eb005106cea0b834b01d6480446740298c8a4e943344027803600a427d86a10366523401381b7263d009e6e68027003506ce00d8cdf03661a84a4681ad05a7160497041b380361c740d94229a1422dec2ac8b6e836745c45ee401b803600a427d8cdf0c0e06cc4b7822907a2116422d84e109b202840a2868f20724c1c103865b0c4908a600d8cdf005231a40d9c4fb29ba0f44946401b8052006c9558c41247e30d200dc02909f6337c0d9801b2666537a00dc1b3005213ec00d931f036e06cc6e6801b07ae337ca79802909f64c7c0a1808f06a2)))) (q (q (ReplayFast.packedGroup 6 0x2a1c10e8b6a9b3b17cc6ca89831b390dd62f983749ecf054c0ca82df004a00ac8d98d571b1a0594019801f08ba1a8434f86a307be364430c85f31306365a6c6c0f7032635fa6abc02500561a0434291c702b613e20cac1652876054c03986a111a2043c1728d57007e372c1818159032a34fc6b2814f20fa1d0c6c6808301ee19946d24d8d82a600cc00f86a10d460f7c3328d93080236926b2c3030192030c0e68f671b1a0c846b24dcb8d3e372aa1dc6810d0a0b9427d813b281e056c27a540f8d3e0d44694527781ee49da9fcc13b1a51054e00f82e7011a054c3328d0682a7007c01986a10d460f7c9fc82e505ce340432e8d0d08ca054a9fac193030e4fb6684813b19e1054e00f93ed27ea056467a830302ca043c350869f0c3217cc68183a507d61fb483e8152a7f3007c01986a10d460f7c68083f31a054fd634f834919f94fb688593a2a79345b424653a9a7424e7c14f53a786a24c3a9d1c69f06a233f29bfc2b10c754dee87d8a7926eb00541f445b78b6e4682227c101089e533a9b6c35b17454cce2cb854d01d54cc608391a2a64712f41fa89f2a6370d6c5cd53139482430c53d52dd8c620a0a96bc6d918154b4e3168afaa58b0414048453b888e14ec811423187be00d4118526f804249ba78fc4a31e3d4ad62b783d10e05223644689788a9b037406c80a1013a1532959c0a1013e50ea777c1671ddd4a5e050809f0c514a4e2f983f0a4ff13541ef4ebd843a3af48ac51bb806a00cc17b51718ae20d5492c41198ade0f4408c9306a2071b8449f50f5813e028492350f18ba608949834ddf8b1648326c2d3a1027218926bed17310c134e669c80809ad7105c3114d39822243d40a9437586ea34e469b80f7130534ce41d8ce3a56a19ec2f24ac58c5a2442554c0f701ea35ca09dc13b150713ec8814a818222054a1bacd3d0cca34ca0facd550cca352209dc1f502f605e467e803d1ad604c45548ce3150235fc07b813b1af20dd45414a8183ea05ec0bc8cfd19c62aa46b58a81027603d4562413b83ea05ec0bc8cfd007a05943b08083002a044c39f87431a821f8c878881d03560f1c1e5813b0a263464316912d10e12a06350869f0d4637246408d7d1501338e67e83fd1af52aa60fa817b1ad61a8434f86a3097a361454185031b92338c6be8aa895071a7c3518dc9150635f48b84d8582f61a8434f86a309fa13fc6e48ddf150e35f610e927e86eb056c0bd817919fa059407b859b0106361439e91091af636ac6be91bb06e935ae0f881f4958b19946b54aa78d524e8c7a54a4b94962e3410d8ac4946728cc5538b24a51b1794922c67b05f53f167e28082a2071a0434284f483eb148c0fa4b8f84362b020fad24503ea141c286816d0d3e1a8c67e8351153707dc60d41f582da07d45c786a30d3e30820fac6a10d3e1a8c0fb81f506a212f467e8a9b1706334c8a6910283eb1a7c0fb83511af233f40fa80caa48b491434f89e6a4ff1a843518d791a9649ee02f822f24df00d41ef5245a47e1a8c4ee523f8a06276291bc6810d0a13ba900c62f225943be87785e08fc344243f051bd88920f828ddc479089246ea460c0f31b5610a446043758dda1bac0e1854506e946ee37586a10dda1a8c1d8943507c215149b551b9839a12028cac5c5276d464e07b89c4a3231a0c31251898c96470a44ec6a9113945f62c99438a2f7334c6ef8ce2a2b7140c8ad51718d421a7c3519169991e377c640515b8a1233325c7c69f0a0204d45c74cc9809633228a3c6af27d9450e8ad94e0a1531a8c1ab90a8a25b087c4885121a926409288ed31b25e126b634a860f21ae26b2701ce0307fa3e3250bc021246d26b61638329048d22d63088a13135a185450b88b5139a24fe10e8910916b184450988b5127e18bc31689bd140617543278a5119621c444b687cd082e07949ac91b3214544062b783d109b1215e23e8856a1fb1ae42ca870a9e7b0efc2af862d1e7943b623e8479256d437625594b485ab3fa412b82d4a1a7128ca6a50b18d46158c37848bb8aee22ea850c6ef053903ee02680faa12f2ba455c821d144d42264bf85690a2a017426c48538baa214a3dbc7b705ad294631f92b6923311bc48c44e18ade1382446c88d24a528e65578a51043e28e25c9c21904362e4a56cd089167a086456c5089843a086c55b4fe9807e3fa283dc03f010541961268249064e435a82fc02f07b9410608b819ca0634e64137502388f250d2806c20d23a1402e1da83dca0134e6484a42d5a3120b527fac6090d293fa612b80809f8b3f143a14fcf856620d27e2c81d0a213efe01d80829f0b007c7c24fad812e02547414f8580660f727c1c7e50ea13dde1ab946e9ebb078c82f4f47841a0b04123404f809e051a7a2c10303f53d0e008801704653d0683d86389d7f019c03483168e5b0c5c75f80670e593cee20d92c29e430b24126489f8ac6227a488cf210cda2442790d1bb0d8d3c1e07a949901093c1622f848c8463017c1184ee58d324ea4336866b1d153afe1898317039a0542757c6b90e0e162c756c4790845190e79786430c453a8e24c9146911721244454e5b80be332a722c58b253d388635691bc9c2f47142774e1583a6027408591209be7075c8804ddd80ca46526ecd0d7049537460e784809b9b11b4a224dc788c251126d9c09f058203aa6d5c4670756) (ReplayFast.packedGroup 6 0xc0c72e91df1cbd44467b58e6701f2095c01f80850e7a44248888e631b064622888cf6b1cce03e412b803f010a1d143dc873d221244442f99177231339e423d8dab1ce145de733825701f20aac9d082d704e63992888d19f1ce211ec3d48e78a0f7040c8cd8da91ed6095c01f8f72a0ef0e2c734506d831e02427b7cf6f0a4540960eb834a9f770e647344f7381ee02127b7c18f1cd13dae1fd83f907e636a473a91e91cd93d9e13991dc909f3634731820501f2213c899882908de01ac3d485f327424e5473282c7272e39ac0e68e5d04961ed61928e688f530fec23783ee86bf0a9404b934704e61ea489c87d50f6a1d549bf835f05b13c167dd808c9dd7241473043b78562507a062c61f1cf239dc23882b905d60a1c14480c51cc2398c0ff8eeb056a0edc31c884f0f22090c1818e6929420d22775ce631cf21a3c34580e708f239bc3078e77287217f41bb8e6b0dea30fa062c665018a39ca29ecf4707d70c8473440c585724e8431f8e7908ca17cc1758289076e344473786630de214f477580e7084610942238e6d074a0fcc1f587ef226620a44058639018a1232775d3a10d1639bc035863f0c2a39e423285f300e23bac2da8e6b1cbe0adc04a81c90c721f54734875d06a203dc0c78da89dd746d497990ed2871394e04b945e9c8f094412a8e611b5236766c691eb1ce536366c18da920da39a26c3c5fd08de44cc3c883eb002e018a6c1c0f9056a09546bbc3fb123135a62208e6c941707145058e6b0392073472f8e5d0a8a069a505c1c51a221c14670837691bf1ec473448b39cd221de0bf81831b520ff473a47b1838a479c0bd81251cbe0724735838d269a22ca03ac46f0bfa080c04b82b500d2282c1f582550fd21fbc8998e6721d621dc1818075226a05ec3d8407580ea237c08791e68f6354ac72f81c91cd604243d885209acf05fc7344d658bfa0e9423783f09aaf0d5c84a4d4ba5364cfc90d4d418e2203ac32591cb287134fe69f8e4307f6409269fc3f307ee394a69ac62f0c5a2c42693c5070a1a3332692cbf51a330d6c5d24a8797ee0d6c5d3496395ba258c57749c5a94a310244bd03b17cd16362c681f48f07118c93b47598ae6116a393c0e1261d114e36084f283eb159ca7c41858e2243f2064c57308a5026e04d8f6b05523dba04dc2a5055e3dca027c2e50136013c9d193f5013633f4027c69f05ca013c0c78350809f013c4c48d80809f4fe406486a3030a013a0ccd3f91b0106563508758830f183c30c41718276360204dc09b0d3e0b941a8817b030e05940fa81711a4a06ac0cc8d2682e3026c34f82e506a205ec0c98349060605940fa828b02e200fc032813b1ad234fc04b8201022235940a7876b0e4e0e8c35086a3016a02ec1f08d93074a366204dc1f505160b9c16f82e5036a1e0ca07809b1a6a06ac9b18d408137359c04d806500de473c0ea845d295e12540d591891afe35041bb80f7022606523c1c16503ea06d4145809b02e20b9c16f82e504e2359c1008d290356079c6a0813b022636040be88971aee263c3c19256912f34d46a08d670d021a1c1b8837706060ce4379911100e246bc3b8864b08ba20a49bf8d8683eb0b9444b8d1903ea064c4e28d110276348a4e2c69f22ed225e54389c5112e03dc54386ed02e200fc34f82e504e205941a881f5014a1d348999141010a094c6ae865d2752361c2f98d7b08ca0fba44bc69f05ca225c0b283510cca35fa44bca8704e2225a68ac4711069225e4388896950f1a7c1728665150e365c1fe8da51c8e35fa543c2e5080a0fec34f8d991c8e35ea216c0ef085927161388870912f199469041f58d3e0d4468c417182e20a1c341952482e3225c17282711a2a05c416681f507f6354244bc65d112d220e441848c8ea3016435086a30ea1225e14591909107103c404417182e221c23a8c3b1237905c634f817086eb109c782417182ca3baa0a9c0411b05032634f82e50192054c09e835082a703240a9817101de06d468c4171804a00ac0b891b30192054c35088d11a9600fc17382e504e200cc00f813d08ba1a8435181b503f634642cc8495014a35fc3a8880f092210041ef8d7882e3054c35088d11a9600fc064811d1a6a009401580310d021a1c16f827101ce26540da83371aee346412380ef014a35743a6825306161e4444b40c9804a00ac343868505ce0b7c064819f01d503261ba888302a60b9434f817106a21a844688d4b287619946bf80f7021e00cc00f80310d460b7c0644375824a0754012802b23661174172869f02e20d446a08153287636043328d7f01ee019408786eb0d021bb417382df06ea07ea441c15305ca1a7c0b88351281e50ec6c086651afe03dc032810f004a00ac37586810dda0b9c16f81671a6a04948e781d51a821174a5783758b5a4b7c0e1828b1ace0ddc0cacdb71aed05c60b886870d0a067a0b8c15b0d4223440a9819505be009401591b31aae36340b28033003e05c46aa845d0d421a04351868507be353c20089c50e8e203c2468427237e354a0b8c10f0d42054c0ca82df004a00ac8d98d571b1a0594a1d8033003e00c43518f6701930f7c22e86a10d3e0b3432e861906ea032439e907b138a0fec6c740c98d3e1a8430c845d0ed21fe46ce85f30d061a0483b8303029e03240e781cd0c7a220c54383fb02e12a1e350869f192e)) (q (ReplayFast.packedGroup 6 0x44cc8aa90eb1cde17f4031d45700c5090e5ad91cb0c7a0c3403481251cbe025417191351cde090c6c3430d82b603a406a81251cbe0b8c012802b0186072c0e48e771cd641c47b78995058e39e46d48e671cc60954737891904870ff48c8415b9cde056c73c82430056009403e83ad01d614f473182e301da3dbc8cd8f6b123236a20adc07d02b639ac186815f06f50c36015802500fa0eb407580ed02b639ac29e8e6300d2049472f80950252049c1718d110de61c0438286951cee072c30d8e7108d214c48e488270afd090e737815b1cd614f473182430e5e39e2121c125024e04a41d6802b004a01f40758d110a7a398c12180ed02b639ac0348e5f012a0b8c3d086950f621c1473b81cb0eba2004186861b1ce11ec603e837b064639a23d0c70106620dea397ce471cd249a473343ad875a0ebe9aa8e731ede47346d443ad82b639ac1d68e6906461ec21d6c1251cbe0254171845d0a7a398c034875d10020eb473c845d012a0b8c0349155105239bc2fe8638875b117423e847b1cde39dc738830d8a6221fa0adc15b061a08cc0928e5f0a7a398c0938129048601a468884ed0d2a18741d6430d82b608cc0928e5f0a7a398c093812904860c34889810f1cee0ebc6958e70875f397c034861f075b1e847324243875a090c73b43ad9a2239bc1d684671ce10eb630d84ed0d290c360ad8233024a397c0e4853d1cc601a404a82e323924d340ad81251cbe072404a82e30a7a398c0348233239200ac012807d08ba0c168cd80ea848711b47374233804a00ac03e80ed26aa03ac23b8e7282b7049472f853d1cc60094015807d1cf2056c076935501d639cc23a84731cde39dc73885312722517c43e415b9cf2049472f81c90a7a398c034809505c6343c6898df316b6455489a90eb2266056c73785fd1aca26641f88e6d002e0ebc1d6823304860c34182943d1cd21cbc6d4886307fa01fc3628e750daa28726f9c6bd0252049c68885d50d2914f63da853c993b344435e8ff48a7b00c412342e385c60a8c018824705c6327473c82b70a79327617182a300624742171ce63054e399c03e802b054632741598e6b004a03ac1568e65056a39e40188d11212a1874171900306e1327673182a71cce0acc73582a31be60ad432a8e788f07166c3c1458188ca0adc89a417b9cd6074473b81091cd6073472e81c91cbe049403e817b073207ec2c090428fa3095464e475782fa44f2196c3fb08de1d5c0e881cf1cd6397415e9077065a17cc3e8432d857a0fec237832d0fa34d5403e8d11069605f473a859b0fa10cb62fe8e63065a23523abc3fb26aa11bc03582b1012e472441a875d20fa1cf43f891990eae17f4731939f11aa3984181803f010a503c72e937519bd1d5e04b82b108de01ac9aa8756a33301ac9aa875d0fe24662a47d3a1049239940fe948d8562098aa3fd3a11cc529e653c83e8a7eb43ac453535581ee18f203ec07d1cdd05560208e6c80fb01f40aa47e787e649423e8c7e707dd01f63e88e7308c201f47318f6f03a6075c6d48e5f1cd603dc43c47d18c7a1f4499fc65b1cf1473607a933ea39703d431e51bd81ea3fa231ecf6f1b5101f60ea8f6f00f914f61f58e6a80fb01f473c8e5d0c7a36a203ed48d040a083403e865d053739947308e670536473203ec0d301ca14f472e91cb00fa46f412380211acf359c88551bd8a7a46f28e5c53d1cba034c0728165239636a488580210f6a091a8e5c53d1cba03943e88e791cd24fd419289048a7b039429e83031ede36a403e87d100fe39e49fa81d303b24e549aa8e770be639bc66f846d28fd14f606980e5048e0084102853d02ca442c6d487d127ea39e229ecf6f00fb07140728da900fa4e549d0824d1cc24fd4732830304ae472c73c80970562399c72e86651ce64d3407b81d326aa2a9203ec07d02ab075472e407d8c1639e4737846f1b5201f40728247040a398473481550c2a0d220aacda91cd2095c1cc8e6680fb39bc73c85f3038a0c0c0aa87730fe20fbc1f8807d0022005455282b7056214f4735548d81ca4742a45c1e129b54fd6730825727e951fe3b987f107dd517e41387ec8fa32d6c0ea81d303ae397472f8e6b0c7a398c3e8887896b711bc737463d80ce18f43e8c0f501ee495c733463d83ae39ac15b81d91cee1bd423881d31cbe02540e280e523921d743e887d50c7a17cc12693a106062d6c732545d802239941f885f32741516e7a380971cc9513e1818246a87703dc6ee541f8212399a29ec53d1cc946662f99198a81f0aec9cf824d239639821d3c45f074e10429fcc65b1ce54fd632e8e66a10f0734033830b0f2644d488d87910026090a3c9c00d001e1e4a7b3c0f905460b1c1618e631cca36347238e61225e421c7b353a385460aec15e8e631cd6080c18582430ede437a9cbc29b04e6095c515537f9cba0cb47355363854a09cc16b534d88c239ba8ffc1631cb90b56152827323fe0b528efc1cf0396397472f91df222344446d4526ba4d639a29a4ce69222a398299fc6651ccd495e3328e72a3d70fec1fe8e730b5639d28eec097055e44d28e5c2531cd20c9473151c7a3e64d228dfc1cd237b39a41928e5ca32313a473a500d85460a9415382ab1cca398c8068e78a31309440ff82a701f211f423d8e771ce20264230806b1ed636ac3f7913321d644d411e81cf0396) (q (ReplayFast.packedGroup 6 0x8cc08681571cf205fc05f8e7702aa056c7318e6f0252397403382e3004a00ac7b788571ed636a4733923504861fbc3f890eb0e8e0d840a68086848739bc7b581571cf202fc73b82331ede36a40948e5d05c6019c086815502fe48d423e80631cbe00cc6d583e91ce20e942a284231cda111c505423382ae39e40ad8e63017e39dc012802b1ede215c6d482551ccd055e08680bf1cee00940318e5f02ae399c8ea8e7302b6398c1718e6f0bfa3dac7a0899882af39bc0ad8e63017e39dc086802500563dbc8e28da91b0639ca086c15b1cc639bc0948e5d05c608cc08682431cf217f48438e6b057a0b0c7338e651c8e3d9c8978e730f2e1fc49c88d651ce24174736410d81d2056c73180bf1cee39bc0948e5d021e030c9aa91cb1ce6399c08682bf0572055c73c8e650ee217f49fa424382b6398c0948e5d05c6043c16582c51cd639940e6830b0fd508ce0ad8e63017e39dc0318e5f02523974171810f0a8a39c404c8233048639e41658e6b039a469a121c0631cbe02fc73b85451ce214ac0ad8e631cde17f4209423381d202fc73b81291cba043c0619355239639cc733810d02ae1dac3fd823282b7056c0318e5f025a04ac64e423380c6397c737852b0a8a22fc738415b82b60aec73391cb025239741638e6b039a0b0473280970485056e0318e5f025a00cc00f8025005600c4688824704921824a764155804a00ac03e80ed26aa03ac23a8e72817f00c405f8e6302aa0b1ca2780bf1cc6055416381291cba073c73780631cbe04b409582e3021e00c46888cdf0ee61fc40ad911b012e02640088e651ce20fc42f9824f0c420cbc34a415b8062056a0aac0bf1cc600c40aa82332396399c15d815b82b60a6e2f98248846739ac1198e6f021e04a472e815519be1dcc3f8876d017e398c0e780631cbe04ac03382e30062446c8ee80111cca0fc416085f3261e093a119ce6f021e04a472e815519be1dcc3f8876d017e398c0e7806705c608cc88d91dd28b908ce0318e5f025a34448e58e67057641942f9815a82ab02fc7318303025215d40318e5f025a00c43bb824a817f05547338e6f046639e42fe829b025239740e782e300fa0c1405f8793210e0c0c228430582aa399c73782331cf217f414d81291cba01f41a5830502b50a6e0948e5d021e0ae415e8e651cd60c2c14d8cde869739bc1198e790bfa055473381291cba073c171810f00fa344484390fb1cd639a40b2838b069508ce0aa8e67025239740e782e3021e01f415f823302fe446c182c3030a7905560aa863c832f17f4723811a82ab472c0948e5d039e39bc1718255023617f473c815502ff025c04c8e650c3e39c20aac1291cba0b8c0e78e69021e43ec88d816526de0c0c1858e6b071a463208dd2c91e860fc2031c11b00c639e4012802b00fa0afc11991ab00c639e40948e5d038e0254737806705c6117423d84770eba39c473987f107563dac1f4411b9cce04a472e811b1cc605fc734830b1cd60c0c0aa807d269d05fe73381551cde0094015807d02fe399c8e5857e82ff1174230830482ab472c0318e790236398c094819709e239740e38e6f05c6043c03e82cb058a39ac732830b02aa15fc0ce846d08c214ac73b8e730cae4544257914880c7046c73181291cba071c04a8e6f05c617f4237806302fe399c8e58469075e36a418583ad1cd505fe0318e6f0236398c2fe81291cba0ae49d18e6480c739bc08d8e630bfa04a472e807d02fe018c8e5815b1cce14f61858451a4d639aa031ce6f08de046c73185fd025239740e3809500ce0b8c8aa875d21d61fc42288e671c8e018a228c1291cba046c73183af1cd20c2c7358e6f08de071c171809500ce4554414817f0bfa01f422843af8e5e39ba0bfce6f08de046c73185fd025239740e3809505c6043c181911b02b739bc0948e5d021e0094015807d01da4d540758e7308ea11cc73b88731ce1046e01883af02b6472c08d8e6682b7065c1d7815b006205fc2bf415b9cde04a4018846f1cf20b240ad824e875f0ebc304860b0a7a39bc73c872f88de15fe0948e5d012a071c08782e3223514f61818f470c490f9e1d583f0875b0af41618e671cca472c12a8e52821b04a472e8025005601f492a810d1cd646bc1858e62861b0c34042436184aa1f44186c00704790a6e3b788a684870b8c0878031223605fe181824a82b70bd473d41558f0a1f4c3d387810f22080c185898f047a0b3c1b041299cde056c1218e790592398c1628e6504060b8c00f80d5057e399c2bf8069024a397c1658e6b2396049c18680950252043c0188d11053605540ce878522261e9c8e4898f08da09c473b822d09da49020aac01f02b603541218e790592398c15f8e670afe0b1473283ad1cd2080c171823f02fe36a403491cb061a049472f80950a5614f439f875508ce11841f38e711ce61f4482e81548a7b056c1218e79058a3994164853c82ff05fc885457f84aa359c6d443ad82b6090c73c82c91cc60b14732820305c60eb43c74243861a056c0928e5f012a0b8c1218e67057615fc7378e6300d211bc3aa935524ad15fe0ad82431cce0ae473282bb0a7b398c10182e3075b44e413342438486398c7348127025200c41928c9d0495090e1218e471cdd090e8e582431cee11c41d64469a39617f444a8d9d1cc10eb61868069024a397c04a82e3226a) (ReplayFast.packedGroup 6 0x18c01c8e63054e095409c865b1cf20904a0e8796827317f499f412988ce11b47388e7700de39cc23a8f6f1b5204a41fb91eb1ad21272094c06f1ce6018c01c8e63054e3dbc6d482552396246499f407580c600e473182a7239601d473c846f032d01d69fc806f80c600e473182a71ede36a412a91cb00fa360c0ab83fb08c239e403a8e65013e0b14075806f1cba04e444880be80eb00e47318f6f1b52018c12a82a707f6360c73c8157040601d473582cb025204e472e9285013a397c0e58e7709d2056c3d18266827334440e38e5f0cb206b436741298072398c04b84611ede36a41fd8063054e09548e580bf80ca48d203ac0391cc6080c04b84611ede36a41fd8063054e09548e58065246a11847b78da907f6018c01c8e63054e0954038823d0f2e443439e87d100124a42038c1cd02f500e603191cb1ede36a401c82a305920b0473c8e6500e239cc2328e6f07f601d4730884f017e17cc31c40bf9ede36a403191cb00720a8c1648e79058239940388e731cde0fec03a8e61059a119404b807d1cd205540c987370cd216f40fd4075807e095c04287450f724d8a038ce6f00720b0473282c91cf201c423782c71cd6018c8e58f6f1b52019403a835f1cc101d6102934a80e33dbc6d48e6d07ee01c401c82c11cca018c1668075117a4e5c73040759ede36a473683f7008201c401c82c91cf211bc1608e65012e0b1c73582a301d2018c03a82571cc239a40a586d50b76064c2dc849c80eb472c7b78da9237e3772038c0390582214a01cc07100c6472c7b78da900ca01f401c8e73224639c404c8e6f00ea119c1d582570cb639847348e79272a44544828325055617cc7358e5d039a1cc203ac0391ce601c403e840d00ea39dc23a8db30cb6189a03ac0391ce6018c7b78da9004a01f403a83fd0cb639d473c80bf0486073c062ce5d02fa058a05fc2ab0756119c04c91cb1ede36a4032913522660fc415591cb1ede36a403292c70f661cf403e85f3272a39847f481650556451489e407588ce026401c8e7300c6472c7b78da90cb639e415580750e5637742f9803f272a398203acf6f1b52009403e824303a2073c7358e5d017e058c39e8165010d00e60318f6f1b5239bc23080750be6182c73c82ab018a00e412b8e61109e18e201cd1cb1ede36a418680390012010401f88691cda39843f785ef040a1ee48c7822c818b3dbc6d4873d22121ea203ace6f00c60b347b78da900fa4e54730803f04ae0c343a287b922ee0924127941680c7399c33280631cde0c147b78da900fa39cc9aa83fb08c201d4738919f2266202c0628e65013e46bc731865d091a39e49b982b507ce224c1298e60818b39bc1828f6f1b5239cc03a8e71233e1fbc87581390252398c15688a7018a22040bdc30311be3972094c26100ea018c03e81288273098403a8e711cde39cc031807d02f6398c094c139025218aa0bdc3051ede36a48cf87e92272080c15688810cba39a473c817b291a0af48c240c588c23dbc6d4935500ca39a41c58e6b02f60c2c8ee8791114d01d6031807d014246bc7318e731cde3dbc6d4865d1cf20ad41f382531cc201d41728921213101d67b78da90cba39e473982b507ce094c73086631a22031403a86f10526330411540759ede36a415a83e704a639840628e65065a39dc734846107f64d54182807d0a7639b41d2898300ea05949b785a703f5031615c946680c739bc1828f6f1b52344422e834b0dde0e6c1d7865d0cca39e473983b71cc604e49d483ad0c1a18441ba8e7108f239dc1968e65018a018c34a43759ede36a41fd9355233e44cc4058375091a39b4212857107b10ede138845d1ede36a415a83e704a639841438e6504060eda1f3cf6f1b524d546bb43af85ca0e6a1d6cf4721c60a7a1cdcfbb1df10d2e688839b06963be21cdc271060a1174688865d1cf2198c3788289052639947308201076d0d2e1cd8e68861b0fec7b943058cba39e41828e630bfa39ba182d2570be64e84732807d0cba39e415d94171cde3dbc6d48139065a39dc23c862885c7435c12442bf88c20fcc90841579cde398c0ab8e61057e39e46c1863c82af0a9c035935508ba363473c847b08fa39c473b809907563dac883802500fa073c72e8f6f1b5236ac3f787f121d61d1c043830d02ca055a15fc2cd23124442127c2cd1cf211ec738847d1cee3dac1d5809900d64d5422e8205041a398473282a5220e477c121c1cf03a24dfa086c025021a214472e410d8e7a090c7358769039a134c07680d5021a4d348cd424381aa4e5473080ed00fa0c8481a82d51cc908ce01f80ed010a05fe12b941e82b7095415391cb004a01f48a08791010e0d840b2936f02af0c0c0b1414b88de39d415591cb07fa052c732809702aa398c723891882ab39d41fe9115117a39ac1928e5d26de07349bd414b8556472c0a593a11c8e398a0a5c3fd123251fa096c0991ce104a6164860b282d04360329035029639947308097055e00fc87340bf821a399405f8e6e821b11ac9d091090be60f9c73740bf858e0eac884879f08d602fc9a38e6125264e5205fc46b075644247339293058e1e7ca478271250d018e18e8e68804b344473780631cbe04ac096802508de11b423384611cf239dc7388e730a8a186c34a86ff20c10096012802b00fa02fc73b810d02ae39e423e80eb2336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c9cd42938c822382142d2130e15099e2398422849f044c3b0424780b64592121c85d0ce61782120c71721b108fe1a990b0847b190411dc6b9285908ce2bb933c845b18a414f847b286d083601a826f058a0d8a101c21d021a0c020cbc6b70d6218620c9c41b24cd05fe0c5933082f700c400f822c82b70a142f1415783ca1f320aac71d208d053e38e9336829b2e245248ac311b22e2a0a5c645249d04e61e280ac825b0f4c3ff41298ce64132086d3170bc9034605084792705031e79c8ef702ce38b2062c1df208502fea658624810f0b941d040859cae396437a8e3a810334fc2008e4c80fb4bfc805862280eb128c88040718a324c22037c35b2535018e20d8628807300dc81c8025879a17e2009c571016e0f4c22c400f88c6074441a400d85964e1a003c0591995001620b92b68007000c01c8109201a399a001c0031cde00e4230919a8007004c0038e6300060fac01c8f6f1b5243940bf8e608007001c7318013000605947348321241d000e04387450f721cf48848013000e398c03a8e6700060ca41978e6f000a39840068e65041a42546ab82a0801b00e40769362800b00e48cd80d501a2033c0128d11040a0214736829b057d000e01c800300c639740e38e5f0026001c73180751cce03b406a8f6f1b5201f40028e6505aa4d22002c1f32689000e00980071cc6000c0318e5d007203b47b78da900ca439c002803f154a398418180c48007018c72e803901da03547b78da9004a01f46888099012a031c001800d1ce2397c040873d20861da429f814f19c24882003c0131cd20e347b78da900fa001c73081ff007203b406a801300de02fc39e910d047a0c0c00780751cce0b54732823f00c6397403893450476071c72f400f800e39840ff806f017e1cf4886823d1cd2004c01c80ed1ede36a4032814d106a0e3400740bf800e39847b78da9007e01bc01c81292335001e037810d0e7a001c3cb87f11ede36a401c919b1cde0fec919830c800f01bc01c80631ede36a405f919b021a1cf400380131cd20e349b78165047a0c0c8c640079ede36a40038129861a39ba086c0131ede36a40318e5d017e39a41c6806f007203b40328d11221a003c41a814d038e073c8748e5f1cee399496a81af245e5362007c097012a003c7328e5f090608f205fc06f007203b403a8e67017e0df416d806f010d02fe03a8e6700de004c0318e5d007203547b78da900fa01c405f81cf1cee466c7378d83242a39e2043c039233603b47b78da9010e3dac73740bf80ea399c0318e5d1ede514c6d4407180c6397401c80ed1ede36a404b8095018e399472f848321ed01be01c8f6f1b520954a0f40138072507c0388f6f1b52004c12b8255021a39841028e62802700e40768f6f1b5201940318e5d1cd6073403791350f221db405f8e63061604a40099424818b081401c80d5048d02fe03880631cba39ac0e68f6f1b52019401c80ed00de20d439e80d5120a02fc730406f80e239ac0318e5d007203540688025012e02640078e651ce2031473082071cb639b4086806f0e7a443409489051cc504a6185823c821b00e406a8f6f1b5209541238e6280df00e47b78da900de466a062c07100c639747358f6f1b52095c0628e630616231a062d45b00e339ac0388e63018a04347368025012e399410680991ce200e40688e5b1cc2003418180631cba01d473380bf0e7a1da4a1240bf817e00e2086c039283e031404a8e5f013239c404b8e650072466c086910902524e82086cf6f1b52100401c80d71a22201c9d08e690c121afc18e86952892151c21294b4818b018c72e81cd007203b406a8f6f1b52019441a91350e7a44cc0868075018a399c736806f04ae39849ca81299cde17cc15f410da33600e2062c0631cba07347b78da900ca00e407688350e7a034406780251a2201d47338e69063a0c9c0428e61017f41ec7374085840a471a03ac109007101c601c80631cba08d473581cd01da009403e86c110f20cf472f869320863dbc6d480390212399c12a919b00c603b4737931107f602fc2a2812c80c700e40848e6f1cce01d473182a71ede36a412a80630e7a44248868071010a04e411f801707d90216031873d221201c473380751cc60a9c7b78da904aa44340128e7308c20fa400b823d0606479c734407180c61cf403a8e631ede36a41fd83fd1ce639d409c84e900e239da031cf6f1b52399c03a8e6304aa00e4076802500fa018c0b181651166021a031cf6f1b52399c03a8e6304aa00e407680d1019e009468883030d82031473b84eb09d239d41fe8233010a021c730804100c6082c8e38e6c818b0a9c7b78da904aa00e4236919b1ed60c341b0800925221e5a03ac02500fa01d43da816280eb39bc0ae81651cce00e407680d51ede36a403a873d1fd23baa03ac15d02ca399c01c80ed01aa3dbc6d491091cd221dc4828e6104ae3fa408685f307de11bc3058e7880e311b488480391ede36a41f783fb233500e601c8e6e80df01042008f7280c7009403e816502c60c7c7344039825200e4731806f1ce604e403182a71ede36a412a91cb004a01f439283fd1cea052c18180c500ea052c0388e6b1ede36a403180391cc60954153806f1ce604e48e5872507fa39d403e81cf1cee39a48f581930eb50536181802500fa05940a691fe829701bc7398f6f1b52) (ReplayFast.packedGroup 6 0x1bc2306c60d18064b5c0388c090e1e1b7c3ec882f0dae13ec45085750b3a11fc3208cb512a9228696b80711aae3022434c6b10e1e07d414246d7a5ae1b6c4508c008c1b01c43068c0880e31b6c60092d70dbe19dc33586dd1dfa2ffc03884a513b21b5c601850d10d24f6c36287dd026221942fc8803077a162c4984efd8db6300436f86750cd61b742598efd29ba21cc362821710ca204c26083bd099230141e2944317fa2b7c05d8cee9dfb1b7c636d3010ac707c44ec40718db6300436f86dd17fe12940388cdd09f631b2038c6db18022ffc2b1807092631b6c60084a525ae1b7c36e94e525fa10345fe843b08fe1c443208cb523ad1b5e3068c090db6300436f89d92602260c5ff460d925a1b6c600856125ae160c49886b10c1a146c36b4eef86ae2b7a776c38f204938fe49680bb0e620b7c1738573038637942498417254d383670685fd1c7d3bae1d283c69d8b04c48624ec38c5a247a749c71f1ba13a3638f90a89cff094467c4e199c32167a73ec563262939ee7988eec9cf305b40b58ec29cef11841f44e758a56108a48fc6db123d39ce06180828f2318b43c84e718c5a17147a44e6f8d523c32736c4d5297139ae7bf85fd1f0d39a67af85c52639399e494868f25f9399612b8e129cc701749b54e619062078a162c6230c520b148184e5f9ee21b547bc4ddb8dc2376a525c36f03090c161828831047528ce5198a4a9bcb02746f2427384e63a4a72ec357054129e61b88edd06f500469bd801114f1396604980991d1915062a08479296902a622f8429091645b40544e57a072137a1e5c4bd00960f2a72ac4f70956165a729c46509211b5e38986d69c9b015c117449b893619a2725c6d91881391e2ed826b0c4939067778e24997312c40974ca5812a47c263ccc79194a0f0c65c4df38b8a08742f24de1a6064bf26e8c6a324bd36e65c98a709b673f4c6d4ca53159b086c10e8acc99d312ac2794cd999b214046744d9d8e12215c3854d8d812e0a9489a4d8791b646dc6d5415b8c5e0b3c10d815a9b07157c1e28f3f02712c3e5878cbb0c622cb2587c62f0c5a2c3a6bbc47b286935a620d92b69acf15dc413448389060e0269fd3cb1e31272e4e58d3f271e2df24e5c9c9139a13f44e54d658db62d226abc6411ec134fe285850116c534ae2068a5080e304c40384d25808a44943c648998d2e2262689c67128e1344698d8c0a9a1f13fc78c4cdf820644a2657c0e1006e176c4d0478f8c5a1e3a64ec01d20bd2d6e41787d916b60e022d9c5b312312d6e657859e8b831bbc37485c1166b15d44464ab588f6108a552c62d08a12a1613486268e4f1a4473e40db81b60384360910f0e4d287607793c08daf1c2c36b92949307260c4bf4a0b86b62cd2501c69105c526664cc8c750a0227c24ccc4fd0a0a280a159c6210d290abe15982af1f25263e6928c3a930706a416949218c82377a397c62d0e5d1b5e08586d68f5307443d449198ab6413a487c6a31e3d24160ec928091bf1194a24477986aa1de246dc46721a1231e21383a6847f1c7c11f47e788c21f9a45fc71125a122ce14790b8914f0414782444f8b52113a3abc1d50ead226e0778fbe91270b948f148918a32434a0b4c1691ba1220635c917c90ff024c7d6487d894642220d3c1db034d216634d885890f301ac55a40df8956037a43bc71726cd21ce34e92be90d31a5c92d484f8c5e243a3d6c62f0f59209e2ad90b2900315c478d47ff854a36e23fdc35329851fbe2cc94108baf0bcc2eb47eb8aba3caa3e8c22b045e081c850405b80b642ea3dac275224d1ece03381cd22a91ec602c83b108920f723d4c2b7230d02060408d3f07fa0fe41fa8e40810302043d4840307fe392a3d4d01d080a38fa040c081203d1e8646d8ff88f2f1c747b24793858e09323c8c55d078a13fc88e478f8d2e21748ae883d0cda50123c2ce7f0d95063628b818d21b11e060db94188eef1f2c18941e38e2a078a3b9c1f310611dc68b8801a8b1f163ca1c476fa2ba1b1433994148ec30d5c994475b91b241148b7473186ae4cb2397c55f205d1cae34b8de08e4b140c97b46ff8b8a451a36bc47700191b3e35c92de8d6b1714a02463d8e3a40ca0a7c6a3029d18ae2818f3c81030204816460d8b063d82043c3530e3e021a304c05f046116f61ec83df00b241ba2d3c0df083e1634075457f8d321a6c640454789aa0b2a29fc5bb234114f602e927e89e304240fd44d989ea0474a3d43378d6a0d0c28f87170dad0cce35a90bf06824efc47083670c2a13a419b833305e6532a269c70f06bd12362328e5485c70cdc19c82c705c50ed628b90be855b171409c41e3855a1c2a0c6c4a32612136402e83dd00660ed427784f503c605dc0b1818d1341120e85a831288d71aa47a844698f32096a228c21d075d0fbe2c583ed89564bf217cc8130d3a0be442d43eb88c212321f3c047078e3e0c05343af8d3a217c371883f0f8a0eba1dbc62f043e20ec3de83afa48a178a1d6c5c30cda4f84312439b80c61a3c79d43758d3a3b121b0c55b1e9d0d7e1a1834b8a3e4eba197c93f14c50cb63a0862886530b2c22d43278aba4582185c33f21990c1641881850c950b6e3058f2085ab1a9c89d42ad8e2a0e8442b870885370a6c1568a908597017477e83de8593028c13a8e9c857f0f145b142ada7360a6c1df8a848537)) (q (ReplayFast.packedGroup 6 0x17b26e0c0e11341124e24c849301d5284e50984ff141131f63168c7c8ac315843784db18abe33322c6c4ab0b19355e10a8626951f156c2af8a8e9a23457c5244cb98d46129434a4c978532393414e4c8f8aae156c6124c818a0e140c4e44c698d4a15542bb92ec9893157c9804bfb90fa14541ee8db091c34efc23e88e09783068c65c4bbf8aba156c6514bbd8ae6355a2e0c4970b812eee39d8c08973714547f34a898a2a36c239dc73b27ba2a225b3c71f168715c48674a899686537439d8b4317362a243548c0317fe4bd4436883303de2fec990857516ce3002544c12f19324aac5b68e81043a2a225cdcb430e7604bc5e281ef29e24bd443688330d4a2efc5dd8bfb264215d45de8b678ace2f049704b4383ee1cea582c4210c451cee097819517362d9c5828beb0e76300c857944d13b11cee5f586a91e0213ec251897f168604c494e82ef05fa15d439d87ba96cf2e6c5828bff17d62d9c6408f00978314a4a9584f696cf2fac78085070ac52c160978c0a95a315cc76441959a222faa097c1950ae21c44568812f03421ac40c64af18d324eda568c12f032a2b4435886a30482145c25188bf06360c8c1c98f0e95a30654097824109462ccc1a349ad8e2219044d688be93e30b0c30649b585d2428a4d4c711113d04be0978711032a227e3518c68825f04bc604446b8e2242a2097cfdf025e1c440ca89f9139211ac4da889f0c5a27c41ab8dd0913f24fc4d4446b939248044fc412f9f7604bc0ca8c0518121c448548adf0dc244b43888b671fd2227c0d68dd0825f3eec3888195215204bc602862f15bd04be56881950e2242a42b8816515e204bc251846b18912bc60ca871121522c8c0388af10dc621343e2886520762c147a68b6a95e301c49b88c9695a3065438890a917821c44602862f15e22b445828b010c8250c41ac8dc09783065438890a90ae205945e0812f094631242868c02989301c4582944b16d52f060ca8b2317821c44854857100e21ae42518c8f1892512c6e78b6a991f01c4578944b16a93126038900b16012f06388807118922f0464786bb201526b64d6860c825f325c78a8c8e825b04bc09680368b27164c075500d8a62361a521c715071e3672515ca2b1485402e4268b5a9457087c5154ff5a1b61cc25b3cb670aaa2d927f4cb670aba2d827efd0af03293f4e1ab912a9f7f078427c4fbb930206527dccfb916d1395e174830591020c12496c92d1cad37964968de4995f24b4657405b925a016a6cec92d1b39036e49680da8b4f24b42d341e3925a078a196c92d0659034649680d0829724b40a54305925a0c127d6c92d2245001e49680069f0f24b48e34e5b925a396a006c92d001900e649680389a8324b46a04f83925a43527b7c92d29d93dae49692e69ecf24b49994949925a2522418c92d1061385e4968e168c9724b43254857925a215a06fc92d01bd332e4968cca9ecb24b4a9840e1925a03827a7c92d2841200649688009e9324b49ff4f43925a46d27a0c92d2709265649689949e7f24b48d94f3d925a46b2798c92d25b13cae49691c49e3f24b48384f1b925a4752786c92d213103ae49680ea806f24b401b4f05925a40e2722c359047511ae038846a90d317649c54773878a27c20cac773032a38543b981950d621a7c38884ab0b16377c7228f0310d2186c92494068327190420d81931252085434488b1858622fa3b9c92d11621dcc0ca4efd925a1dce1aa85670e224ecc37886810b1e1dcc45f4ec78c5e4b4a2a5c6410e22475c383868b0d121aec2a59345196122c63888195116212ac35c858b03ea4fdc14248b18b060652367c92d0d764b7a2c1c92d1162160c3674e1586aa159c71e4d57925a02ec41684891c2a070a337cf970cde4572056c55f078a1e44336866f219602b2636c72f25e120f62838d568aff08742e282ef1f6e3b1a0cacbff18da1a7c0ca87110afe41640388c0518022b7c30a85570c5e301c42e883d11b2298a642d31711b13206a6e8c08865f30146048adf0c5e0cbc5a14c6d98da32046428efd15fa48045b145df8bbe3b3277ec1951d4724b41ab871120b2013c9eb93eb0d061a0432088bf0c8609a43348ea30e0d3b261ab80bb0912070c2068ec89da3294430c47358baa1cd265ac641238531b60ca8c05180230242ab8c6d15be18bc65a94dd1da132d6602819518da2b7c3178c010aae125c2b58cb51da3510c5a14c6d9802155c2508c6d1fbe300a636cc010aae31b45a14cb589f64a520d0c3550ae638f20cac1a1032a24b4358869f0e2219049d988bf1ec20da430689ad238a378a0cac19517f926b61618215126240220cacbff034230141e2862d0abe1ac43208195117e3d840f2860d05860dc46008c0709424ee442088190b46131c27d906306862d0c09a89d88c1b499c3068cb0834306845fe4195925a25b43e681e50c8e1adc38885d514a2214c876893108464d647688735135a008c17381950dda465c33441a1980a30245ff83c50c5a30045ff8641196a0682730c92d03e639826abc72f1d9532d68e194dc92631a2ca5a854124d916f62de909292431c4449048a1990a51b464b47418d2a1b7e49687408daf0f14622460d8bb23ab2038d2d700e22fac38a86db12423002038cb4300e2302433b860d0f7a0bec36b821914c51b5e36d8c010ace4b5c387869f1dde) (q (ReplayFast.packedGroup 6 0x1574395422d8d86336485a85cf09920d5c1168269099219541ce801aa16b1b0c85a8cd9a2ee45a466c84c8a2ef1b0c00d4589983204d44ef42998b1a1de42b383570b12169c4a48269053145a636186558e3e227c1aa84c90d421c7c00d94650c8245a46f186549afb140c2604105820a0a82660c641198128766be8a1ca2e33f8c7f283fb1c4945b637782a0873b19041ce83b125fd434e0ef80ea873b19041ce92fe9f7708645534cd98c821c446ef916c8caf3eec42646558992173c967908b2292195c32a826f21a5283627f8cd88ac31c742b04507941a321c28389fca2db4bfc8b486691df250d28b4c65b20ba4bfa8b2c5030b4545862838c6ca2bb18b43178ad2a2b718b43178a2c9827304c3188ae8a2af1a9436c91591ea2219451a89730c5a28b251aca350c622a42415c82b1ef5452666092ff04de03a4a1a514789fe2c5a707c57d1c1e094470f4b058c822c128a2c27f22ae4a6a897d15704f903fe02b80fe999f143466749f18c821c4435c823d061a27c4383512d8a0e2782895c2510625449e10d8e8a9ce30f1473851258db62b92763c4cf1d8e4ba2458c8b10619228665388a0a2471a64902430d8e22190418688bea23b11ec38345d98d1e17641ee84de8e1b13a414241dd83ba410c0ef870c8cab008c01086570caa09bc2118628a22b0b0c31286270bb2108a2c8c59103e9444632a8622861b4984383403f807e0c322e1c5c325d534d60a58624993334d464c420d8dbe083401b4b059f32027c36f8b05006d0e763888ead08461e94073839ca21f19b4745510d8b8a180a763c0591d8d26b638886410d7224844d651078e2219044d6c9ad0e0d44062ad8c2ea1ef2fcc2ad8beea1e3157c60d50ed8c5a1b8a65ecc3526da2fca585c62d0c5e2c2a205c5730836102c2d34c99997a18c45974b15962a3262875c699232927ce01a8cba8ee727cc3b989f88edf19ac3b750e9931e0f0c5cf4f13973a0d6c5f64ec7899e02f406990429c8303a4789496f90be25bc7cb883f27f9334e2ec820d841a390265dc5d921d11dde35686f90eee2222651d16922b645ea63bcca30c5a18bc5844b039d8e31dc3188b02994f329c65d8cd299472c5c3188ca2973f308c5f7835b173d32ee1df83c31975329e1e083c3194d3a2e34c8e8aa1d348ac3114fbf8db6309a799c68d0d2607947df4e41883218a266cc5071431288666c8a208b13107c2c44ccd9c823cca650cccd077e32ca58cc3c1078632824fac9f513fa15dc4fb429d8892188414e49c38baa243a4dcc9b9163214144e150e780660f7a872c5710ae60f62814c63f0e69174e2e985f09c5f40a471750e39e8e0b6c6604fbd9f7a3822870c1671e6d436e870939f0741436602f83dca1ab3e940b58f22a1a7132466592469ff7214c66086189c5f3feca238e2e9f7b3e7c1fd8fa29f33189431380a10dbd39967328fbd1c0a09547bc4e659f3239947b44f299c0a3e441fd8f8e9dc301741ef4e7b9dc2095473d4ee19dc2059c79442318bde08c2868cf631d2e09dc7c950cf86d23502001c03d0076000a4bdc4fb08060ff495882571f111e863d0897b247a38b2814d0291c5a0fe4714502987fa40a24bdc97b07e6389a19cd2e306711e663cc825e9ed71a6c42f883f0786178433c8f968d9f161c3674de98ace37a26e0cf6b1b814336572855715c5423e0978b6c98bb31441e28c5ca01f1424807908f2079090e363886510ce20ec12150c39076204c2f084c78cf2131a08cc11907a243c4113892c9e33140c6364ad19e32168c0988ad08daf0f0436b50b586ae42d285dc55d181942e65a3855b16953b7e05d8ede913b0d6c44e50b7843a3d2a85ac567204942ce46a8f210cd142c60a2813f1ed53916166865d1c8a0dfa851c2551f8d42664168ccb254d422603f93f28b2b430c989821b1575164e2ca85928cdf18c42af83bf0cdd39660978c869c2f03a470b415381de054a056c4ff015938fe1ab8e3e89371c7424d4e5381f2394a3dac0ef0f6904a63358128920b042c4824c99825e3262253c0951cb1009625380249dbf156c76f422d845a1892121c6990485421e07991fa8f2b01a43ca430980660c220c6c6b3031908ce2aa8232891b0aac2464e1781ba385a2d3c4ab0b4d04a636e812885930b34164424f82da093a7dbc69d1f6d184e309887e8e771b0c39d49ff87860f044ff507b931e18bc4b14a0d8a06143c506507787860f046064061816e0182838ccd50ab63392837cc2f0aaa309a45ac5090a1e22d2647cc8f1832155460d4ad1877a2b42832cb770abe2e02830c6e9053129e60d182d281ff0a5407f447788ea11dc53c505f943627541ad89eea09f16549065047971a13fc5bf4c3f8d521a9c5f24a87950e30fa81cc1f3060940d638890fd0c9608ea819d0b7194615646624db1983a157c6094bbf977e36c46594d2799aa141c50d4cd799ae141c50f4a139a4e284a817d33516fa157c5b9502d806612b4a3d5025a4b2006a80ec4a32825402e617855d182519be7dd866e9fbf1eec3e3908c9f7719d42604f158d520bbc09a850727b52c561df8cbc867b143c2818a0883d707ac19e47ef8fde2c542ab8b1c85774e8415d4f0f8166115a5e0c4af0bd90db61b6864d284d05660ac813d17813b2609a85071e390aee12482bb053139360f28596817f4e8405f45ed8d82) (ReplayFast.packedGroup 6 0x13c331905884270d5c8c18730832f084c24c868b01221b0c0f1834f092e17740cb839b10ca196c3328ffb1e8e08ac8248a27076e28fa345d0af0426196c0f185dd0d8618642ea89290d16065e320819711623fea345cb290426177439d8497073621944098b7d12e632822a6c68b0d1e1532109c6c30426235c38e8c690baa294401484171e61084e36181e314320d3c4e6839b10ca15cc2ee8a9d1b5225442ea885312ba1a8c6f784a313861af41099031041a0394014813f02561ba4932495d8bba1cec4de81e306e61b0c294895d20f63f9a6d4c6c318d3177430c4a198bba1cec0f189cd06e61b0c1a4822b153a28642848a33197a3dea54ec41b1da128660f189cd0bba08ac36183490e760dcc1cd8865102642bc5be895d153a41ec6348a27043a3dea4e6c711275643fc9a9823c937b143c2848a19139a47944de4d93879a10640644d6b8ae602dc7084d4184d24faa2dec41b0b79349e20c80368da70d5c3694b878c9e1cd24aec95d16fb1fbc9008b73970e500c5be4a0d941a4aa20f1c1e316e60d54749437b81a244720f1c37b0e2a2dcc2b983550d8607a40f781f327ca0d347248a43219e078a1cdd1590d961b1c354839a999f320402d4ca98e3e414a1bdcb730e3e414c94b81f319522a440f4837a99532dcc38f9053252e07cc361915b03d2052c6b58f0c873b0e746cc4ca195c62de45724c81806a393a638cccf225a306a5f1ca171f0a001a5b9c5dd0d8604a40fb8b730c312f169008ae2950b08ac094454d916232c21cdcbe30a122f12196c62f224d0a5e0068f490c490a461de85e483bf092c9d08ca08167106c2b2854d0956508c8ec92fd03be0a4422b80b31ece052c54242918cbe2a142494289892e1c7431f88530cd2013c1448154834b235c24b871d0ad6106c322909308ae01640598297052219a41cd832d034a052a634cac116f22b0a54ec62f24022a72322c5650836429c34286830a924b0c49481df0c8a052c2498f0e984b1904096830492bb1a64426895d1aca22ee10f91248a6722ec6388532977b12945c6c92925fa18cc75a4b79878645925b9c71f10a6294431f822b050e2d9e79791a11bc52c9638893aa961b1b6461d476f8c5a4e243b7908e8b872a242e189a0959b4aec86f4ac78baa3dba555c5f30c3127c649089f084871a5c121866d0cd64eda550c5090edd2a769c48da91dc92a4607282c31a692956659863116491e3e6128e7d18351dbe316878f07821dba529c3c1190527fe640947c93f3281450483bf13f11dce4ff8772913322643358677218926d61ab8bbc825b1c7c4da4025804a04b251dc3531cc1288e34c90ee930749cca424915857a3bb22bfc69d0afd16ce27f85b291fb128c47e439d87ee364a094c129052608b409487150d860e7417291790ef2456c1b583691a821adc30c4791927240e21cec129119a40e214cc2ef14a904a614c839d02520d4c3c881f716ce305c48a8a9d015a2aaa48ac62d127d1e4614c839d045a07dc89b871f113e07bc4c1429982521c7c85482988e43157c3904299825207dc3c882e50e3e4564431903f122a0a6465491b1181a13fc2098c0e922b07dc3c88915195246c4608491582520a668bc82988f2304a41a98b67025207bc0fb917905ca1c7c8ac8863207e08b45098c2f08260a6461347218c5a44121cec39d025208b45ca8b7903ee2e440568e8d17090e7609481f722f20b9438f915910c640fc854839d16de2dcc27f829916e2104e45d8f5918d10e76094839d0e3e42a40fb915910da20cc43587f510ca200c41d86a503de1c84056841316c51c865be916113990e760948e8d045a2dd48ac886510262dfc0fb8b8d208e0e745c4891505310e7675c8c69084e168a15fc3bf211104a6116839d057e04a464c9201127e28ea094c22d073a0afc64c8a5316f22b340fb8b910aba04a48878f50857f4f7415f44138c5a1ad420942bfa2b2219436c839d045a0afc8f28721146a288a390d1e522fa18b457042bf8f220afc8ac8865205e1b644b942bf8f221c848ac88650c5e086c15f4791a2b2219441d86a5157e2b0431681f70f210e76116839d19322e545588b2f043207dc672913710e614340f78a1a9307335450d8d271ba90e7611686d90d4a2b1c609839d1ea2402c1168b0d22b221943de8867045a1a5c6d88a91123e260c550439d982607dc5ba839d171936c610c8837906e0c02586cc131b621caa563d3dd158e2c3458b855f03ee451c6ea81ef137d2a5e3618618945f15c497744138aba14241938485078215dc21d8413080d1e463c883c5146617a2397d317242d1c8651a87210db2456443283550ada2a5c51191e5148e2914397855f078a430c09d86f0944728b45118a2f0abe441254bca91152e157c8ab42bf90760edc2f482bf27a62dba15fd469057d46161e285e8a2fb24fc3958ac10abe2afa8adc355278e0e82650c2110c492c6658c8ca0946b456c51a5147a28e2c928bdc35528c937a61ab8de88caf157c28183bf0cad02a607980a898e318cc63846578d2e195c43286c50cd64b3232bc8130cad45a62c5940892631a5449886229c1f15f47078e00a1631a3c85885f883d7069c0f54a038d1e280a50cc509143117b625185ed1b8128662878a189b830f5c1e78dc0a16b15c400f8145099d336665287488cab0d9c35d81e2873b)))) (q (q (ReplayFast.packedGroup 6 0x3824231859101da4f2443040cd82163e8c06980d501ae3cf474b84630756042c7d184290b2203b444140a99f4e3e7c07e8e970206042406680a91f4103360818e0902123e54105810b1f46118c2c880ed002e122c404874b10c209d42c7401782123e540818e09012601ac0858fa308c6164407680d701a6033c6ae84250866187c30d8f9d1f260ec4a1a82a5002e1e8c89c87a722821d54a15889b007e072c791816500be3d4c092876e802f09d4152806b04c64d1c0fe80171ec6396c0668d8d0396073c7a981251e45082e7d48911012601ac0858fa308c6164407680d701a6357416682ab1ca6202c404880722821d2c41a800f194a040c01f81cf1f363d4c70480a91e4600ec44d8fa1024a029c0b284250866058c7ce833121ba082c72d403f9c12412401f8f628153382401d8f9502163e8c231859101aa10a40548dc304e209d4824937d1f2524460848f94905b03f474b45918216040c7de458f8c3e3e4a2c6c65b1f51105638786b11ec2498438443679e42323c1f78c8f06ce006c54e8f2086cf185430b882d082a0d9c87b89110eb616322a7d04511b10d9e1b38591082a154ca848bbf240240ba1b3c82d139a323c2c883550aa61c7c72490550a9e2a545b9836720e2440c4ae436786ce163a5b9c59103c6163254ac71f20aa323c6548b8d0b2127362a99508927b24f446c45918aa60d5471e8f308b1f1c7c2c787090b223d3a488cc1f0ab630c2416ca6b0ab6299a3f7c0bb19de068c20d89291c8e189c34786910d061a241348f3b1e063e1c150458da202307220acf210fde3cc47a38f1b1e5202ec77183570aa64f642c6882d042e1cc402784150dc22a52416c6e1122220b4a01458d8dc216345b9893f16f916361ab8ee327b202ec2a989cd042e1cc40278415916210542c68f3e939b1b8448889cc905b1b2c825882c9e8f1fbc7a38f30952b2dcc49f8a949e8f3c6c79486e121723d1649f8a6a905b1b8441685e89e533ca47718c2e9e53156c7944f319842156c6194f2f86da03aa258c6d51fb5068e0d184b11e753ca67718c1c9e433c848788c109e43156c85d47ef8d3e154c38b8f210ec251943f74f2186ae3c6e571855b15cd0dae1b590fc9e1f03848984f038ae64a9c78d85488ceb0d5c8ce44c79032131a229c4a30cea114a6edc1351bb64caa776c9c5032e263a772c5ef07b13b1e081906c9cd33c0c8318e69064613da734d0630d6213bc27b84af23cd38ae30b812e9727185c1ec4b2d8a8a3ab2565d42f014d132e26583de955f1a9c7344a3994722abc5c9916715952abe5578b931659380e1aa86a10e2a4142462c719118937e637190271ea137ae2b8818c9bcb0bbc1ad93f09733128c28b86b309b251825c8c23723de0b3c8a14b7f8ab604d42808b5b09871ef440982fd0cfa130a001c3fb00052c2e7948e03080a0fe47004af79bf228ae7ba83fd1ef1288630b801a941b1a3434987a1063e13e2496c71f22f522ae08888aa8007000c0414801941a28823b7cf6502c504ae34a820b0256396a39ac06b0132119c89a46d38d822e622cac59526262d7410c8af68baf024404780d3003e058a0f0c6b10e1e13a40f08f0289532c5c7ee8b7e883f15c498f946109ba12a47634419972228aa18ecb0b0d7e175494b863f14a215c435185dd0832107c01a8023076250a440087350c1e42bc49682ed09f642a419d831d011e04c433086cb0f4221943de82fd16c23fa43b7441f88321afc2ea929714a2214c2b886a30946175c34a8ac705ea051426f8be31cb637ac13483570da60a8450c841f05ce37926f5c6bf205110662ea929714a2106425186a31e162b1a585c63f10a63d1c2ea8eda94ab38ac71885311bd5081e1039095247208ac11e801a8e1b2c2c52a41e183c21c32299c86510c6208481f85329b1b03c46c643eb87e60faa768c769221211b49ba83868887110c3784eb983ae0764781429f84d20a7a75ad4bd14e539c616791449cc352bc8d04e4f803e439a708d429084504168f681050121375606a92628f271e4c79089549b6311c42378ffc9b271ba437381c303a63d12030c14500c117467cf846d1f4d0eee25683bb09f211e42cb40db82be174406d82488ba31b042e84d6b8d3e1c3c82c42c589560b1269ad37d1a690b1635085cf058934466c98cae994317ac8584c7d8d3a293263cc69918f920b61de8cee804f20b495383bd081a009a1bac21f06e931a636c8aee9723087410d8abc971f08745c74a9596fa2a542ab8a9e96fb1554a2a4a5386ae4d724d8cf970cf22bc232ac3530ca92696688915f04362b0a2f3c6990786179a4d1c9a5134608744d845d185ea174229ac16103b214d49884a198ae2051473185f892df141449347038d32157c738467582be32ba322c62f0ce902ce1ab80b30c89178638185e08ceb087c74542c588360b122f3c96f0ce619d486585e68e0719d4381884087a7177463c83c514a501861e98060934b087c4d249cd8d8637224dec62f213d25765c8855b170916562ee85949163199c22b47e18fc23baa381c81912311b4e05a90b48d170f0c1e08c4c805f007401783df0e050e6e3888641275622fc38381e50925065e0cb86c30bba0e6c05d83570ae6196c33286610c32391c959873121521914468822f099e0504369439b832e17741cd80bb06ae1cc46b591828737) (ReplayFast.packedGroup 6 0x3e8c015cd5d244500967cf846100d6009423f8165002e35740da81ab037a3b647a98113005638247de80f702ce05b401e8f231f4a075401f81fb01da03647ce83a509d23e9c90f8f9b07d202543f491330efe44d42c0819d05463ea42988f3d08f63e82076c1cb09d23e9a06cce0901ee02546ae8ce1072e3e6c7ca8db705523e4ca1d90490bde22ca01fc025036a3b640158e0902da3e940dd81bd1aba4862015d117004b00fc7ce80250412382486a8f2302ce3b6426a816b0056074c7a9811703ae3e6c0ec8fa70242036407681c51d2e03cc049847f1abe3e7c7de810f1f420ec477088ad0bd64e3443c8f930c3e3ea43d28edb056e1bd464d911b191a321c2fd85f5060e14b42978858841300fc7ce8165002e032a087c429201900ae012803f1f3a059400b802b21aa032c704402b807e3e7409080251e4605946ae943d1c12059c76c802b254613c2015c121073e00947918d5d02ca00fc7ce943d1c12059c53f8ed8804b3a5c0ea81650412482c76c80430242058c01580ed003e03cc23f80171f3e01ac0128fa11182442c7de402583aa05949058ed9008654ac7a98163021e00c400b82651f3607246db8f9305720092132c1d502c600ac15e838f132a148472086b90e260dea104ce97007e3e7409082091db2010c079809308fe059400b8d5d01963824032816d1f4a13942748f9f1f7a3e9c2e888c11f4202841d88265122a3e6c78781d1055e017c41a90d126bd099674b8ed900861b040ea8165002e357415c8f43273211ec132838f0a42470ca5542659f3607440124209824200fc7ce8e9702ca005c6ae80cb041608240508fa11c1203cc23f93650e9a44cc7cf8fbd1b55082e704803b08fe0ec47d08f9f1f7a2302104c05d122a3c3a095c3091f4223047cf4127814201746ae8740824b4ed46674121802e059401f8f9d019611fc7de8e97002e059401f8f9d0196382401d8f9502423d8c824916322e63dca090c03f1f3a04847d083b100be17bc11583dd1bae4faa090ce97002e059401f8f9d0196382401d842908be03f607993c9014d00fe0b28017007e10040488e08807f3a5c21983bd08fe00fc07e80ed086603cc9e4899681fb028422a8934807f03347048f951d2e00fc219874d0ffa202c43088df04ea3ea47c9861f074e3e8201fd133007d03360b280cc81db11942318fa910ae3e9a071c43307cd033e8f68e96819b005c0484025812609bc30f82711f52029415b9118802f009400b405ba3261cf4022d109007f1f9c7cf4025804a3e740858fa31f3e035c06980d51e7a3a5c2198044804b042c7d1802508c23e7a012c02502163e8c069803f00b63e942748f9f1e4603340818e09172e41f42d692091ea64d440f681f30b160c62066c165287a05940128e0902ce3b640908e6c80b700fc01284fb0206382402d90d502da0cac87c8ed880b700fc70480250b22035c06980d51e7a3a5c44d873d0ed2016c79192091ea64d440f9858b1dfd016e012832b024e07b4938403f804a1a4434686930b22042c7d180d701aa033c6ae8f9b01fa3a5c0818f411c123e54154805b1f4a03340e48f531f3e038c44d873d221239dc6d583a31f422cb40958425007d038e0b681a91db10336704803b012600942c880ed1bba4124104934a80b73e6c06780d701aa3d047ca82a901fa3a5c0818e090076019404980250b2203b42748f9f1e460734008875d1bba059c3f890491db236ac10481211cb63e82012c82d004a3e940858fa300b63e7406680e31f3d033602d8f9d019a033c06b801701aa3d047ca81031c1200947d2859102163e8c44d842d0e7a1d1c13a87df101e3e4c8e98fa90c3e231c7d0405b819a033c06b801701aa3d047ca81031c12164402d820b0859016e06680cf01ae005c06a8f41020638240128fa502163e8c6ae90d502da3b6408e84ed09d647cc02d803f1f3d033606780d7002e03547a08f950206382404980650aea16440858fa301da356c2128429086a10dc2198fa11f3a0ec48118b2d1ea604947d484650556033444d873d0ff220d431d863903921bea066c1031c1200947d280cf1aba059486a816d1db20174066811d0dbd0496212801702163e8c2148fa108663e741d880cf01ae03547a08f950206187c7c982a504ea09943cf848b210d033606980cf00ba04743b74025820603f474b810b1f463e7c00b859101ae034c06a80cf1aba16b47a080cd007e01147ce80250bde3e8409785970a56361a022c10b1f4603b41f5880b22661f9a01fcf951ec600fc8b98044804b0ec42d6805f0bde40dc29e812f09960f741ca84e929760092066c0cf01ae005c06a8f9f01fa3d0474b810b1f46109421484331f423e741d880cd228236ec01f40cd884a005c07e8e9702163e8c2148fa108663e741d88b2d1ea6150406780d701aa3e7c7a08f9508c201ac6ae84e709d21a54791861b038e36bc7d440a98bde412200bc0a91f3e034c06a80d702163e8c7d38f3d1d2e040c704803b02123e542c880cd1f4204942128433002e3e747d483b105560cc4783848b9b764122198cfa308663e747ca820b84e209ec13a8f631f26017c4474125819a3e8406980d501ae042c7d18f3d1d2e024c0818e0900ca04247ca84630b22049413a8f930c3e3ea4155848d110a15ec916880c824b034c06a80d702163e8c79e8e970206)) (q (ReplayFast.packedGroup 6 0x100c25e8fc4802b382400a8f63004a005c33284970cb63e548248fa901ea0aac8de87450f721e3416b8e9704e24e7200ac009002e017c2f78495092e00541ec8c9d142e3c1429f84da802b112c24e856907b1000e7d180f300123b640218025021e3e940018f9d07fe12f44cb80e30e9a00543b14003821e3e947d180f300123b6402180a3004a3e7c1fc846101fa10942148fa101420ec4055853b165a15048118f5309b614ac08b8e0900ba000a08bc3b100a60f6a055cfa31f3e11847d283f9004a005c7d3859b24ee124470488071da202ac791410f9f46002476c8043021e3e7c08b91e91f39045e230843307e603f2087cfa300123b6402180251c1226447ce8fbd007e10a40068fa0810738247b180251f2a4124a3c40118022002408b4011802e11249ce8357264a2f8c28b84d1204900360068fa308e6110429f400d801a3824008851928790036079810f1f3e11840048ed900860ec40128b9701061d94889873d0e7e1d1c884874b101e0fa400a811f1e4613a47d3800d1ea6072c2669433014e21c4259852b084a09c496783d91aee4522006c3b11f3e043c079802500123b6402180830e8e203c230873d22120fa400a811f1e46076c2748fa709ca01ac04980a1002e05f4a95812108f603ac00682a3001e3e6a090cf9f08c200940048ed9008603cc041873d00d6024c7d481211f360adc0074121804a002476c804301e6020c3a3880f2282357448a92491f2a17ac7298daf025e15ec4fe411f804a2e5c83e846124120e1c7a98fa7234a2cb208bcdbf264900469928e9701e6043c7cf8461002e014c88591e902f23e7c0508025002e3c8c27b839308f203441518011039a0a5c7cd410f88fe3e7c1fc8fbd23d23e92065c1ab1d2d01760048ed902261cf439f877d0e96067400b81cb03923e9c7cd84791e92265402e40ab82f2032a054c3b100a6248a02dc52b20b901566e69377246100266ae800900b63a5c00b80550152016c74b8009037e35740aa40a9867602f202ecf930f6a3e5202dc08b1c1200ec02d8f9d00ba002401281f103523d4c0548f23023a43e416980ab1f46082c7de803f084a10a49a08fa10142408c2298146815700942dd905d1f4a3e8406c8f9e815300940e380a90b5e3e9c904876b0efe4104295853120ba3e82054c117038e00948e08fa31c1200ec07780250e921cf49b280a711363e84212840507624d047d240899f520aac7ca405b8012005c02d8fa50152009470489910b763e8a02dc01700b63c8c04484fb008e00240128403007e26440a984251f463e8423985af21f21b0486e84ee81130224704405b801202ac3f6805b1f3d02ae012820880b7371c6e68fa30b5e3e9a01fc89b01de49e2015d1090ed20fa400a81508013009400b80091f3a00ac0548e09007e016c7d1403f815600ac0c480091f3a005c0548e091aba3e7c087873d221249446d5845d0ba23e8424e81d9007e51d4221410f804a0482055c02b002e02a400489448153062c8d14041802e10942158c8b1baa3eb47d0402b80563e949dd80091f3a01047048403015225844b884ff12d102a67d2802b277600247ce80411c12100c054812f255604c40878c47023e02ac6e482ef1fbe3b4a08fc02b27763e9408780091f3a01047048403015204bca7f801702ba4a640eb8bd315220dda087cfa500564eec0f794fe815300249dd80a90036132432082071ff502a60048f9d1f4a01047048403277609c41ab8e09004a409443881bd1d2d0026004811f0056419c28f94b8811b186433280a880133e7c0128fa5011a38241fe810f024e3e8c23080f700121fc40fd4009884a3e7c01580251b560fa47d08009264a020c93c8e96824f009422684411d2e03647d0410f9f3e00ac01288ad07623e8406c810e811b017400b808c823f3e7c0158025023a047c8458f231ea6482483e81271f4a09d43a1802507fa2e5c44d8fa3089a3a5a093c02b1c9e419c6ae86b30bd6048a020c017235100ae7cf80411f4a00ac7d184b3004a0fe42518265023a05d42cd8fa7011606d40b990f909da382474b88a902fe00ec06c81451f3a04ac7d080e1024d09960158fa31e46099413ac08b1c1109960128b97041341f490481a91ea505d60208fa500563e8c1fc84b3004a27dc2888175103a2e5c704417f8fce011c21987e0808300ac7d180410a2e14640bf40418a3200ac7d184d51f3a08242598025002e468c704804123261cfc3f18eeb1f3d08261f98f9e82ff13547ce84fb02620094217843308623a5c8f68e090802272466e89fa8057009400b802b0412099424e94cf1f4e539447e817f128a146444089f484cb00ac00b84730939082601580171f3e13547d284d700ba00946ae8c8b1baa3eb47d09223264e3a5c06c808d1c1103b613d8a1c805700ac07641fb8e8e048644d810f836a3a5a076c1b71ba103661fe80cd8756119c4b5889a805715bc015403f8e3e2412015c6e90055009600b8165004a3e8c0668e09007e3e9486a816d03aa3b6487c86c101b207eca3a90bf29fe128c70b8e93234103660128fa3007e03347048fa502da3b640db8d5d0b7d00fe01f8e97019a382401d80ef00ca024c0128fa302ca196c3328fa91f2a0aac06c80a50e921d3c3dc82d906fa44f448281c51a2a3e9a06cc27104ea09ec7c982071ec500fe0dd81bd004a) (q (ReplayFast.packedGroup 6 0x42fc1a0895909f627846ed93ef1835047e608862d07821c5c5f9821d0bd2210c3ce87c50602047c1af89e0823f01fc09a825f18360b3c2b8811e824f0f04316821d258242da082cc11169630bc3168f44802b00546198ba3046e0d245538003043a438c617401598662e8c00a8fbb15cd00566198ba3046e1aa49d892a106b2250400a810482432d2c60186990bba2e8c3548197182239bc363862d0cae0f040988867183601b4121891f18622acc3c786bd0baa32e47c28a1705ed043e5358b4b032e30cc30a810f1861047e3b08ae6822f08745354113842e3d2c5a5410f97461abc11b94a7043a0b5461981110f922114189910d06b24fec08741118f7a42da087cc03174608dc1ac8cbd1696529c10e810f010e0d144f0807f2912096a087cb4b15ce321485b41059866078c00d8c2e81fb0d4419c40fba60e08b2079c355083d038e76b86b481b333bc2528e7d03623cea068c69501c23762067cfe71fc60ff471240cd8c622172065c3511c5d030e77c8642817b185c65a801a8157428c71240a984a639aa044cad9147a289410f8a5c810736cc5588b2f04322e52004c9a30011018e123918280bb393c0b1405b98f6066a02ac4a10a65013625281a3177a3c2c36f404b86da292c2494043846e000a020c1a308363714953840b016e1b7c106826d00c500fe2508ad0807b38cc12a8fd080572ecc7194025a29a041200bc22d042e2a9a00ac087069a07e41824011859e0d6c914400d8c2a1e4a004c9bf139e08644d74003802a000c004817922950026001801503aa3e7c0048ed9002e3574704803d001a0ff44a28fa502fa16ec89e865b28ea0df47d48011244a3a5c01284250896029c27481c319c21d247d3952b1f361f3c18187a8804b35740018e09001a25147cf83fd1f4a00540ea817d002e16eca3a92251d2e44f43328661113e3b94041401181ea0042006c0091db2000c0068fa11f3e00946ae80cd1b563a5c3f8874729ce03d402e40038056000c74b81bb037a06ac00a8f9f1f7a038c399906a8057000c74b8fa3002a00fc07b802a807f00347d08f9f1b561fc43a380031d2e00540048ed9004a539c015d1531c110056015800d1f423e7c1d58467008200347d08f9f1e4600ac1d58467002a002476c811100d6026401280171aba2a0490491b906063d4c7cd91291ec6012420887fd0e5207f41008f93268a42541c7838907224d5c15040159e463e7c0068fa100123b640128e09007a00540218daa802b00fc0048ed91c1200ac7918111001a3e847cf83ab08ce00947de80151f4e0e1c020c40f0ed5005601280171aba0114226844b2446005474b80ef130e06b47a9403f80123b647048f23001a3e847cf8467004a012c7ce402b80123b64791800d1f423e7c2338025007e3e8c0208f9d08563a5c0158e0900972514025925100871fb43f8907d0e8e39cc240402b80123b64088800d1f42119c012804d035641a47a98fa5038e0fd4918802b0ebd0106791803f1f4610947cf801700823a5c0218e0923d213dc022c5af299d010e0068fa1004a010c06c8fa4808703bc0048ed9022200347d084670132009400b85bb299e3e9c0e7801521f50106791803f1f463574913403f884a002476c8111001a3e847cf83ab00d6026401280170852109c74b8f9d273a06ac7a981c7007e03dc07c8e091f2a47a414582951f4a3e4c7b19081040248ea01fc1c700123b640888f9f001a3e8401f876b0eda1dfc39a819d054614c47d381d91e7a11f47d482ab05623e541458f92807f071c0048ed9004a120200ac6650cb60222008c6651f29003600a80111d2e003423984450a7d00367d1800d1f3a005401280410e7a464c7048191007d010600680451f3900fe0678011802a00fc0088002807f38240048ed9001a3e740258015004a000c2dd8945008200fa008c1912295003600a8011001a3a5a00ac05b1f4e3e947cf80091db2010c7a98113002a3a5c012805500223e7202ed28f1f29016e00480151d2e016c2248f9d1db2010c7a98113084a00947d292310ece1f946648f9e80b711e40048ed900863d4c08980151d2e3e94012801700b63e7402e80bd01f6008c7049231049e108c3af80c30a56490a02ec0091db2016c7ce804b00863d4c0898095002a3a5c00b827100ba013402b8e091ec6019406882a304d23e4c10082630f461ca41d28f9e80bb016c7ce80091db2010c7a98113002a3a5c7d2802524621d7c0de83571ea6028400480171aba1bc406882691f2649747cd8f1f0dfa0e443128f990e4e0dca02dc01500223a5a021c0cb002b3e9405080091db200940218e0901de3e7c1fe889b002a3d4c127805d0006016c7ce4015808638240128fa51f3e0ff444d8743103a1cfc3f1873d2212103400a8fa700123b642a2800320ba3e7425e83a5288a22bc28983cb08de2aba021c00900863e74054800280873e7c7d280e31e46002476c80251ab6357c25e83a507ea02ac0bf804300065114237858c81c73e940048ed9004a005c0bc910b00a63e7426e9322808712f402187e90fda1f8c40e83c70a22157421c85a0815705a483f8dcc802b38240778fa51f42002476c8e09007a009400a87831f4500567d28e09002e11cc00a849d00123b6401e8025084a11142208e971f3a100c01f40159c1200542cc8fa500123b6401e80251f3a) (ReplayFast.packedGroup 6 0xafe15f94831c450afe73c8e7a81db095c07642b999e638b215bc4a309b10ac64aa911508290a9636a85872386196c31e42a38cba255415e8414852f1c3c06a88cf05be193433485a9299d0996a1e940b09b9093e36a904883fb0f0c6ed41db8dc6448c0d1c7c52489004e03a86b3049e27940fe89db0026068c03a871704ca27a435581db002a1b6434f8573052e277c2bb86f7110e0a8c4f1905712e626ca151c61700e90a5e0fe89db0ae627940d1826513d21b6403a8761138e26cc14a82c513c50a562e2864483470a540ed80750a2e0d9a009c1fd13b6076c00a88a50c660a5c1b3855513be068c494841b00261b7a14bc1fd052e20bc41d807513ca185c4f181fd13b61c5c34f89a711b241644d9429793b618cc14b829509f6076c2cf8014852f076c00a826513d215d42bb8e6713bd07f64f2829509f6076c00a80750aba2764242861713c6201435a840d108207f414a80750a2e27740ed801504ca27a44ec8d67253e277a14ac0750c2a279430b89e30b8a271c4d3821d0e2e076c00a826513d21b6411889db0ae60a5437083670aaa4cec4ef8843263e1f14485429584ca27a436c80750d3e0cb482b89b283b7076c0c689d9052a0ef41e18a8913b906360c68074852b271c90b88430fba0a5403a81a113ae45bc4d34295938e276403a87190d3e276c05e89e307820a542a9855f0ab227744ef9057265e26cc0989458852b276c4ec80bd13c60f044e3826513d21b6403a89bd031909961328cb50029099603a86b1049e279445f861706b2278c4d38295034235ac4eb826513650a5603a86411ec215d430b89d90e1e276c4908deb13be209c4ee424f8c2a01d20fec8330aea0c9a03ac07513c6005c00d41db817a278a03ac9e7002e27a44e391e51366456443288130f7a20ec03a81db0dc207f44ee824707862762123cdd3026238fc10b928c83fb279c03a801713d2271c8f289b306ae45644368833114a053c02689d9002a277c284932083b7279c12789c680eb279c4e389db0c5a093a00bc9e7138e005c4f1824700e903364408a4b1e5d01d69008ac513663a8c4ed401793ce271c00b8075045a085c433909b257901d643386cb09f601d491f89dc802f279c4e380cd002e02f44e882ef0d521ae40ed89dd18e21b147408865042e3b8c40982c509924d6c4ef41db9d8a07f200bc0cd13a2271c00b89e6819b279c4e380cd13be160c00a81db13b608b42ae8217052a26cc318889910e604c427d931f18e10a5635083570e2251920edc0cd07de277a066c7db0d7222941b680cd03b6044c4eb40cd93ce18444f286a70d8e219440980bd002a155438886db0d2e276c06689b3017a42a44ee8c710b460efc4ec428b8b8a42dc10e93d484eb0b3c10d893c84db2204358870f0c8208f4383904f1e7e19a422790a105860c32132c54f253506364ec8f770ada1c642ee89a70456268c28d85231616199424b89b7031a0f641e08dff12f63e2a131c21d0602080c26387c284b70d549944259848e271a127c93f134d091e10e89a6846318b42ae8450841b20ec10e8ce28417142c2828c1a8413140c3c241fd87a216e427041fb8c5e45d47a641f99a7e3b4a008c6ad0021076e9d98c24830306042eb41d78766132a0e5c1d70a690676344819c8337039c0cd4045821601120e4c5572511046695a8118800b194400241c78a0619ba0e0c50b057d06fe2e785d8833b1a0c501419b81d211da0c5c05f046104e62808139078a51020c4c1f3012105fe34b8df882f30a2430c417599ce2f820b4c4d107b1054e043857319c105461a086548257204c410803e823f1a8438885cf0c8224c208bc36f1e7d044e45f8fb50735043e2e794fd0772108c07480d701ce34d2082d1bb10d10056535811f022630c400a811f1866043ca6e811318621a9c36288651026045c60d810512822d2c00d8a4b11020db4075812b19a23b248b489e08257043c60d8c0312820ef41df8c110926430208bcb4b042e045c0828ee3045a185c61941179eda2b9a087c1051282047c619810f042e328407d410f821e11ac08f801b0209043e5a5811f1866300c5358117021e044c618810515ce04ac167877117e504ae35386c510ca1ef4573921b05da21ac3cd825904be08d403f89e102560c2c5f9412b93c21a9c36288650f7a486c17683d4823315bc08c41138c220412087c11f1866045c0828ba30d521b1443287bd021e30c42e6811301f5043e08f810e802b00545a541218daa386a08bc1171866047e30b8104822f300c28790af13c1043e5a5801514d50416617810f1866048408f89e1020a2244a6e4105985e2d2c082810f1866047c4f08117026207bc5f992010d962b9c432886f10761f747fa8385042e0b3476693eb0cf609a42f283bd1369045e08b918a823f04146178b4b021e30cc9008ae7023e3a8c61a411f94d604146018c2f1696043c619850f0d962194409811f0ade20ec10e8ebd1d9a04c433d85e5077a0702087c1050342043a08fcc1b06ce0f0c4b7410f8c2a300c6178b4b020a043c5f98a6b023e30d426989e100fe051c6b58ae6823f30c408f856f27be04aa0a3c21d059e0edc3cc412b8b8a4084101411f8db21a7c60d8367078626f4573871720b104165358b4b020a2e8c6018c2f024e3042082c1051866300c6178c1107822d2c535821d023e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec1b693b30225032606f8b40816f15cc064845b016e067a0dfc1b10c5e373c36d8b4901be2d0406f801503621b2c2b3886f0fba21b4419854b0aea167423f8e45164906c600a850d138e13fc8578b4681bf0a4c0f140cf83d23e0a03cc6a30a5253fc6c0407780f201dc531407d80fa15c41ab80cf038602ec2518a190bf21a8c37881bf03a61ec432c8622819f128c06f92f906ae15c4857807d1432022c09f809d08d600e48128e8d21520d3c1ab93d90dbe2eec1b981b1019e3c920d8c3b10c46197c71740df88d600e406f8e8d06e5037e74684d509f60d5c2b890af0116027423580390d460d3c37890251776037c4e2898f1dda0c7454394770b8a219441d94051e26305a06fcfe11c4a10043308fe4813b42bc2b880390946145c35984d9283101f603e8663215101f603e81b106ae0a840a2813f013a057c01b8b430e2e15c48128c8080fb01f406f8033047e0f2206fc4a30bf215c4a0c83570426037c81283dc842701f417284a31e1602ec771821283a715c4a0c8357204901f62b89419094617e423583570d461bc400d81d3045e008c1d8865900f908be25185f901be0f720e9c46b0ae250644bf86a306ae1bc400d90af00720d3c25194610176364c0d981d3227a0de47769171177500b600e802c81fb0d5c44080fc836b0d3451d415fa3020a82081c035020500b601690f5013d040e2ed826b020503360658a20813f08bc9e240398d820d5c25186a300721a4417982f5019a04c40af809f051e028466580371512108420e8891287e15c490384fb036a085c04591a1053a13e40ec85b107750a761768149063e1e844ec816f0eea1dec3de886f05fe1b2c5b541b582be00e417a80cd05e60a3c6658891240e42a42b88a890d4606d41ab92ef06a106d61ab829d036a0a8214ec39f039613c2147c0390d22188c2b883570d46478204fc19f0c52027c01b83cd0911067e0508d2682bf0514066c0df0199047e75682671419040e3128ab50c5103f679f82a081bf00741ab80b5216a447c33a829f0b4d03364bf803905ea0bcc348835709461a8c06693c5116e332c314889104d215c433a80df01fa4bbc9d694b724c903f617a80c5296e410a066c03905ea0bcc34880cd06ae128c2b885f90386332c1478628819b00e417982f5013a00dc2b88acf045d00e62b880cd023e42bc08180fd1342176c25184df00be06fc25184df12fe0d5c05d92750072067c89e84f1053a115a066c11f0a2e42bc08189c30d820d5c25186a3278a057c066874082bf03f44d084a30bf20d5c9e28059053e493431083570cea037c85a411f81fa36fa081c3b51342270c2e7861881fb1b044d0813f0b9e0d5c25186a3024a4f140a28740819b057c17a80310d8203f49d340cba1ea033408590f5019a07cc350810f0bd6400c15f836d21ea17bc6e08617045a033444081031812521429480ca815302a4015410fa1ea0b6417b86bb057e047c5ee85cf19622c94143810e823f0afc35d823d12420cac08f42f7a1ea0b6444087110d7617c430b868f05ee42c49fb870505a619a217bc6bb110217c4348861706da184417b8a4b1f0654ca17bc249272a174a16cd0f50216033215fd0f506da292c2498ea3047a4a2c59242998dc61f141808a7104322bb213cc5c5065908460f18a12831334a437841398e5e3d32079d3172771011e07990ad068a011c4d390bf027206845cc8189026a185c0fb829914c60a6c547820b1fb1062685f90ad068a2e6454d4139808e04e40d08617215a0d144d38a630a16166438d90bf1bd60f6414d8a8b090a448432d8dd50c2a40ac1268a991f6217f480f4139808e03cc0d081390ab642b41a289a7026a12cc531850b217e295c177861705363f6209cc55b215a0d144d384b314c6142c2128485077e249c40b87f5080e2e4c8568a63077e10941a289a70a16166485f94870cb6375430a902b049a29bc2fe8fb081e71c6c8568345008e269c34f8355034229140fb80150c2a185c5278deb149a298c52383d90b8a04e4a438a490ace488a078c3df00b20a82052c5051bb5018e0348fce808f185402390ad068a1c6c85f8617014a06846f583d904f206240fb82110102018c3328c8b0ace03cc07884f684230d9c5b489d9180a320c108821d07a64f3a108c20b1922140464141a9895654720b1c2ef0d5e1f1c7db8317093e03460a484f4808f011c0d0869f06aa4bbc38d86171bd60f6485690bf0aa6159c108827901a203cc1c582e505d2199481a808116523014581845081e742fc85682790ada159c359834503d2058c25780f109dd034685f90ad04f215b42b384f701a207a4078c38d03e6011481a91510e6d03461cc90ac814b1acc8568345217e40b2031c355215a0d1434f95090a461d8403183d91e4a03ca031d2230101011e0d090ad068a07dc30b85f301a21c6c6f589cb0422011c1aa90ad073206e40d481b500c63992023d0ad068a271c2f980d10c2e1c6c6f581f7139608441ec90bf0d3e0e640f48e6511a208ac0b182711e120afc73d8de726ae06bc7098e431b7a37c411b804701e22b340524211a15a0d140c44051854201443e840d18d6642b485f869f0f26092c1268021005a00c401a821101ca03a40fb91e71caa034216ac69f21050b4e4ca8d9c819f2eec77680ce858b1a6463e42bd8c9603ac38482bd0cd1) (ReplayFast.packedGroup 6 0x1a7c30a9063034e199432d8f610b56330c23a849d0a3e09041ab84e909c604041ec800d054206741718c81023e188a0d3cc010bba518c1ec90630a3e0d5c04a41218daa011a006cc2d0d62064c1b384fb0e1e00345bd8c1b17a2316c5ad87bd216e2a4a006cc0106ce30b4358819309f60034486801502423dac3178ac306ae09b4994400d980200341e18367185a1ac40c984fb124e07f440d821d0f8a3bec52d400d985a1ac40c989d30c2a1b540068a110086269a0c9c04710ed056e28d85871cd1056628293cc82430f0c33986dd0bc104664d281fc820b14140fe40fb919a0c12074c2370222087423440d98242388a04ec1350985026674e82c904ee3dc204bc47521a5025601287a0804f04ac013882f25c9024e04e809510ca1b1c35389470c22025c04e809510ca0464363866d22b2024c04c899f02b6239204cc09d012a219436386a7128e51cc06c812e812f027404a886522b202644a7809d012a219404b86c70d4e251c07486cb007251cc4af84ff12cd03a604e809510ca1b1c35389470c9e470c06cc09d012a219436585090a061b1c3538947116a42bc60d4099813a025443286c70d4e251c8ac88f928e623cc81e88ec812f0254432809d1d9e247204ac8ff020a1eac04e8093012e0254474884f1286173c0d380fa812b05640828095042e02644a183d109910266082815903260256212809d096620843de883b012a026418082fb026219ec33e867101d2250c2f2904d077a1b8406c85391275056608287bd1266056447481c31e9600e448e41c3813a085c11689430327087446541598f5602740498097109e07644a182170b9e03ea082c1590326070c1048933020a085c47f841b0f7a20ec17d89430cf60a4424442099266041420d87310cca4a9a0e1c1931dc624ca0c9c213032623a410b87ab0232024c04b827d059e069c46141939442027411681930209056640187ab013a1a5c04c8093012e10940e189370abe0564104822d11ea18c4140843d109a0b3423f86d9164a267a104c7ab042e07644744159884a082410b815884130274116894282b31ef40ac88ff1e9624720acc8ff013a24dc3de8c4905f60bb44a1809d0d86089c1128075020a0564582801a83b3024c04b92dc8387200c0ec8936823324ac08c809d0386078c8ac8293129d070e4a18119013a18447af8946823324ac43281190386082411f821392861eac049809711d2213c31788f7050508264a18937013a078c149871f100645ec342868303b2253c5c6893283b30264049862d2631070e43293dd020b208404a8099020904664328119013a1b0c149801a834f23a441087bd0f56025404c8093012e085c14182fb0dc218c433e89330a7253f420d893a823304643508821012a02644a7871f017a005429b917b127504663de811911d223fc48e91ef1195046638a8821012a02644d48de9020b24dc965893a81d324cc08c893681cf1a64876409d9296070c104892b013a23a4049809711fe232c1678219225e45ba04ec213013a129c1ab81af265102760828a53013a03a4073927d08f60ddc0ec8417034d027604e8213020a21fc52983572672069a04ec6b3020a294c30f8f610d3e027497981d926a216d415941d9820a3d84109809501263a3c7488e870dea253a04ec61f013a06561ab9338813b0414529869f296a50d470881a7020a3d8410980950126184c74480950126027479994b71d0e43a40ca410583b2294c35982130d3e02540498097053a08bc23c8ead0b2e00cca148105018a3a0c742861f06362552117c6b30d3e026404980971d3e129c82193510a8600c434a822f0b2e11ac387828f0b9e1874158899312ae244c4c2835f16fe22e2117c093013203a423e85d5045e251a14ecd6b0b2e11e423a93e2845f3adc1248e9a8427294c109870f017608bc854828f86ce24dc49d809501321b6c96588250d3221ec499422f8c2e250a109c94f06ae4d7448b871721520d9c05d8015042608bc4ba897d0d3621d43168617131908be49989371ace24ba109c93b103e025404c8537129d069e0d3869f0d66520427c8e1101ce16d2104cf770386082448188e7012602f44898615128e17140ad88c2841351bc0f888a3042623a405e8208842724dc2b687808413024c04b81350f5a250a0e9c51b008d070e0fb81c3002a252c4ac893b03a6011c28b893683a7074c10481a11211082602384fb0132025474c83bf120d074e04c80952596208c40a8d311145070e70a894a837f25644e341b18a2e011a036c0df00fa06c431680c901be06fc58083c100da0c7459341bf8362177439d855d154106c6064819715c201f406fc19703c606fc06f81c313e206c20e1c19701be306ca0d83670bba18b4104873a81bf070c05681c309fe06fc0cb8b9d1e02037c60b41c3832e070c6398bc70a1240ec4328bc716de044454541c38386177439d41c386ce2a820dfc367032e078c3618c47037e070c6268baf188a18b436b86a9090a01b43628c5f10ca200c695843a8387065c0f180ad17d906fe0f186c3188e0d9c0cb8c5118ba306c3168784836332dc0cb889d1791037e0f1819713e10326064920116a61a9431786d91ea2479406f80150aba15544808b45009a2d2206fc367019218bc900872b16a50326900801503621b2c43787dd037e15740648b45032e)) (q (ReplayFast.packedGroup 6 0x15d404f88bf06b2001443787dd10da20cc1b3801d01f6306c5f7837f059a2c9423f80230b3903ee65a8c4b01f61ae438886410e0e15d4002886d106632d41b3810308fe045e2ce8014820719049d98881019903ee04f8cb506ce040c49080fa8207007465a809f0d721c44320870727660db4002886f0fba21b44198865104220ec1b3810317de044c63b41038c82355c206809f0aea0724490801d0aea005460084ff0b3a11fc5928e4514ee2bd4a358c648053140c01440fb800a219434b884d01f6359445d8fbe81f71a5c426817f1ac9035e2b69056813f023404940998afe1b74145402d9d3a02641398ea0803b00b4112801c805b0074701801d045a4f0c81c401d8e2a0dac00e81f3052603ea011c509025d00761aa8efd0e2a027c06b8369003a1a043448e490e024164311802d04ce3eb42398949004602bc3e88778803b035c04f82930336040c0f7801c82070d542b981f3022d0076149809f01ae066c1aa8efd0d86040c00e81b481bb4244365409f83ee0a4c38a809f03de084435c870b0aea01f41b38e190029035e14986c303de0d340f983550e2a0e8416e817502524f142b980d701d5027e149937903e607bc1b48355013e3d244188f3d214201f49f2409f83e6037404f421180fa084206bc0d720ae192c34086830e0e11e4888409f8c96378a00ec01d013d06f636191c3194505d69da8e5681e340dc078412d8e2a1c240968830822f1c548428e490c9620c4384410fa95e473a046cee3011a17bc11280bd1442330411e828704d22c94645810f06e103f62218668811b3b8c04640cd8e2250c408b8668811b023405e80cc811b185c1128349017a184407e84c9011a4abc4b28e5c81fb4e8416d824d11aa4184a94408d899208b430b8611017a06f40018175011a238c1ab801b05421c4432e904f01f902360018c3d046e02345e18bcf090a0ae20dec61706ae06f48124225944245e481c421388d6024a103c35b23e9051e07c8463028d06a610f80e881970d5c012409381262eb41dc86410e22032c1e88eae819733042e782070be1024e049864119821c4405e823d0196413c9a14093975a330487a80bd012613240d48e571649024e87a8092835311046ea92cf04dd053e00288650d2e21343958c4e8053142460d401786ca1f4c0a340058426005c36386cb22b20014014897f036e053a014c6a703e2335a002c213002e1c7436584fb22b229442ea863f12a20894283815d044e53540d484970f2e001486380291e81089e25694d4844b1a8c251897f10fa2b1c4488308842732d400bc01722ee084c01c86cb22b208942848c0501922c1a112cce501922caa109c6cb22b2325200bc017002a032c365915909fe142472c40ad8412307200bc6cb0d86005428690af002d029656f80a515da084c05640a587862ae42ee9097066e029400940ad8a0623ac2598367002a16cc05686cb093e1284570886d15ca20cc6f0804084272ae456f83c311d612cc3678aef0c5645645708865092e07c44098013008243344b74209978a2d1a0bfc17f0cd619dc89d4093860a0ba406a86b90c8224841cd937d0c1a3b72031c09300c507ee04987b2801f024c00741f581261cb20ecc0930f29070e0498894834f024ca2941a5812650aa0cec0930e4506160498dac82f3024c3a9415b81261d720abc093106905360499134828f024c8aa4019812600620a1c07117fa1c845ff4121824217743618a630832087410d814716c620f40bc8b608243050c90081210d4615b47779304828704840a3831d0285048609081650bba04bc0a68b6d16c627fc41e8b61092e055c3648b65034a106c4f985bc82af17740978b6d22b2219441d89ff16c601c40988e3f157a18bc2f484bf1b9d05360a6915910ca3b9c09a8bfe829b05942ee812f190e141c09a918a828f00e455e4121824236a20a1d2010c5e3ee2090c71d0bba214c528863f190208ac146828904d20a1c334849b04ce3eb42b085850d0a07d2088c0390a5104060a1824881d318bc1d7404384be01fc1af89c6801b010c080800d0e1e1ac4a9a8ef905a5010e080800d1802177430a804316b22b0c11589a5029a292442182cf0f3a048412f404382ae1714080800d134a010c31780e927d20bbc5d8875b14b503a607484fb20c60d0c600800d134a010c2ee822b02020a945f88111059e28ac0a341119356142c54f40e9801a269402185dd0456040472f8bf1059e29a2021c00d008603a436a8111277a26ea088c6d5001a28c44d285dd0456300403f89891bf503a600680e9146226942ee822b1802418c1a189bb00fe07f47028265162503a660084fb20c60d0c4dd850b054a2c72021c00d146226942ee822b02ae171460086150f262b5c08880430d5e03a411b88450daa18141fe8f6882af18545c58101001a30042ee8c671642087c1158aa3028e0b3c090c0731ee21b5457b411f82ae25b2080c6b10c2a00344d285dd0456011c19987930242262449c8a43209228c45248aa303f6296a006cd6b001a047c1528100823f0b54006405192ca0142006c11f0bba22041ab93d926520a5ca42800c81a7522c0c2400d8de617741ab93d908d622040ad80d314960c14006415b8bba4f6479f8b2482170674085815a833b1ac415288c482b71274a678eb0823f22040ad91a082031bcc60086b10bba) (q (ReplayFast.packedGroup 6 0xee01f86a10d460f64007804502e900be01f803b00c600bc20083f71b2e03ec6bd402f807e018c35186a10dd600bc007804f0d3e05d46b68d8f0b56126407a865b0a5236542748165055611bc69b89871a86025c025825704aa353c6b082c101ad012e0278d6d0cb6365415584250096353c69281ab1a35012e32d8165001e012c68d80bb2505012e21286eb0d421b940518a1d08b209c41ca854502f6077201dc425001e013c350869f0d4600ec6cc8d6f009616ac22685291a3a059402d8a1d04e209ec3048d5080b7013c6b7825700be3542025c04b0d46365c83a805a809716b4007403b8d421a8c375802f007e003c1fd804b0b5a1a8c35086eb005e00fc1fd804b084a003c027869f0a5213a40b2803b1ae634f40388d9f07621d4481b8d2101da3552038c03f07f6013c6b986e50cd2059435086a30dd600bc206846708ae014430580711ac607140d34071801e11f432480b101d500ee24c800f0d3e1a8c35086eb005e00fc1fd804b0d061a0432d803b0476164c16381868077196c22680ef0882003c23a869f0d4614a40b284e9007e0fec3508e4f0aea00ec2cb8e4d018a03940e2807900e21a8c1b3804f0d421bb434f805f0542085404d8a39146643cc04140718756119c350869f00e21cd203cc04f1ae2368c69d8d45055611bc4c3403b889a03bc220869f0d4614a40b28425009e14ac03c8d711a3e00ec053874d228246f402f8d5280f31a8434f84670756236c03887fc80971094007804f0d021a146d28d75092e110422680f51b42348c01d804b09ea3d742958acb11b5012e32d800f08ea1a04096804b1b95003e3408685001e13ba031c39d08060ff46c7400f80c603ec0074063801e018c33f86a10d3e1a8c01f811d00f2125c2dd83d90236360208ec6eb0dda1b940b9817d02e2062208dc4031af1018e33f800f0d3e1a8c031806b1a1216ec2944071a2662aac1f8406b809e33ec376869f0d4604ec678811d27a24d8467682a119ee09ec4dc803e80c733f40c1817727d9003e0078cfd001e05bc67a81431a12340c0358d071a16118c0af869f0306018c68087e722660d341918325029a33fa031c143001e34240b78cf50306341c685846302be1a8434f86a30a520f647278599084a453c247885119fe201c67c81d100c5003e02786a10d021a7c351868500ca2aa433f8179023600fc1fd840102ea0f64727842509de01c46cd8d6f0a52453c23185991b12003c247414d809e07440c2814d0552356208dcd97007e369c2368d7f009e35cc55486a10d3e1a8c1fb8d911c9e21448a78d631b16095415381d11556046a0bcc03f0cfe1a0434284ef030601c2007c8070552003a0bacd8f1b220fec680416f829219fa0afc04f155203e467d414389f648da081c103028633dc12a8d468287095c73f4103809e33ec6a482531ab1035e02786a10dda081406b40fb8d3e1a8c2dd907281df013c07a80ef1a2d035e64b822a80bf017c02786a10dda1a8c1158c8125720f84226815e809f013c07d868702061a0406b410381f6013c343810301f60c940a18165009e1a7c0fb8078828703ec34f814302ba01d20a1c687009e03ec081c399071e4c3a07dc04f0732014401f86650cba1a0c3408d7f0c1e35ec45383fb19f9013e02781090d064e9417540d781ae0e3c19a40d7809e0b849c9405b80b600fa038cd7f00b70fec6bd40518d421a7c30c40278aee009a01fc03f00a10156317837480a30144603403f8c2a00fa028c05101f6302a028c17514c600fc38b81030d3e416402d81030be601540288b5480ab00fc30b8c0500b6040c02a85f300e201445528c4280a300fc30b80471e120d4c172889300a24e84127405b807e1c5c081869f14c6035c0ca803f0e2e040c34f9059007e185c602805500e2114431681030e2e256c63a812f028600e41af8c7313b2266404e81350eea1f64417816f0702016c76085a5039a0d742bc8178832b00fc30b8c050e2e040c038819516c242a43818b62832b065401f4175807e185c10b8c050b8a1c5c08180550d3e01c4745862d20b22ff20a1c03f0d3e01c459b84510c5a41645dc412f8d5608dc177835b0905045e1ad91f68207298c0818c05022e2af402a807104f1045e01f861700aa01c4602829515bd040e30b803e81f738ac01f405580aa2b7c01f85530ec1015601f8617180a298c2a9875b04b62faa01fc0df1776302406f80fb180a04bc08181170ae6050c0178055065e0d5c0ba94dd007e06f420d87ef0cbe4a9a01fc367181200144328821102600fc0da8e58837b0d9c002886510261ef441d8b6518fe32246498edf0976091a0dac36718120014436883310ca2084409803f02ff4c8460d41758ae60d5c05d90570242013c341873102be190c0ba898302824ae20bac35100f1015660480050e3e414c82a805502420b9432180ce80ab2c1c57e8b01171a015457f414380720cba090c2df1a81045e60480df020603ec0028865180a01c408b803915f631e458041179812037c081800510ce2194602869700e20d9c42e862d02862d82081cc050242158a07dc00510ca301406483b7024207c44e340df813e006a059d2a50165008e65a802301be0d9c00e86b90e22190445f870703ca15d404f830d26a60b0c592885308fe30fc363886d106606f408b40238d7232d438886410e0e) (ReplayFast.packedGroup 6 0x2ba202fc051215e1aa402f8f170d8a21b441980510ae2015435c80c50146018c35c84e901cf190424340c5801e09c44d640a389460fbc35c84f90aea0054837859e80c70adc984405f80aa2604028405598762e9402a805f1e2e3c0202fd0af00a101565d2835b003a01543618051007e07c41a7837315d2017c4e3850f1735017e1ad82ef1a96269c2878f0080ab01f4028c01d007e01445fa805503e200a202ac023131e4b6c02f40518046007401f833d00a22e5400e803f067a014459e801d007e0cf40288b5d007e0cf478040518046014402a89d520be37dc4f740558046017c43787dd00aa2fbc9298bd480ab008c02f88650f7a3bec5d240518046028a00ec03f00aa01440f793dd03c6007403180a397ce286c78a8cd480c7078c19e801d00be2194409835500c628244df81c7140a15cc034c00f25dd018e35281e3067a007402f886d1066018c0068ef503ee05fa031c00f1259017e97a889680a3078c028801d187501460fb81e30d86017c031834d1e2e01f497a8863207e1b0c01f83d90a523fc40288b1880c700fc0fb90af0052003c01f81f725ea218c81f88651026017c0f1871f00a245ec6598c1b0e4a003202fc1ef001e1b0c1a6815280ab078c5a64051801e0d5438f82e508265194006c051001a2fc2028c051007e01a402f80470a2e0d9c05180550c2e0314662806317120efc1778158818b017c023851700a2109430b83d9007e0f04062822b134a1b547be40c5807e01441e0805f008e145c212861707b2031424286b309f6015478486d52242021c0cd85b6818b01a400a40a381ce031405189a681cf017c02a895913a5031602f86170146014401f89c7024e283a051c95900bd01a60e9805e80c31e8401f405180c201440d0805e80a3327c02f861719562dc402384fb007e25645008051151901860d8805e80ab017c30b806100be01541a0803f0342028c5c48b7114921ad442087f700d22dec4bb81bf03820052051c00f00aa0d5461380a3145e3062051c05f00aa29a402384fb007e01444ac801280d301541da805e80c3017c30a8c2880ab00345ac803f00be29dc03089eb00aa318c28580a300d22fba051c00d16b2254c02f8571240e01f4a0c8517077a2bd409894590bda319202ac00f00be028c0068b5912a6481c251807d12fe0ef457a813128b2319465080552819028e02f800d14ee00fc03089eb16b22fbc282806980a201a2030c33700bd016e00a836709fa130202ac3cf07ae0382006cb4900c2015402f805b001a30b44d280dc80c3028c2a980608147016c02f800d185a015405180c50c5a01842b9812f1519031602d862d00be1d842b986151959028e36c869d022d01863b0805e80ab017c02a83371741015602d80130146018406286d90d3a015431780e714d215c410f862f22de40743ed40e78b321b641b393811525028e02d801500be18540098061043e028c07380eb020a00fa075ccc711b22a4a073c8430f8a162418040a380c2087c05188430f8a20da051d16b00bd01860098061014601f402d80e7183600fc54f820b00a1039e051807d00be0d5c06286d9002600fc534850b00a208c499c8c9e81bb0bbc1ad950681af142c01f40a381462c7c009805f01ae13ec28b803f02322c4a06bc061163a028c0098b1f007e26941158a310a1601fc2918e0480c30df402f93690146035c009805f11e22c7c38c803f134a08ac518807f0a362f042918e050a0a2c4c6f58061092e344206bcf7700bd031602f8c2d001a016a051c61700bd016e02d805f9856028c61680230426309c0518c2b185a008c2358213018a260402f40c5814630ac616802308d6480457240b186da1aec08940a38146003c61580b100da0cec57280c51855025e04b8f4c816302c45728c2b014603168f28b4881471bcc05140b180fa003c19d808d0162309c1b38c2b000a219440987bd10761a9436c8b49002a3064123836109fe3b7c33e85de81630234615800510ca1b646138b49181e1c8460c40a38036309a04dc62d0db2448c0d180e6812f0d6c3df4071801e01c203cc5e7007d01c62e0815480d70f0c01f40698c2e3192031c61717b5017e56180c91711016e30b8c2680a308740fe404f843645fa025c6990c5a039c82d8af120f21ce433d912a80771f54414815b034a01a4188400f80a200ec27d800f0116066201dc00f0076041c0078091031e012c007403b8076013c3728668807700ec028cec7001d00ee32d803b1af5012e0c88d80807735fc01f803b07e635e201dc00f0dd61a84351805307b20f7c1d8896508ad00be1ff803e801f012c007803f005e0ff420184050076125c6cb404b801e00fc01783fd09f61a0434284f502761a8c34f94ff1a5a05dc6bd402f801e00bc67a806b027633c40bb8cfc805f0524541800f805e33f40178d091a0600fc0078d0107e603ec683400f80a21a8435183d9005e016c025927b009e003c2ba86a10dda1b9434f86a319ee0a840818a390046182c04190c70d4a0d9c7888a3280b717cc35086a307b2013c67d800f0dca113402c87510cd2341c1ef8d0508fa1924305815f08be320467c8cf70386071479e404b8d461a841ec8425005e49ec676804f19f633dc69282ab0c7e3432017c03f001e15d4350869f0d4600bc1ec8063007610041fb8ca71b2e16ac1b380dd1631)))) (q (q (ReplayFast.packedGroup 6 0x294431f800510d61e6c35f8063002e02b40758095046a00fc2b380af00a24394166866504ba01cc3d040af99020a1c1338668815b008c02f80170c2200a4176800510ca1ef4331803f00a2085c00a82fb201e2dd200bc6110d86005a028c35714a2254401182f505e60a8405780b5000e038420e849d00a200fa04ac63f0705017e528863f0e3e0b945b340338c2202ca011c05f00660d5c2ea8107001a243c01181170d7e031424f800510ca204c3088029012a15cc05d84cf02620054687853319a9025602f82890065005e00b83508067017c2ea890f020e1afc062849f012a0054019856b0c7e1c7486380ef213902562ea800d0046001430880290a6630ea02fc5d5020e243c35f80c5093e030c02f86110046003400285d5015a1c342998c9880bf030c2ea8107121e044c35f80c50baa184401186c30052003424f800510ca02540948217002a14cc0f7880118462e5402f8a1a812b0d5c3088a5104ce0f6400b803f0d860d4404a40c38276175408386bf018a18442ea8a8514a21c7406194b48067175432982451db5007e018801f0066036a059c0292015018e0148a6d00c61b0c109801a80c7008c8bb404d8aea0fb40064029828a0134031800510ca204c01f8029001a2de405988670d2e3b0c60640298bba02cc1ec803f009a0d5c07d86c30ace0534014812b0222148c1a880ed1ca103ee01f804d06a600144328813107602cc094821700d2154c83b85e501f619e46be40fb907634cc2f4862d16dd02ce05980fb032e001443282171a660ef47738131009a04844da40fb809a17740a081450ae60d5c05d87311c7e03ec1944141809a050c09ec57306ae3f4c71f80fb04d604f40a0909882871cc4026412b8bba005a059c04d027601341ab8197000a21942ee801502861bcc9ec8145168e04ac059800c828b17743618146828700540268197000a21942ee86c3028600340958145170a051e18e8618828b3a8c02641439d46106c05d8dc5023a0d5c48d865f0fdd04ae2aa84ff025503261b686bb073501362ee804d150a02c638f83550ae603aa052c54900190136052804d028a03240a58c69002a31e457040a5828601360a280c9029e001443787dd009a029457780b115b902969d988fa809b0514064814f000a21b4419803f002a23ac052850915c60134990800c828b05140a788d70d9e125c669814b107617740a3862f076e2d4c395815d041216f42ab800c82bb235c24b8cd31bde03842e1414791ae125c66980a515c637bc07085151342181c6574145807e053c0a5883b028a051c1db80a515c2082435a831d15d505162c186bb0289053e2ee801c8297177443280050039051e0a3831d168a00fc1e08f27169d051e0a38b4502962e141e2855f0485052e395855f0411051e3178ab881f318b48c240ad8046003400288670d2e247c0a790330452155c8818a8a808300fc02287a0802f00740f890af0082537400b404183e2005200bc1e703e207b485781ef015a0104002886f0fba21b4419830300460d9c2d28e1908c6051c0a5899d18de0e141c080f9002d052e0f890af000a21b441983671c3215d499094090019005e15481d1002d051e85781f106ce38642ba815d0d821b0c0a38ce9095631820a3c00510ca204c0069401007d01061b38bef1836052c60e8e19000a21b441985a510de1f74181802307020e1415481d10082262c0a387d306c90106002886f0fba0e14166886d1066169423f88650db24c8463c800d27ae0104606414b983a0d9c60d8e190aea00144368833004603244778b1b27124c8463b800d0296399a056c00510ce07c4857802306ce1a5c3778357037606b40b980c918d221740ba8015015a0014436883310ca204c0b84175802a13fc1044173800a219c01183670d2e2c3442e8c1d18960014436883310ca204c00a81718b4a386423f857525c200342bb85a3219232620b7cb8f1839057e1df803e82b70d5403440fd9fe63fb42988f548103020401f400f801e03f20acc00f24390556007905682a7003c4584125801e04920a6c00f0ac1051600791068287003c4d6413f801e519209dc00f067504be0078154825b003c6974127801e4022091c00f2061047600790588237003c9ab4119801e492a08bc00f2005044e007843e820f003c8ed4105801e048a081c00f21ad03ee007866681df003c1cb40ed801e488a075c00f0de10316007869481473ecc254406d801e1b04a68869480bf04d46898f1c80ab1594006405192ca1e8200ec055003a00fc028805f00c7003c19d806c80bf018c05181970a06457432b805f1d95028e0118b3b17b2479456a40638d52065c0318f190159018e35486c710de21940118b45076e081c588405f96720edc569401d80a201b4031801d032e017a00cc7890031017e03e887d14f2017a00ec03f00a200745f783c30a0601b4031858301461b0c0cb83d918da316406285830a3a0dcc7899014818b160c1a783731e263f82051c6a50d522eda031c03f00a20074006805500462fbc2818b79103221b497a903b176d0156028806d00aa051409f819700fa017e5448bfb142e332c65d405580a225fc0364051803a00fc0288055176a2d7402f8c6b0a1201f42ca8e8080bf007402a8051007e26043618373131e42bc28a834f13de143c7f34055974a017c02a805108d6) (ReplayFast.packedGroup 6 0xa400b80b906ce37b4061805f10ba426c06282fa80670d54019401b80360252019c0cf00d1006e00b800f018602e405e83671bda017c0704005802e003c0618005003608aa002c0bd06ce00cc02880df00c60012019c03300a3003c06180c48067003c0588d4d017a0d9c06f800f0186017c0288023015e00ca05ec1f7001d02be00280e5028d01e617881d880c7018c02f8dc900f102360698456801f025404680af06ce03b46f6801700be02e4011801500661b8c3e280e7002e02e47cb867d2436003a046c0af06ce03b402f80170172003c046800501de04fa057c095017a001407680af0f8220fc06d812f242e00ca057c0af017a0014076805f01b604bc019821f01e20bec42183e2825f1c740aa40f18fba0532076c023008a050a062c045018902ee0978366816f08dc3bb405f80be02ec02280b68177017c076805080bf017c097835702e1017e06f80050c5e00cc00b80df00be008c00a8573028a047405d835701a6053c0a984590cbe0d8c078417181be0014317803282d700e41b3415f86aa033c075415d82be056e07385a282a3047c8708ef28283050452a811f1ffa3d5c2988ff68227044c713811f1fd5044e09381131c51053e02a845680fb0bbc3568482807301f40a8822b007102d67f081211fc500e60a78151007201f4857801727ba0d3c05a8373018a3dea045cf39200a05ac0458e2c82a3037c0a7c51700721acc0c984a3166500e601c861701be00e20a5cfef1c5a04847fc40398ae200e40a581b7265100e60ad90af00ea052c01c80c504560d44a058dfb00fe003a0a5d419000a052c31784a327ba025410f94130fb602bc0a6d16f001d052ea0c80390065036e06f8573000a036c316805081b7033c2a980170172001434c885f029620fc2068a5101b60254796800e829715b400b80b9000a1a642a98875103e15c402f80151d76008a0a3c3c5027d05162aa80e7004d05060a09000828701ac00240438b8a010c14a405b80b627e20a0d0070a623d6a09fc69903b503be0778004827b11cc73a412b8afa045c732403f881200fa094c3e5007d049e1f9803e824b0fe401f412187ee00fa08fc3fb007d045e1fe803e8227100401f407b80f600fa088c403007d01fe03f803e821f141401f410b87ea00fa083c405007d039e27e803e81c714ac821400d8aa20032069c41b0019033e2b3800c819b12ac00640c9827a1cc2056c1b3021d027e35790a481273c24061405b8bba1dca022c0171441010e370913e803b1c5c8a5818f0695005e021809306da00741be8017213a2c9200bc09306da005c35880e727663caa021c0170c2e0d5c388811d0086042c9ec86b11102147c06981ed0579010e00b861706ae010c44093d90126190406640438e22047400e837d196a398200bc045002d007602180af01260db4470801d019d010e30b804306ae4f6402d81510125016e021846b0e22047401f809f0d160d5c09f800d17de12843b08553008a32d404980ad16be2d5c071805a815b02b448c896f06be27b2056c817107e2fdc1568bec813f010c2358bef0e22185c3b090e5023a00fc3588cb516ba31ac05684fd077e1214890810b013e27ba021c61701260ccc5fa80930666298465a80150086185c049836d0666041c3208d57081a4ecc2ca803f0fd60444579909d0191044646c8841108620643e2921b060219f45f68131123215cca0c8bee80871c4465a861701260db419981070c82355c20693b30b2a00fc00a8a4115761fac46c8b57108603243ce82cd0085041e0228bf6815b02b430b8c5281670f0401f409f96fe2fd2049c79101261ac438880b30326027c2718eb90509027e04986b10f2202cc0c981e109f2027c4828b248167024c35887110a3e0d2ca8587910a99027e3c882a3012500a617780288127024c751809e8127024c0228618813f014404f80050166003c077c21d012902ce002862d008a036c8ba8095000a003c85b8028808b1c4405980450c8e19a2022c107008a25b2059c6470e22377c44093b30c2218545918005020e32d405987cd001a1b6c01f82cd06b2047c79f8f0d016e031483c83c101dd041e388811d0d6e2e1a07dc485007d03be82d80ac81db02343168004818707dc0f7871f06a601f4a7f8529004a03ac03a803f044a047487280c31c8601fc0074005800a30e2072c0051b710386002829881b7001461e40c5800a28e2061c005114102e60028e4a816f001458740b5800a2712059c00519b502be0028bf8815b001462b4095800a2d42031c0051705017e0028c4080a3001460a4033800a2bb2014c0051751008e0028c20803b00144a6400f94e2001636180050036003a002c0050d86005e04f8618801f2a5c002c0050c220072002c6bf205204ec308800510ca1ef4011801710a600cc1768029001e0a1c02882fd169901460988e3e801f005c01182f505e629440cf8033017218fc6b486930d7e18440288357001d014637386e9054204942674033802e18fc6b4800d00460bd41798a51033e214c1768693000a218c81f88650f7a1afc3088063002a049c4928fab04de509c072803f03d6142402884130dce1ba4019405180522cbc90d8b9480670bd417980ed1cc602da00bc0230d26001443286bf0c2200a434b8033002e214c31f8127284e2c34609884c802f184402f885306ae)) (q (ReplayFast.packedGroup 6 0x3dfc7be914b024e022a015c045004602c401c8357004a389c030804700b61994096916c803f001c00f800d004602c406580230162452c04580392816024c00a80fb012203540478021258a47b4092826f0059007e0038045004602c401c800d229647b4029400d801a0182003c02b003e01140a98003004602c401c943d1cda0f6493d926f084a37ec00380330236063c0bc824904de36d470d90491c4a0abc6924007807201141ec927b1c7d000e01180b1007201cc003807f001a022c08f804500c249ec9378f7f04a6002405c8002800f008c058800700ee269a003c007023e003404540078046001c274800d00563cdc039802301620c0c045806101ee02bc77981511a71001e022805f1ffe001c006c023016200ac0e58174800f00ac6d88e951ffa01940398023016200e40458061001a03dc078854724de0f64050805d000e010421280eb1d5202b40d68fcb014e3d5c1558cd880bf00ac74a8ffd00e6008c05880390cb6022c030800d0a8e49bc05080071cb601047548f7f0c3e3f0405682010ffe3f2a006c02b1d2a3ff40398023016200e404580610a8e0f6402084e502c20032020c02b1de603dc1818f3702a247e4455400d801a038c2b980a48057008c05880230056060c01580230302022c02280410225017622381688083075401c805c801b05040064035819e062a015c087005500c601c814c8057066c0348031002e011401582c514e61b6401a8041146a02a401c8367053621347be8887146602240bf897900c6017a054c045002e008c1ec80ef09aa269c0a2819319990106022815304e242a40c583d9053606e479a8e271de2059c2ff811b1d4d00d60158069033600c402280350006054c1158c8111a209c4854818b21b20a6c0678e271e6a010407f8ea70bfe05940b393611de1010671380171f920a9c07a82d70f7201846ea8c8b027a050c05a8feb1fda119c0fd402b80d2066c0188045006a02a464090d90082018400b80691baa322c32d81430055010602290d9008102a601880450152036e01c83d8815301a40cd8031008a00d482480418cca018201ac24d0496375450b8060806315cc212819b002e054c022818b04560514018808b2166067c01a8193032900d600b865d015100c600b8145008a08ac0cd8023034208d41258021006200d40af80db03ae02d40208193030e06140c4827502fd068600b80450456054c0cd8665033f000c0a2904903263f1c7bd82a71a4a046c752419b9312008a054c145015106567f1811f1c49049655f8135161102d605a8e2481570234956802e8153000c41580a9030d00ae00180ab0056061a01ed48b02c21b4a015c003007a00ac2fe9450811b06540468107024a38da0cace39202e045c80d412181862d4a046ce3b023e406202ac055011900be01790192036049c80a402f805e405c0859012805f00bc0929010800b066c0cf8005024206520cfc10b0222387a0cdce1d1faa045c7eb41999f22045c7c64197802e29ca06cc17d00d60622002c0d9000906562588004806700cc0d9419380663ad20c8c0331979063e01994aa83171d8400241898066263a0c3c033150d06160198962830700cc3ab417f806616520bec033173d05ee019890482f300cc84e417780664bca0bac033227905ce1a1800482e3149c002415f8d9a00120acc6b30009054e38b8004829f00cc53d414d80662fba0a5c03314e9051e0198c54828b00cc1b9414380660de209fc03316bd04be0198bb4824700cc1a34109806629f2082c6d50009040e0198a28820300cc57c40fd806631ba078c6d1000903be292800481db00cc53040e580662d02070c03317e9037e0198bf681b7040c08040c7800a185c0638b1681a7033c0aa40c7819e1d82056c033021202b2062c0050db209e430b8b3c818700cc5058b40817b12cc0f8836681730d5c15d40b18a3e0012045c005277a022a029c75900a6393c9378ccb27c5022e00293bb0116148c0a5408b800a00e4368808b023a2e4a045c0050116062c7c08617001102be7368547000a1b342f581048117001405780b1018e06dc04581b90da203aa058c005007225dc0589005021e035c60d40b1800a00cc0ea816512ee06cca578f3d1d5613c47e680390d6602bc716807700f613940a586d1008a0f64212811d014e056409187491f023f0c3cf9346815f059429140a3823e3e3a023d329000900ce00280470daa00ca04ac0390145024ea1e914b1de23bdc0938ef2810f1854002407580d6098a034c9770009007600e800480833dfc7be81211bf500ce00281a1000a185c01c871b07b201a40b280750a4607a40f98041015e08ac08d82e5010e024c0d790a1006601841618fad14aa025407e40af87b23df404a8dfa80eb001430b801700d2085c03a808302ca00e41ec871b03ee148c0208a33015e15dc0af40af87b23fcc718809580fe0a6a03ac0050e360252034c0050c2e00e41ec83550e3601a402d89a700ea3df4004809582361fea03ac0050c2a185c38d914d0456436c71382e5240501a64ac800480c715dc066405f800a1acc2ba84f880a304d404e90bc805300a40288e3702224062028c10b024238ea014d0151c6a045c8084023a776001200dc07f04bd003e316800e800b00e4002400f816643aa002c023012a006c09a8075012a02f4002800f067e) (q (ReplayFast.packedGroup 6 0x83442286fe804701ac2e2801714e6087402f401180d613140318fd8801f28fc0228b4d002e2d4c01c808701ca004402389c700fe003c0128ac11702008c46c4025801e004402389c700fe03940358ab91336008e469804e801f00e40088087001e008c83283570175008e01c8047138e2e04035810f0db2054c4d8862d0051003e36c81530046003c08e8b44804700e45a38557006900460088025007200442ee80030056039436c808702a6008c1ad8ee90d5a221c4448813108e1bfc5c0806b005a00540b8807100962dda016c0391702056c069402382a62cfc36c800f023a2ce2008c0390bba000c043802d06ce00bc07280111dd2008c564402f956e031459f402d83e200aa011c88b0dfd008608e814a803307fc00c4003810e000c0008c368007000453780210002000c0a980230c5a00b408e8146805b000c0008021004618b40a9801d005304745bb40238d321b64011835b23ee00962a9818a8047000406f40218002000c3798009004204fc080817f030e1ab417790b70f761f1c18982b5062a40fc3e087af107e18bc000885508e2073c2f18639075a00ec13082d104fd0086000835b003a2b24317806f043639c43ec87d704c220ec81f83ad0bc5007610e80dc8013293c0848097146d00160438be4800700040438ba68003011401c80010012000c015816500661bcc36c8633000a29644648a5d147a01ac3818a5706c600740118a2501120a54010849706cd008e0648a56803b17cc319927b0456234401282711c8e00dc2fe8a1d00ae3aca002c009000617cc03980330de6007493d8025004609543328004803b18cc2f980090002000c0ef807300661bcc0958665004600841ec8089003a0b9c0c481450155009603988bd028a00a406c8faf022e3ec2010c199020e028a00ec63306c60024001807300661bcc0a2801d004602341de83df24f6030c0be8059043a37cc02a81991082155c250810727cd007600486f3028a17cc0018073006611fc332849706ce007401486f5018603640be8191041a039c97d401d80e649bc93d80488007011431986f3000200240018021003a05142f986330112064c7238e37049600fa00ec1530066007433492af028a064c0174021800600240a980330c660084022801d0cd24abc3798145005e062410e80c2804301140018009000217cc3798633004204bc0448e470496051468c80608043000c00480010de6087404485f30c66391c125814502420182001c0030012337c3798045045617cc45e80330c66391c9a581450052383401c80d8800700240ac8033000601142f98e0500623804125805b021600846ff80390231002601985f30c66011c0128043008a00b4115803d134e002402080530061010611580330222041c08b8f890332199470793a10c4e110406d403d804a010c022822b008e043c01e804102da044408b8ed51f1200e41654041804a010c022810f007a18cc2f9822b005a011c0a98031008236146fe86690dea05ec703403d80d2025401e4069807205ba021c025008e00cc0218045001208ac7c780330be618cc2fe8f6900a74e8402983930c49010e01280330c660114016822b008601fc70290970432086c5a64043804a011436c8a27147e29b4021813500bb00e4533403d8072291a016c04702a6452c9628668804b019c0228153004a00e40aa855314da2d3403f8c1d021e0142012c0690be618cc72380bf0c4a019c023815300661bcc36c803906ae055402e803d00da00942a98177005a01dc51f8b4700fe043c04240698c66019c0238153006617cc36c80690c4e4e8401c835702aa00942a9806d00ee28fc5a3807f021e5274709406d816601ac03640778b8a01dc09a810f124e360c40b883f1be604745324077801e01b608e8c0c80d3391c310868f014201140ac803306ae0e4c2778c9702c211e479f4067808e004a030ce37007f17f470540319bea17f47004001806200040724031800228fc11b835b00620c440a48033166a13da018c35b00c1000635586d90d3a0bbc00085c500660564018835b00c24c2c0a4888d070215d43ec885b093e13ca018c0010062026407640318062056401980010b8a1b6403385fd02c620e43dd803f00cb0ab417780630b8a17746f985e500ca12d47694067893e056401985c505de1aac033860510961ce4068831680cf08dc07640659fb204c410b817f1c7e052a031c6e1097212dc07982fc80bf04347a5403f807201ac0a640018de6000401f804504e20bbc181817f029e0bec3dd87c70312027a024c24b025500fe022835b00020bbc6a58a6c8003000411b805f001701140704001800201140a7400185de18dc355835b007e019c000800b01823afc71087cb04461f6c3c587b706fd00fe0ac835b05de1a7431a86370d561b64030908d261617dc11c85fd029222342ba81cf07021f643ed87bd10b61fcc17e8f4b093e0454024822309e61e1c27d876902ae0674240807b075200fa030c7cb0fb60e0202fc35b00f9000e7638002800b0014001405d80da000a02dc20f0005014e1928002808f05cc00140418642000a019c105000500b6275830e8057048c0014023800604140404003802e01a4001401fa8b2003609a8012800f01ac58a4003810e001c01180b1000645340064003800e011400180230162007c01580091bf6) (ReplayFast.packedGroup 5 0x228087000600040054003802e003c0008003000a01ac0038a1f04b200240c689c102d6285401a809b01ce009c5034009803e003a003c00500d6003c09a8007006a0004007945915d5001e0078135000a00042ab807514dd00160008c368007003c0008047000633ac5f4819700d642dc10e87c1027220fc59880f9001a32fa001c047001e001c000800300122ab400282ef23fa42ac1288bd68013011c001800f000e01ac004821d003a00440f8816a80231b64007800101d2026c56d800d1799002636c8047001e000452f88dd05de379435691fd1dd242ac5eb8009026e04cc1538887006a00642ab84a10b8e0be2006c1530239002e01c8c1e800b00040024007810e037c000c00d001601140118013008e003c00d8011001a001c3558001004200e40a9803517aa2f7c2bb86f7110e204c08e815d1795001e0068007002e3392003c039001a3074073803902a6003460e83670026011c0b2800f0036004400b803517ce07e417781370266047400382370d5e128436d84c110b220442e485cb0f8e07d2009c039001e006c008800d002e0114009802306ce005460e8ce50a0201fc0284015807209c43558001002a306c06b8233018d0056087803906ce02744178015264200d2011c13b0021006e0068022802300e4006800f0022065c0128047002e01145978a1b183a03f40418135059e0c043e0879b003500960088197001a003c0228017165e03f45c88be6802300340088023808a29b2008c045004600345d2800f0022019c09a8025001a00a43ec916f15d100a600787bd0602086484b4025808a003407040238002003400782ef046e2f5c005402185de0d6c05b4011801a00e40228c1c801b003401280210072003401180110c5a3032008c039001a0044007802500461b642288c0d0ab200d2012c00d00b9008e01c800d14ce054c08e800d004300e40a6875b15c500460068039002e308a006c011008e003c00680228023005c0108bab00021aac015800f002200cc0ac806b041a221c37b857509de07c406685770029008e00780110b8a01ac1014011801e008c4d38135021e0094370806b2772210440c80110cfa1312012c00f0046269c00b8a73004204d400086ab0b8a01ac0878927102e204441f8849207e17943008603044204a47ec80790df1008e007801714e61b640a98021008e1c0c52b80bd035204745124021801e01ac0118001004a1b640a981390d5e0bbc2e2869d004220ec3de885b055a01942508035111a013451640218002009436c81390d5e0bbc2e288871dd2040c0148a230c5a0082014c1590066127c98684ee804b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36322 : (runProg 6 (evenMask 217) (s36322,get4 s36322 0) p36322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h78 h80 h84 h90 h93 h99 h100 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R Z7754 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z4851,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1831,Z1831⟩,⟨(R Z2634 u52 52),(R Z6799 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z162,Z3879,Z162,Z162⟩,⟨(R Z1100 u30 30),(R (R Z5128 u84 84) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2031,(R Z5666 u100 100),Z2031,Z2031⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4260 u29 29) u90 90) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5251 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2255,Z5998,Z2255,Z2255⟩,⟨Z3255,Z7146,Z3255,Z3255⟩⟩,⟨⟨Z581,Z4562,Z581,Z581⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6554 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7800 u99 99),(R u65 Z22 65)⟩,⟨Z884,Z4903,Z884,Z884⟩,⟨(R u117 Z1914 117),(R (R Z5549 u29 29) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2764 117),Z6834,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3994 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5166 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4322 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5287,Z1372,Z1372⟩,⟨Z2280,Z6082,Z2280,Z2280⟩,⟨(R u126 Z3306 126),Z7211,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4702,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1654,(R (R Z5423 u29 29) u93 93),Z1654,Z1654⟩,⟨(R (R Z2478 u16 16) u64 64),Z6658,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,(R (R Z5075 u84 84) u90 90),Z942,Z942⟩,⟨Z1951,(R (R Z5586 u29 29) u93 93),Z1951,Z1951⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6858,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4126 u84 84) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),(R Z5198 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,Z5752,Z2157,Z2157⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7040,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4396 u29 29) u93 93),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1427,(R (R (R Z5327 u29 29) u90 90) u93 93),Z1427,Z1427⟩,⟨Z2332,(R Z6254 u28 28),Z2332,Z2332⟩,⟨Z3353,(R Z7265 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z4779,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1724,(R Z5448 u100 100),Z1724,Z1724⟩,⟨Z2501,Z6734,Z2501,Z2501⟩,⟨Z3568,(R (R Z7645 u28 28) u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨Z1023,(R (R (R Z5102 u29 29) u84 84) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6887,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),(R (R Z5224 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2188,Z5837,Z2188,Z2188⟩,⟨(R u62 Z3191 62),Z7103,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4476 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1574 u29 29),(R (R Z5352 u90 90) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2377 126),Z6418,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7379 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4819 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5492,Z1763,Z1763⟩,⟨(R Z2581 u52 52),Z6756,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3632,(R Z7733 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7762 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4862,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u52 52),(R (R (R Z5530 u29 29) u93 93) u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2643 116),(R Z6808 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z188 u84 84),Z3883,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1104,(R (R Z5137 u84 84) u100 100),Z1104,Z1104⟩,⟨Z2048,(R Z5680 u100 100),Z2048,Z2048⟩,⟨(R u121 Z2955 121),Z6924,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4271 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨Z2259,Z6014,Z2259,Z2259⟩,⟨(R Z3259 u125 125),(R Z7153 u99 99),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u80 Z585 80),Z4582,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u80 Z1635 80),(R Z5391 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2438 107),(R Z6574 u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3489,(R Z7539 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7812,(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5060 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5561 u29 29) u93 93),Z1928,Z1928⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6841 u28 28) u99 99),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z270,(R Z4004 u100 100),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z5176 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R (R Z6994 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z5296,Z1378,Z1378⟩,⟨(R Z2294 u100 100),(R Z6130 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3321,Z7223,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z4756 u84 84) u100 100),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u1 Z1668 1),(R (R Z5429 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,Z6713,Z2482,Z2482⟩,⟨Z3525,(R Z7596 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5080 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5592 u100 100),Z1957,Z1957⟩,⟨(R u120 Z2858 120),(R Z6863 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4132 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5203 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z5766,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7046 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4404 u29 29) u93 93),Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z6358,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7273 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4787 u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨(R u57 Z2521 57),Z6739,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3574,(R Z7689 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),Z5630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6891 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4199 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R (R Z5229 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2222 107),Z5852,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3203 126),(R Z7121 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R Z4488 u100 100),Z550,Z550⟩,⟨Z1588,(R (R Z5358 u90 90) u100 100),Z1588,Z1588⟩,⟨(R u126 Z2386 126),Z6478,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7497,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z4825 u29 29) u93 93),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R Z1787 u43 43),Z5502,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2586 u52 52),Z6761,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3644,(R Z7738 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7769 u99 99),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4878,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u53 53),(R (R Z5535 u29 29) u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6813,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z3903 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1110,(R Z5142 u84 84),Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z5688 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4290 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),Z5267,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u43 43),Z6030,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7158,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4650,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u80 Z1642 80),(R Z5402 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2443,Z6610,Z2443,Z2443⟩,⟨Z3501,Z7557,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7827 u99 99),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z5065 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1936,(R (R Z5567 u29 29) u93 93),Z1936,Z1936⟩,⟨(R u62 Z2792 62),(R Z6845 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u78 Z288 78),Z4020,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1145 7),(R Z5182 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z7002 u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,(R (R (R Z4376 u29 29) u93 93) u100 100),Z440,Z440⟩,⟨Z1386,Z5306,Z1386,Z1386⟩,⟨Z2310,Z6151,Z2310,Z2310⟩,⟨Z3326,Z7244,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z683 78),(R Z4768 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),Z5435,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2490 80),Z6719,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3534,Z7608,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R (R Z5086 u84 84) u90 90),Z971,Z971⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨(R u117 Z2863 117),Z6870,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4146 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1194,(R Z5210 u100 100),Z1194,Z1194⟩,⟨Z2173,Z5773,Z2173,Z2173⟩,⟨(R u116 Z3114 116),(R Z7085 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4420 u29 29) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5338 u29 29) u90 90) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6374 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3380,Z7289,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4799 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z5465,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6743,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7696 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5235 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5958,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7129 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4508 u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1600 u93 93),(R Z5365 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6510,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4838 u100 100),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R Z1791 u43 43),(R (R Z5513 u29 29) u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2611 u118 118),Z6775,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R Z7744 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z7778 u99 99),(R u1 Z18 1)⟩,⟨Z875,Z4888,Z875,Z875⟩,⟨(R u117 Z1903 117),(R (R Z5543 u29 29) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6825,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5152 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2072 120),(R Z5697 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6964 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4306 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1366 u28 28),Z5275,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2272 107),(R Z6062 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3302 126),Z7167,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4670,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u80 Z1649 80),(R (R Z5418 u29 29) u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,(R Z6638 u99 99),Z2454,Z2454⟩,⟨Z3509,Z7584,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨Z932,(R Z5071 u84 84),Z932,Z932⟩,⟨Z1943,(R (R Z5575 u29 29) u93 93),Z1943,Z1943⟩,⟨(R (R Z2848 u53 53) u56 56),Z6851,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z292,Z4027,Z292,Z292⟩,⟨(R u71 Z1158 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2143,Z5738,Z2143,Z2143⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7017 u99 99),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4384 u29 29) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1391,(R Z5316 u90 90),Z1391,Z1391⟩,⟨Z2320,(R Z6206 u99 99),Z2320,Z2320⟩,⟨Z3339,(R Z7252 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4774,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u65 Z1704 65),(R Z5443 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,(R Z6724 u99 99),Z2497,Z2497⟩,⟨Z3550,(R Z7615 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5092 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1975 u118 118),Z5607,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6880,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4162 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),Z5216,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,Z5788,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z522,Z4462,Z522,Z522⟩,⟨Z1553,(R Z5344 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z6406,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,(R Z7356 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1759 u100 100),Z5472,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6750,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R Z7713 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,⟨Z1086,(R Z5120 u84 84),Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R Z5658 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4251,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,Z5242,Z1296,Z1296⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5978,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R Z3233 u64 64),(R Z7133 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z577 80),Z4546,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1604,(R Z5372 u90 90),Z1604,Z1604⟩,⟨Z2409,(R Z6538 u28 28),Z2409,Z2409⟩,⟨Z3437,Z7518,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z801 80),(R Z4843 u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1823,(R (R Z5519 u29 29) u93 93),Z1823,Z1823⟩,⟨Z2629,Z6795,Z2629,Z2629⟩,⟨Z3661,(R (R Z7749 u28 28) u99 99),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7755 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4852,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1833,Z1833⟩,⟨(R Z2635 u52 52),Z6801,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z163,Z3880,Z163,Z163⟩,⟨(R Z1101 u30 30),(R (R Z5131 u84 84) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,(R Z5667 u100 100),Z2035,Z2035⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4263 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1341,(R Z5252 u100 100),Z1341,Z1341⟩,⟨Z2256,(R Z6002 u99 99),Z2256,Z2256⟩,⟨Z3256,Z7147,Z3256,Z3256⟩⟩,⟨⟨Z582,Z4566,Z582,Z582⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5380 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2430,(R Z6555 u28 28),Z2430,Z2430⟩,⟨Z3446,(R Z7527 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,Z7804,(R u65 Z23 65)⟩,⟨Z887,(R (R Z5057 u84 84) u90 90),Z887,Z887⟩,⟨Z1919,(R (R Z5550 u29 29) u93 93),Z1919,Z1919⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6835,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z247,(R (R Z3995 u29 29) u93 93),Z247,Z247⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5711,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6985 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5290,Z1373,Z1373⟩,⟨Z2281,Z6086,Z2281,Z2281⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),(R Z4751 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1659,(R (R Z5424 u29 29) u93 93),Z1659,Z1659⟩,⟨(R (R Z2479 u16 16) u64 64),Z6670,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R (R Z5076 u84 84) u90 90) u100 100),Z943,Z943⟩,⟨Z1952,(R Z5587 u100 100),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6859,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4127 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5200 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,Z5761,Z2159,Z2159⟩,⟨Z3071,Z7042,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4399 u29 29) u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1430,(R (R (R (R Z5328 u29 29) u90 90) u93 93) u100 100),Z1430,Z1430⟩,⟨Z2334,Z6262,Z2334,Z2334⟩,⟨Z3355,Z7267,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z703 78),Z4782,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1726,(R Z5452 u100 100),Z1726,Z1726⟩,⟨Z2507,Z6735,Z2507,Z2507⟩,⟨Z3569,(R Z7647 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R Z1044 u29 29),(R (R (R (R Z5103 u29 29) u84 84) u93 93) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),Z5625,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6888,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R (R Z5225 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u107 Z2216 107),Z5841,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7110,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z540,(R Z4482 u100 100),Z540,Z540⟩,⟨Z1578,(R (R Z5353 u90 90) u100 100),Z1578,Z1578⟩,⟨(R u126 Z2380 126),Z6430,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7491 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4820 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),Z5493,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2582 u52 52),(R Z6757 u99 99),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3633,(R (R Z7734 u28 28) u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R Z7763 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),Z4866,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u52 52),(R (R (R Z5531 u29 29) u93 93) u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2646 116),Z6809,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3884,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1105,(R Z5138 u84 84),Z1105,Z1105⟩,⟨Z2052,(R Z5685 u100 100),Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z6925 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4274 u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2260,Z6018,Z2260,Z2260⟩,⟨(R Z3260 u125 125),(R Z7154 u99 99),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z587,Z4585,Z587,Z587⟩,⟨Z1637,(R Z5392 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2439 107),Z6582,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3491,Z7542,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z7814,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5061 u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5564 u29 29) u93 93),Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6842 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z271 u14 14),Z4006,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5177 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5726,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3029 57),(R Z6996 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4371 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5297,Z1379,Z1379⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3322,(R Z7238 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4760 u84 84),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u1 Z1672 1),(R (R Z5430 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6715,Z2485,Z2485⟩,⟨Z3528,Z7597,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5081 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,(R Z5596 u100 100),Z1961,Z1961⟩,⟨(R u120 Z2859 120),(R Z6864 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5206 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z5767,Z2164,Z2164⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7048,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4415 u29 29) u93 93),Z496,Z496⟩,⟨(R Z1443 u90 90),(R (R (R Z5333 u29 29) u90 90) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2344 u125 125),(R Z6362 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,(R Z7274 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4789 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u57 Z2522 57),Z6740,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,(R (R Z7690 u28 28) u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1993 7),Z5632,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6892,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4200 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z5230 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),Z5856,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3205 126),Z7123,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,(R Z4490 u100 100),Z555,Z555⟩,⟨Z1589,(R (R Z5361 u90 90) u100 100),Z1589,Z1589⟩,⟨(R u126 Z2388 126),(R Z6494 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4830,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1788,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1788,Z1788⟩,⟨(R u116 Z2589 116),(R Z6769 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R (R Z7741 u28 28) u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,Z7771,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4883,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),(R (R Z5536 u29 29) u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2694 116),Z6814,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3907,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R Z5149 u84 84),Z1113,Z1113⟩,⟨(R u120 Z2059 120),(R Z5691 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2963 121),(R Z6949 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4291 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5269,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2266 u43 43),Z6031,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3293 126),Z7163,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4651,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1643,(R Z5406 u90 90),Z1643,Z1643⟩,⟨(R u107 Z2444 107),Z6614,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7845,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5066 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5570 u29 29) u93 93),Z1937,Z1937⟩,⟨Z2825,(R Z6847 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z289,Z4022,Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5185 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5732,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7009 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z450,(R (R Z4379 u29 29) u93 93),Z450,Z450⟩,⟨Z1388,Z5312,Z1388,Z1388⟩,⟨Z2316,Z6190,Z2316,Z2316⟩,⟨Z3328,(R Z7248 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4770 u29 29) u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z6720,Z2491,Z2491⟩,⟨Z3545,(R Z7612 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R (R Z5087 u84 84) u90 90),Z973,Z973⟩,⟨(R Z1971 u118 118),Z5602,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2864 117),Z6874,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4150 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨Z2175,Z5777,Z2175,Z2175⟩,⟨(R u116 Z3115 116),Z7086,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4440,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1541 126),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4805,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6744,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z7698 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1077,(R (R (R Z5114 u29 29) u84 84) u93 93),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5653 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6896,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4227,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5236,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2238 107),Z5959,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R (R Z7130 u28 28) u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z573 80),(R Z4510 u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1601 u93 93),(R Z5366 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6514,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3430,Z7513,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4839 u100 100),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1819,(R (R Z5514 u29 29) u93 93),Z1819,Z1819⟩,⟨Z2613,Z6776,Z2613,Z2613⟩,⟨Z3654,(R Z7745 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7787,(R u65 Z19 65)⟩,⟨Z877,Z4893,Z877,Z877⟩,⟨(R u117 Z1905 117),(R (R Z5544 u29 29) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2757 117),(R Z6829 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5155 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2076 120),(R Z5701 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6965,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4312 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1368,Z5276,Z1368,Z1368⟩,⟨(R u107 Z2274 107),Z6070,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3303 126),(R Z7181 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4674,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1650,(R (R (R Z5419 u29 29) u93 93) u100 100),Z1650,Z1650⟩,⟨Z2459,(R Z6642 u99 99),Z2459,Z2459⟩,⟨Z3512,(R Z7588 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5072 u84 84),Z935,Z935⟩,⟨Z1945,(R (R Z5576 u29 29) u93 93),Z1945,Z1945⟩,⟨(R (R Z2849 u53 53) u56 56),Z6852,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z293 78),Z4030,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1161 71),(R Z5195 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R u121 Z3057 121),(R Z7018 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4391 u29 29) u93 93),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1392,(R Z5317 u90 90),Z1392,Z1392⟩,⟨Z2323,Z6210,Z2323,Z2323⟩,⟨Z3341,(R Z7253 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4776,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1706 u99 99),(R Z5444 u100 100),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u80 Z2498 80),Z6726,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3563,Z7623,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5094 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1976 u118 118),Z5609,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6882,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4166 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),Z5217,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2185,Z5821,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7099,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4469 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1560,(R Z5345 u90 90),Z1560,Z1560⟩,⟨(R u62 Z2360 62),(R Z6409 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7357 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4815 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),Z5482,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6751,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,(R Z7714 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨Z1088,(R Z5121 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5661 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z6910 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4252,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5247 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7136 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z578 80),Z4558,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1605 u93 93),(R Z5374 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2411,(R (R Z6542 u28 28) u99 99),Z2411,Z2411⟩,⟨Z3439,(R Z7522 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z809 80),(R Z4847 u100 100),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1825,(R (R Z5520 u29 29) u93 93),Z1825,Z1825⟩,⟨Z2630,(R Z6796 u28 28),Z2630,Z2630⟩,⟨Z3663,(R (R Z7750 u28 28) u99 99),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7759 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4853,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1836,Z1836⟩,⟨(R Z2637 u52 52),Z6802,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z164,Z3881,Z164,Z164⟩,⟨(R Z1102 u30 30),(R (R Z5132 u84 84) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R Z5670 u100 100),Z2041,Z2041⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4266 u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,(R Z5256 u100 100),Z1352,Z1352⟩,⟨Z2257,Z6006,Z2257,Z2257⟩,⟨Z3257,Z7151,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z583 80),Z4567,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5381 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6558 u28 28),Z2431,Z2431⟩,⟨Z3447,(R Z7528 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7808,(R u65 Z25 65)⟩,⟨Z897,(R Z5058 u84 84),Z897,Z897⟩,⟨Z1924,(R (R Z5559 u29 29) u93 93),Z1924,Z1924⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6839 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z3996 u29 29) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),(R Z5170 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5712,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z6992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨Z2284,Z6102,Z2284,Z2284⟩,⟨Z3318,(R Z7220 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z638,(R (R Z4752 u84 84) u90 90),Z638,Z638⟩,⟨(R u1 Z1663 1),(R (R Z5425 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6674,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3522,(R Z7593 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z5077 u84 84) u90 90),Z961,Z961⟩,⟨Z1954,(R Z5588 u100 100),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6860,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4130 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5201 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,Z5762,Z2160,Z2160⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7043 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4400 u29 29) u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1439,(R (R (R Z5329 u29 29) u90 90) u93 93),Z1439,Z1439⟩,⟨Z2336,Z6270,Z2336,Z2336⟩,⟨Z3357,Z7268,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4783,Z705,Z705⟩,⟨Z1729,(R Z5453 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7648 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R (R Z5104 u29 29) u84 84) u93 93),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u7 Z1987 7),Z5626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6889,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4187 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),(R (R Z5227 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2219 107),Z5842,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3200 126),(R Z7118 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R Z4486 u100 100),Z546,Z546⟩,⟨(R Z1579 u29 29),(R (R Z5355 u90 90) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2382 126),Z6434,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z7493,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4821 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z5494,Z1768,Z1768⟩,⟨(R Z2584 u52 52),Z6759,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3641,(R Z7736 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R Z7765 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4867,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z5532 u29 29) u93 93),Z1871,Z1871⟩,⟨(R u116 Z2648 116),Z6810,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3886,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1107,(R Z5140 u84 84),Z1107,Z1107⟩,⟨(R Z2053 u56 56),(R Z5686 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4284 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1359,Z5262,Z1359,Z1359⟩,⟨Z2261,Z6026,Z2261,Z2261⟩,⟨(R Z3261 u125 125),(R Z7155 u99 99),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z588,Z4627,Z588,Z588⟩,⟨(R u80 Z1638 80),(R Z5397 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2440 107),Z6586,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,(R Z7547 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7823 u99 99),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z5062 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1934,(R (R Z5565 u29 29) u93 93),Z1934,Z1934⟩,⟨(R u62 Z2789 62),(R Z6843 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z272 u14 14),Z4010,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5178 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5727,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6997 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5301,Z1384,Z1384⟩,⟨Z2299,(R Z6142 u99 99),Z2299,Z2299⟩,⟨Z3323,(R Z7241 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4761 u84 84),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u1 Z1674 1),(R Z5431 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2487 80),Z6717,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3530,(R Z7598 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z5082 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u120 Z2860 120),(R Z6865 u99 99),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5207 u90 90),Z1182,Z1182⟩,⟨Z2166,Z5768,Z2166,Z2166⟩,⟨(R u116 Z3105 116),(R Z7061 u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z499,(R (R Z4416 u29 29) u93 93),Z499,Z499⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5334 u29 29) u90 90) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),(R Z6363 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7283,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4792 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5459,Z1743,Z1743⟩,⟨(R u121 Z2535 121),(R Z6741 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7692 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1062 117),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1995 7),Z5636,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4207 u100 100),Z334,Z334⟩,⟨Z1235,(R (R Z5233 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u107 Z2234 107),Z5954,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3206 126),Z7124,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,(R Z4494 u100 100),Z561,Z561⟩,⟨Z1597,(R (R Z5362 u90 90) u100 100),Z1597,Z1597⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6502,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3425,(R Z7502 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4831,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R Z1789 u43 43),(R (R Z5510 u29 29) u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2590 116),Z6771,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,(R Z7742 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z7772,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4884,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R (R Z5540 u29 29) u93 93),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6815,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5150 u84 84),Z1114,Z1114⟩,⟨(R u120 Z2064 120),(R Z5692 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6952 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4292 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2269 107),Z6046,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3294 126),Z7164,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z596,Z4654,Z596,Z596⟩,⟨(R u80 Z1644 80),(R Z5407 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u107 Z2446 107),Z6626,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5067 u84 84),Z917,Z917⟩,⟨Z1939,(R (R Z5571 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2842,Z6848,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z290 78),Z4024,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1148 7),(R Z5192 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z5736,Z2140,Z2140⟩,⟨(R u121 Z3048 121),Z7012,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z456,(R (R Z4380 u29 29) u93 93),Z456,Z456⟩,⟨Z1389,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1389,Z1389⟩,⟨Z2318,(R Z6194 u28 28),Z2318,Z2318⟩,⟨Z3333,(R Z7249 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4772 u100 100),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2493 80),(R Z6721 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3546,(R Z7613 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R (R Z5088 u29 29) u84 84) u93 93),Z976,Z976⟩,⟨(R Z1973 u118 118),Z5603,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2865 117),Z6875,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4158 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,Z5212,Z1203,Z1203⟩,⟨Z2177,Z5778,Z2177,Z2177⟩,⟨(R u116 Z3117 116),(R Z7088 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z518 u43 43),Z4442,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5340 u90 90) u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2351 62),Z6382,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,(R Z7354 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4807,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1757,Z5467,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6745,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7705 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z153,Z3873,Z153,Z153⟩,⟨Z1079,(R Z5116 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5656 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z6897,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4231,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5239,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5962,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3231,(R Z7131 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z574,Z4523,Z574,Z574⟩,⟨(R Z1602 u93 93),(R Z5367 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,⟨Z3433,(R Z7515 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4841 u100 100),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1820,(R (R Z5515 u29 29) u93 93),Z1820,Z1820⟩,⟨Z2625,Z6793,Z2625,Z2625⟩,⟨Z3656,(R Z7747 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7798 u99 99),(R u65 Z20 65)⟩,⟨Z879,Z4896,Z879,Z879⟩,⟨(R u117 Z1909 117),(R (R Z5545 u29 29) u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2758 117),Z6831,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3986 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5156 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2078 u100 100),(R Z5707 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4315 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,Z5285,Z1369,Z1369⟩,⟨(R u107 Z2275 107),(R Z6074 u99 99),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7208 u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4689,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u80 Z1651 80),(R (R Z5420 u29 29) u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2475 u64 64),(R Z6650 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3515,(R Z7589 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R (R Z5073 u84 84) u90 90),Z938,Z938⟩,⟨Z1948,(R (R Z5579 u29 29) u93 93),Z1948,Z1948⟩,⟨(R Z2850 u56 56),Z6853,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z296,Z4042,Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z5742,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7026,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4392 u29 29) u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1393,(R Z5321 u90 90),Z1393,Z1393⟩,⟨Z2326,Z6214,Z2326,Z2326⟩,⟨Z3351,(R Z7256 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4777,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1712,(R Z5446 u100 100),Z1712,Z1712⟩,⟨(R u80 Z2499 80),Z6727,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3564,Z7629,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5096 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1977,Z5610,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6884,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4169 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R (R Z5222 u29 29) u93 93),Z1210,Z1210⟩,⟨Z2186,Z5822,Z2186,Z2186⟩,⟨(R u62 Z3181 62),(R Z7100 u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4474 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1562,(R Z5346 u90 90),Z1562,Z1562⟩,⟨(R u62 Z2362 62),(R Z6410 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R Z7358 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4816 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),Z5486,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2560,Z6753,Z2560,Z2560⟩,⟨Z3619,(R Z7715 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R Z1097 u30 30),(R Z5122 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5662 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4254 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5248 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,(R Z5990 u28 28),Z2253,Z2253⟩,⟨Z3247,(R Z7138 u99 99),Z3247,Z3247⟩⟩,⟨⟨(R u80 Z579 80),Z4559,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1606,(R Z5375 u90 90),Z1606,Z1606⟩,⟨(R Z2423 u43 43),(R Z6546 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z7523 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z4848 u100 100),Z811,Z811⟩,⟨Z1827,(R (R (R Z5521 u29 29) u93 93) u100 100),Z1827,Z1827⟩,⟨Z2632,Z6797,Z2632,Z2632⟩,⟨Z3665,(R (R Z7751 u28 28) u99 99),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7760 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4854,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u52 52),(R (R (R Z5527 u29 29) u93 93) u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2640 116),Z6803,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z166,Z3882,Z166,Z166⟩,⟨Z1103,(R (R Z5136 u84 84) u100 100),Z1103,Z1103⟩,⟨Z2043,(R Z5671 u100 100),Z2043,Z2043⟩,⟨(R u121 Z2953 121),Z6923,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4267 u90 90) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1353,(R Z5257 u100 100),Z1353,Z1353⟩,⟨Z2258,Z6010,Z2258,Z2258⟩,⟨(R Z3258 u125 125),(R Z7152 u99 99),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u80 Z584 80),Z4570,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1633,(R Z5390 u90 90),Z1633,Z1633⟩,⟨(R u107 Z2433 107),(R Z6566 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3488,(R Z7530 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,Z7809,(R u65 Z26 65)⟩,⟨Z909,(R (R (R Z5059 u29 29) u84 84) u93 93),Z909,Z909⟩,⟨Z1925,(R (R Z5560 u29 29) u93 93),Z1925,Z1925⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6840 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4002 u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4346,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨Z2287,Z6106,Z2287,Z2287⟩,⟨Z3319,Z7222,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4754 u29 29) u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5426 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2481,Z6678,Z2481,Z2481⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z5078 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R Z5591 u100 100),Z1955,Z1955⟩,⟨(R u120 Z2856 120),Z6862,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4131 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z5202 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z5763,Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7045,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4403 u29 29) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5330 u29 29) u90 90) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2339,Z6350,Z2339,Z2339⟩,⟨Z3359,(R Z7272 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R u57 Z2515 57),(R Z6738 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R Z7688 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5105 u29 29) u84 84) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2924 120),Z6890,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4191 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R (R Z5228 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2221 107),Z5845,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3202 126),Z7120,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R Z4487 u100 100),Z548,Z548⟩,⟨Z1586,(R (R Z5356 u90 90) u100 100),Z1586,Z1586⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6454 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3420,(R Z7494 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z4824 u29 29) u93 93),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1771,Z5498,Z1771,Z1771⟩,⟨Z2585,Z6760,Z2585,Z2585⟩,⟨Z3642,(R Z7737 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7767 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4877,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5534 u29 29) u93 93),Z1893,Z1893⟩,⟨(R Z2665 u99 99),(R Z6811 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3895,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1108,(R Z5141 u84 84),Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R Z5687 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),Z6929,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4286 u90 90),Z387,Z387⟩,⟨Z1361,Z5266,Z1361,Z1361⟩,⟨Z2262,Z6029,Z2262,Z2262⟩,⟨(R u126 Z3291 126),(R Z7157 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4647,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1640 80),(R Z5401 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2441,(R Z6602 u99 99),Z2441,Z2441⟩,⟨Z3500,(R Z7548 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7824 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5063 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1935,(R (R Z5566 u29 29) u93 93),Z1935,Z1935⟩,⟨(R u62 Z2790 62),(R Z6844 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u78 Z287 78),Z4018,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5730,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7000 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R (R Z4375 u29 29) u93 93) u100 100),Z436,Z436⟩,⟨Z1385,Z5302,Z1385,Z1385⟩,⟨Z2308,Z6149,Z2308,Z2308⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4762 u84 84),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u1 Z1675 1),Z5433,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2489 80),Z6718,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3531,(R Z7605 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5083 u84 84) u90 90),Z969,Z969⟩,⟨Z1965,Z5600,Z1965,Z1965⟩,⟨(R u117 Z2862 117),(R Z6866 u99 99),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4142 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R (R Z5208 u29 29) u93 93),Z1193,Z1193⟩,⟨Z2171,Z5772,Z2171,Z2171⟩,⟨(R u116 Z3106 116),Z7082,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z514,(R (R Z4419 u29 29) u93 93),Z514,Z514⟩,⟨(R Z1445 u84 84),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2346 u125 125),Z6370,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7287,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z4793 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5462,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6742,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3606,(R Z7693 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1996 7),Z5642,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z6894 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4216,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5234 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5957,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3209 126),(R Z7128 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4506 u100 100),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1598,(R Z5363 u90 90),Z1598,Z1598⟩,⟨(R u126 Z2391 126),(R Z6506 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7503,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4832,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R Z1790 u43 43),(R (R Z5511 u29 29) u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2602 116),(R Z6772 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R Z7777 u99 99),(R u1 Z17 1)⟩,⟨Z864,Z4887,Z864,Z864⟩,⟨(R u117 Z1900 117),(R (R Z5541 u29 29) u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6819 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z5151 u84 84),Z1116,Z1116⟩,⟨(R u120 Z2070 120),(R Z5696 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4294 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2271 107),Z6058,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7166,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u80 Z1646 80),(R Z5417 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2451,(R Z6634 u99 99),Z2451,Z2451⟩,⟨Z3506,(R Z7581 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5068 u84 84),Z926,Z926⟩,⟨Z1940,(R (R Z5572 u29 29) u93 93),Z1940,Z1940⟩,⟨Z2843,(R Z6849 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z291 78),Z4026,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1149 7),(R Z5193 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,Z5737,Z2141,Z2141⟩,⟨(R u121 Z3055 121),(R Z7016 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z460,(R (R Z4383 u29 29) u93 93),Z460,Z460⟩,⟨Z1390,(R (R Z5315 u90 90) u100 100),Z1390,Z1390⟩,⟨Z2319,Z6202,Z2319,Z2319⟩,⟨Z3337,(R (R Z7250 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4773,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u65 Z1703 65),Z5442,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),Z6723,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3547,(R Z7614 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5091 u84 84),Z982,Z982⟩,⟨(R Z1974 u118 118),Z5606,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2866 117),Z6878,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4160 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),Z5214,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z5782,Z2180,Z2180⟩,⟨Z3120,Z7090,Z3120,Z3120⟩⟩,⟨⟨(R Z519 u43 43),Z4447,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5341 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2354 62),Z6386,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,(R (R Z7355 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4813 u29 29) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1758,Z5471,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6747,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7708,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,⟨Z1082,(R Z5119 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5657 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),Z6898,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4246,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5241,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5974,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R Z3232 u64 64),(R Z7132 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z575,Z4526,Z575,Z575⟩,⟨(R Z1603 u93 93),(R Z5368 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2404,(R Z6534 u28 28),Z2404,Z2404⟩,⟨Z3434,Z7517,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4842 u100 100),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1822,(R (R Z5516 u29 29) u93 93),Z1822,Z1822⟩,⟨Z2626,Z6794,Z2626,Z2626⟩,⟨Z3658,(R (R Z7748 u28 28) u99 99),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7799 u99 99),(R u65 Z21 65)⟩,⟨Z882,Z4897,Z882,Z882⟩,⟨(R u117 Z1911 117),(R (R Z5546 u29 29) u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2761 117),(R Z6832 u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3990,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5165 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4316 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5286,Z1370,Z1370⟩,⟨(R u107 Z2278 107),Z6078,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7210,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4691,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u80 Z1652 80),(R (R Z5421 u29 29) u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6654,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3517,(R (R Z7590 u28 28) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z940,Z940⟩,⟨Z1949,(R (R Z5580 u29 29) u93 93),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6856 u99 99),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4046,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5197 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,Z5746,Z2154,Z2154⟩,⟨(R u121 Z3059 121),Z7039,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4394 u29 29) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1426,(R Z5322 u90 90),Z1426,Z1426⟩,⟨Z2330,Z6218,Z2330,Z2330⟩,⟨Z3352,(R Z7258 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),Z4778,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1723,(R Z5447 u100 100),Z1723,Z1723⟩,⟨(R u80 Z2500 80),Z6731,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3566,(R Z7633 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5097 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5612,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2912 120),Z6885,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z5830,Z2187,Z2187⟩,⟨(R u62 Z3182 62),Z7102,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4475 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1563,(R Z5347 u90 90),Z1563,Z1563⟩,⟨(R u62 Z2365 62),(R Z6411 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z7370 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4818 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),Z5488,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2579,(R Z6754 u28 28),Z2579,Z2579⟩,⟨Z3620,Z7723,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R Z1098 u30 30),(R (R Z5127 u84 84) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z5664 u100 100),Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z6913,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4259 u29 29) u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z5250 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2254,Z5994,Z2254,Z2254⟩,⟨Z3254,(R Z7145 u99 99),Z3254,Z3254⟩⟩,⟨⟨Z580,Z4560,Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5376 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),(R Z6550 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3443,(R (R Z7524 u28 28) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4849,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1829,Z1829⟩,⟨Z2633,Z6798,Z2633,Z2633⟩,⟨Z3668,(R (R Z7753 u28 28) u99 99),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36322 ok36322)
